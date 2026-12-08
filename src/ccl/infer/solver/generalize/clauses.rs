//! Elimination of capability flow variables expressible as clause parameters.

use super::super::held::{HeldRewriter, HeldVisitor, rewrite_held_term, visit_handles};
use super::super::transport::Side;
use super::{Held, HoldsSolverState, Solver, fresh_clause_spelling};
use crate::ccl::Type;
use crate::ccl::capabilities::{
    Blame, Capabilities, Capability, CapabilityClause, CapabilityFlow, CapabilityPremise,
    CapabilitySet, CapabilityVar, CapabilityVarId, Catch, ClauseParam, Every, Filter,
    LocatedCapability, Upper,
};
use crate::ccl::ccl_utils::PredMemo;
use crate::ccl::infer_var::Telescope;
use crate::ccl::ty::{
    HeldTerm, KindPin, PolyParam, PolyType, TermHolder, TypeParam, TypeParamId, TypePosition,
};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

type Id = CapabilityVarId;
type Ports = (Id, Id);

struct Position {
    ports: Ports,
    side: Side,
    exact: bool,
}

struct ClauseUses<'a, V> {
    empty_clauses: &'a HashSet<Ports>,
    visit: V,
}

impl<V: HeldVisitor> HeldVisitor for ClauseUses<'_, V> {
    fn held(&mut self, held: Held) {
        self.visit.held(held);
    }

    fn enter_capabilities(&mut self, capabilities: &Capabilities) -> bool {
        !ports(capabilities).is_some_and(|pair| self.empty_clauses.contains(&pair))
    }

    fn enter_term(&mut self, term: &Rc<HeldTerm>) -> bool {
        self.visit.enter_term(term)
    }
}

fn ports(capabilities: &Capabilities) -> Option<Ports> {
    capabilities
        .variable_positions()
        .map(|(accepted, provided)| (accepted.uid, provided.uid))
}

fn positions(solver: &Solver, ty: &Type, side: Side, out: &mut Vec<Position>) {
    if matches!(ty, Type::Poly(_)) {
        return;
    }
    if let Type::Fun { capabilities, .. } = ty
        && let Some(ports) = ports(capabilities)
        && side != Side::Both
    {
        out.push(Position {
            ports,
            side,
            exact: false,
        });
    }
    ty.walk_positions(&mut |role, child| {
        let side = match (role, ty) {
            (TypePosition::FunctionDomain, Type::Fun { fun_kind, .. })
                if fun_kind.resolved_in(solver) != KindPin::Compute =>
            {
                Side::Both
            }
            _ => side.at_position(solver, ty, role, child),
        };
        positions(solver, child, side, out);
    });
}

#[derive(Default)]
struct Vertex<'a> {
    neighbors: Vec<Id>,
    outgoing: Vec<(Id, &'a Filter, Option<usize>)>,
    checks: Vec<usize>,
    facts: Vec<&'a LocatedCapability>,
    parameter: Option<&'a ClauseParam>,
    member: Option<(usize, TypeParamId)>,
    position: Option<usize>,
    input: bool,
    incoming: bool,
    empty: [bool; 2],
    bounds: [Option<&'a Upper>; 2],
    limits: Vec<&'a Upper>,
    defined: [bool; 2],
    open_effect: bool,
    at: Option<chl_parser::ast::Span>,
    observed: bool,
}

fn connect(vertices: &mut HashMap<Id, Vertex<'_>>, a: Id, b: Id) {
    vertices.get_mut(&a).unwrap().neighbors.push(b);
    vertices.get_mut(&b).unwrap().neighbors.push(a);
}

fn observe(vertices: &mut HashMap<Id, Vertex<'_>>, held: Held) {
    if let Held::Capability(v) = held
        && let Some(vertex) = vertices.get_mut(&v.uid)
    {
        vertex.observed = true;
    }
}

fn record<'a>(
    vertices: &mut HashMap<Id, Vertex<'a>>,
    catches: &mut Vec<Rc<Catch>>,
    premise: &'a CapabilityPremise,
) {
    let mut remember = |catch: &Rc<Catch>| {
        if let Some(i) = catches.iter().position(|other| Rc::ptr_eq(other, catch)) {
            return i;
        }
        catches.push(Rc::clone(catch));
        catches.len() - 1
    };
    match premise {
        CapabilityPremise::Flows(CapabilityFlow {
            source,
            target,
            filter,
        }) if vertices.contains_key(&source.uid)
            && vertices.contains_key(&target.uid)
            && filter.when_data.is_none() =>
        {
            connect(vertices, source.uid, target.uid);
            vertices.get_mut(&source.uid).unwrap().outgoing.push((
                target.uid,
                filter,
                filter.catches.as_ref().map(&mut remember),
            ));
            vertices.get_mut(&target.uid).unwrap().incoming = true;
            filter.walk_held(&mut |held| observe(vertices, held));
        }
        CapabilityPremise::Within { owner, upper }
            if vertices.contains_key(&owner.uid)
                && matches!(upper.blame, Blame::Written(_) | Blame::Signature(None))
                && upper.forbidden.is_empty()
                && (upper.allowed.known_set().is_some_and(|allowed| {
                    allowed.vars.is_empty() && allowed.params.is_empty()
                }) || upper
                    .allowed
                    .provided_var()
                    .is_some_and(|v| vertices.contains_key(&v.uid))) =>
        {
            if let Some(v) = upper.allowed.provided_var() {
                connect(vertices, owner.uid, v.uid);
            }
            let vertex = vertices.get_mut(&owner.uid).unwrap();
            for (direction, active) in [upper.of_requires, upper.of_causes].into_iter().enumerate()
            {
                if !active {
                    continue;
                }
                vertex.observed |= vertex.bounds[direction].is_some_and(|old| old != upper);
                vertex.bounds[direction] = Some(upper);
                vertex.empty[direction] = upper.allowed.known_set().is_some_and(|allowed| {
                    !allowed
                        .item_refs()
                        .any(|item| item.of_causes() == (direction == 1))
                });
            }
            if let Blame::Written(at) = upper.blame {
                vertex.observed |= vertex.at.is_some_and(|previous| previous != at);
                vertex.at = Some(at);
            }
            if let Some(allowed) = upper.allowed.known_set() {
                allowed.walk_held(&mut |held| observe(vertices, held));
            }
        }
        CapabilityPremise::Within { owner, upper }
            if let Some(vertex) = vertices.get_mut(&owner.uid)
                && upper
                    .allowed
                    .known_set()
                    .is_some_and(|set| set.vars.is_empty() && set.params.is_empty()) =>
        {
            vertex.limits.push(upper);
            upper.walk_held(&mut |held| observe(vertices, held));
        }
        CapabilityPremise::OpenInput(owner) if let Some(vertex) = vertices.get_mut(&owner.uid) => {
            vertex.open_effect = true;
        }
        CapabilityPremise::Defined { owner, of_causes }
            if let Some(vertex) = vertices.get_mut(&owner.uid) =>
        {
            vertex.defined[usize::from(*of_causes)] = true;
        }
        CapabilityPremise::Catchable { input, catch }
            if let Some(v) = input.provided_var()
                && let Some(vertex) = vertices.get_mut(&v.uid) =>
        {
            vertex.checks.push(remember(catch));
            for ty in catch.clauses() {
                ty.walk_held(&mut |held| observe(vertices, held));
            }
        }
        CapabilityPremise::Contains { owner, value }
            if let Some(vertex) = vertices.get_mut(&owner.uid)
                && let Capability::Param(parameter) = &value.item =>
        {
            vertex.observed |= vertex.parameter.replace(parameter).is_some();
            parameter.walk_held(&mut |held| observe(vertices, held));
        }
        CapabilityPremise::TraitEffect {
            owner,
            premise,
            assoc,
        } if let Some(vertex) = vertices.get_mut(&owner.uid) => {
            vertex.observed |= vertex.member.replace((*premise, *assoc)).is_some();
        }
        CapabilityPremise::Contains { owner, value }
            if vertices.contains_key(&owner.uid)
                && !matches!(&value.item, Capability::Param(_))
                && !matches!(&value.item, Capability::Requires(r) if r.ordering().is_some()) =>
        {
            vertices.get_mut(&owner.uid).unwrap().facts.push(value);
            value.item.walk_held(&mut |held| observe(vertices, held));
        }
        _ => premise.walk_held(&mut |held| observe(vertices, held)),
    }
}

#[derive(Clone, Copy, Eq, PartialEq, Ord, PartialOrd, Hash)]
enum Source {
    Input(Id),
    Parameter(Id),
    Member(usize, TypeParamId),
}

#[derive(Clone, Eq, PartialEq, Ord, PartialOrd)]
struct Contribution {
    source: Source,
    effect: bool,
    catch: Option<usize>,
    except: BTreeSet<Capability>,
}

impl Contribution {
    fn includes(&self, other: &Self) -> bool {
        self.source == other.source
            && self.effect == other.effect
            && (self.catch.is_none() || self.catch == other.catch)
            && self.except.is_subset(&other.except)
    }
}

struct Solution {
    clauses: HashMap<Id, BTreeSet<Contribution>>,
    checks: BTreeSet<(Source, usize)>,
    facts: HashMap<Id, BTreeSet<Rc<LocatedCapability>>>,
}

fn exact_position(vertices: &HashMap<Id, Vertex<'_>>, p: &Position) -> bool {
    let (a, d) = p.ports;
    let accepted = &vertices[&a];
    let provided = &vertices[&d];
    let input = p.side == Side::Neg;
    a != d
        && accepted.bounds.iter().all(|bound| {
            bound.is_some_and(|upper| {
                if input {
                    upper.allowed.provided_var().is_none_or(|v| v.uid == d)
                } else {
                    upper.allowed.known_set().is_some()
                }
            })
        })
        && provided.defined == [true; 2]
        && accepted.checks.is_empty()
        && !accepted.open_effect
        // An output can state a fixed clause. Its accepted port cannot determine
        // a clause parameter from the value supplied at a call.
        && (input || accepted.outgoing.is_empty())
        && accepted.outgoing.iter().all(|(target, filter, catch)| {
            let Some(parameter) = vertices[target].parameter else {
                return false;
            };
            catch.is_none()
                && filter.of_causes == Some(parameter.of_causes)
                && filter.except.is_empty()
                && filter.discharges.is_empty()
                && filter.stated.len() == provided.facts.len()
                && provided
                    .facts
                    .iter()
                    .all(|fact| filter.stated.contains(&fact.item))
                && vertices[target]
                    .outgoing
                    .iter()
                    .any(|(to, edge, _)| *to == d && edge.of_causes == Some(parameter.of_causes))
        })
}

/// For each direction the least solution is the union of inputs that reach the
/// vertex. The reduction requires equal admitted and provided sets at a negative
/// position. Other observations of the solution keep the component's premises
/// in the scheme.
fn solve(
    vertices: &HashMap<Id, Vertex<'_>>,
    declarations: &HashMap<Id, &Rc<CapabilityVar>>,
    component: &[Id],
    positions: &[&Position],
    member_effect: impl Fn(usize, TypeParamId) -> Option<bool>,
) -> Option<Solution> {
    // A component with several exposed positions can still relate evidence supplied at a use.
    if positions.len() > 1 && positions.iter().all(|p| p.side == Side::Pos) {
        return None;
    }
    if component.iter().any(|id| {
        let v = &vertices[id];
        if v.input {
            if positions.iter().any(|p| p.ports.0 == *id && p.exact) {
                return v.incoming || v.defined != [false; 2] || !v.limits.is_empty();
            }
            v.incoming
                || !v.limits.is_empty()
                || v.defined != [false; 2]
                || v.bounds
                    .iter()
                    .zip(v.empty)
                    .any(|(bound, empty)| bound.is_some() && !empty)
                || v.open_effect == v.empty[1]
                || v.empty == [true; 2]
        } else {
            v.open_effect && v.parameter.is_none()
        }
    }) {
        return None;
    }

    let mut clauses: HashMap<_, BTreeSet<_>> =
        component.iter().map(|&id| (id, BTreeSet::new())).collect();
    let mut facts: HashMap<_, BTreeSet<_>> =
        component.iter().map(|&id| (id, BTreeSet::new())).collect();
    let mut pending = component
        .iter()
        .flat_map(|&id| {
            vertices[&id]
                .facts
                .iter()
                .map(move |item| (id, Rc::new((*item).clone())))
        })
        .collect::<Vec<_>>();
    let vars = &mut super::super::Closed::default();
    while let Some((id, fact)) = pending.pop() {
        let direction = fact.item.of_causes();
        let vertex = &vertices[&id];
        if vertex.input {
            return None;
        }
        if !facts.get_mut(&id).unwrap().insert(Rc::clone(&fact)) {
            continue;
        }
        if direction && !vertex.checks.is_empty() {
            return None;
        }
        for &(target, filter, catch) in &vertex.outgoing {
            if !declarations[&target].in_scope(&fact.item) {
                continue;
            }
            if direction && catch.is_some() && filter.of_causes != Some(false) {
                return None;
            }
            if let Some(passed) = filter.pass(vars, &fact) {
                pending.push((target, Rc::new(passed)));
            }
        }
    }

    let mut checks = BTreeSet::new();
    let mut exposed = HashSet::new();
    let mut pending: Vec<_> = positions
        .iter()
        .filter(|p| p.side == Side::Pos)
        .map(|p| p.ports.1)
        .collect();
    while let Some(id) = pending.pop() {
        if exposed.insert(id) {
            pending.extend(vertices[&id].outgoing.iter().map(|(target, _, _)| *target));
        }
    }
    let mut origins = Vec::new();
    for p in positions.iter().filter(|p| p.side == Side::Neg) {
        let id = p.ports.0;
        if !p.exact {
            for (direction, empty) in vertices[&id].empty.into_iter().enumerate() {
                if !empty {
                    origins.push((
                        id,
                        Contribution {
                            source: Source::Input(id),
                            effect: direction == 1,
                            catch: None,
                            except: BTreeSet::new(),
                        },
                    ));
                }
            }
        }
    }
    for &id in component {
        let vertex = &vertices[&id];
        if let Some(p) = vertex.parameter {
            if p.catches.is_some() {
                return None;
            }
            origins.push((
                id,
                Contribution {
                    source: Source::Parameter(id),
                    effect: p.of_causes,
                    catch: None,
                    except: p.except.clone(),
                },
            ));
        }
        if let Some((premise, assoc)) = vertex.member {
            origins.push((
                id,
                Contribution {
                    source: Source::Member(premise, assoc),
                    effect: member_effect(premise, assoc)?,
                    catch: None,
                    except: BTreeSet::new(),
                },
            ));
        }
    }
    let mut pending = origins.clone();
    while let Some((id, contribution)) = pending.pop() {
        let vertex = &vertices[&id];
        if !clauses.get_mut(&id).unwrap().insert(contribution.clone()) {
            continue;
        }
        let effect = contribution.effect;
        if effect {
            for &check in &vertex.checks {
                if contribution.catch.is_some() || !contribution.except.is_empty() {
                    return None;
                }
                checks.insert((contribution.source, check));
            }
        }
        for &(target, filter, catch) in &vertex.outgoing {
            if filter.of_causes.is_some_and(|d| d != effect) {
                continue;
            }
            let mut next = contribution.clone();
            if !filter.stated.is_empty() {
                // The edge feeding a declared parameter removes the clause's listed items.
                // An exact input is represented by its bound, so no unknown input should
                // make that trip through the component as an independent contribution.
                return None;
            }
            if let Some(catch) = catch.filter(|_| effect) {
                if next.catch.is_some()
                    || !next.except.is_empty()
                    || filter.exclusions(effect).next().is_some()
                {
                    return None;
                }
                checks.insert((next.source, catch));
                next.catch = Some(catch);
            }
            next.except.extend(filter.exclusions(effect));
            pending.push((target, next));
        }
    }
    if origins.iter().any(|(id, origin)| {
        !matches!(origin.source, Source::Input(_))
            && (!facts[id].is_empty() || clauses[id].iter().any(|c| c != origin))
    }) {
        return None;
    }
    for &id in component {
        if vertices[&id].input {
            continue;
        }
        for upper in &vertices[&id].limits {
            if exposed.contains(&id)
                || !facts[&id].iter().all(|f| upper.admits(vars, &f.item))
                || !clauses[&id].iter().all(|c| {
                    let bound = match c.source {
                        Source::Parameter(id) => {
                            Some(&vertices[&id].parameter.unwrap().param.clause_except)
                        }
                        _ => None,
                    };
                    let allowed = Every::of_direction(c.effect).less(
                        vars,
                        c.except.iter().chain(bound.into_iter().flatten()).cloned(),
                    );
                    upper.admits(vars, &Capability::Every(allowed))
                })
            {
                return None;
            }
        }
        for (direction, upper) in vertices[&id].bounds.iter().enumerate() {
            let Some(upper) = upper else { continue };
            if exposed.contains(&id) {
                return None;
            }
            let of_causes = direction == 1;
            let incoming = clauses[&id].iter().filter(|c| c.effect == of_causes);
            let incoming_facts = facts[&id]
                .iter()
                .filter(|f| f.item.of_causes() == of_causes);
            if let Some(target) = upper.allowed.provided_var() {
                // The upper is entailed when it includes each incoming contribution.
                if !incoming
                    .clone()
                    .all(|c| clauses[&target.uid].iter().any(|upper| upper.includes(c)))
                    || !incoming_facts
                        .clone()
                        .all(|f| facts[&target.uid].contains(f))
                {
                    return None;
                }
            } else if incoming.count() != 0
                || !incoming_facts.clone().all(|f| upper.admits(vars, &f.item))
            {
                return None;
            }
        }
    }
    positions
        .iter()
        .all(|p| {
            let (a, d) = p.ports;
            if clauses[&d]
                .iter()
                .any(|c| c.except.iter().any(|item| !declarations[&d].in_scope(item)))
            {
                return false;
            }
            if p.exact {
                return vertices[&a]
                    .bounds
                    .iter()
                    .enumerate()
                    .all(|(direction, upper)| {
                        let upper = upper.unwrap();
                        let contributions =
                            clauses[&d].iter().filter(|c| c.effect == (direction == 1));
                        let Some(allowed) = upper.allowed.known_set() else {
                            // Emitting this ordinary type infers each parameter in the clause
                            // from the actual callback. Preserve exactly the original feeds.
                            let feeds = |id| {
                                vertices[&a].outgoing.iter().any(|(target, filter, _)| {
                                    *target == id && filter.of_causes == Some(direction == 1)
                                })
                            };
                            return contributions.clone().all(|c| {
                                c.catch.is_none()
                                    && matches!(c.source, Source::Parameter(id) if feeds(id))
                            }) && vertices[&a].outgoing.iter().all(
                                |(target, filter, _)| {
                                    filter.of_causes != Some(direction == 1)
                                        || contributions
                                            .clone()
                                            .any(|c| c.source == Source::Parameter(*target))
                                },
                            );
                        };
                        if contributions.count() != 0 {
                            return false;
                        }
                        let items = |item: &Capability| item.of_causes() == (direction == 1);
                        let allowed =
                            CapabilitySet::from_items(vars, allowed.items().filter(items));
                        let provided = CapabilitySet::from_items(
                            vars,
                            facts[&d].iter().map(|fact| fact.item.clone()).filter(items),
                        );
                        allowed == provided
                    });
            }
            clauses[&a] == clauses[&d] && facts[&a] == facts[&d]
        })
        .then_some(Solution {
            clauses,
            checks,
            facts,
        })
}

pub(super) fn generalize(solver: &Solver, definition: &Telescope, poly: &mut PolyType) {
    if poly.capability_scheme.parameters.is_empty() {
        return;
    }
    let mut positions_in_body = Vec::new();
    positions(solver, &poly.body, Side::Pos, &mut positions_in_body);
    if positions_in_body.is_empty() {
        return;
    }

    let mut scheme = std::mem::take(&mut poly.capability_scheme);
    let declarations: HashMap<_, &Rc<CapabilityVar>> =
        scheme.parameters.iter().map(|v| (v.uid, v)).collect();
    let mut vertices: HashMap<_, Vertex> = declarations
        .keys()
        .map(|&id| (id, Vertex::default()))
        .collect();
    let mut catches = Vec::new();
    for premise in &scheme.premises {
        record(&mut vertices, &mut catches, premise);
    }
    positions_in_body
        .retain(|p| vertices.contains_key(&p.ports.0) && vertices.contains_key(&p.ports.1));
    let mut empty_clauses = HashSet::new();
    for p in &mut positions_in_body {
        p.exact = exact_position(&vertices, p);
        if p.exact && vertices[&p.ports.0].empty == [true; 2] {
            empty_clauses.insert(p.ports);
        }
    }
    positions_in_body.retain(|p| p.side == Side::Neg || p.ports.0 == p.ports.1 || p.exact);
    let mut observations = HashMap::<Id, usize>::new();
    // A closed empty clause can be written at every occurrence of its pair. A use
    // of either port outside the pair still observes the variable itself.
    let mut observe = ClauseUses {
        empty_clauses: &empty_clauses,
        visit: visit_handles(2, |held| {
            if let Held::Capability(v) = held
                && declarations.contains_key(&v.uid)
            {
                let count = observations.entry(v.uid).or_default();
                *count = (*count + 1).min(2);
            }
        }),
    };
    poly.walk_held(&mut observe);
    for r in &scheme.orderings {
        r.walk_held(&mut observe);
    }
    drop(observe);

    let mut placed = HashSet::new();
    let occurrences = |id| observations.get(&id).copied().unwrap_or(0);
    for (index, p) in positions_in_body.iter().enumerate() {
        let (a, d) = p.ports;
        let own_occurrence = usize::from(!empty_clauses.contains(&p.ports));
        let accepted = vertices.get_mut(&a).unwrap();
        accepted.position = Some(index);
        accepted.input = p.side == Side::Neg;
        accepted.observed |= occurrences(a) != own_occurrence;
        placed.insert(a);
        if a != d {
            vertices.get_mut(&d).unwrap().observed |= occurrences(d) != own_occurrence;
            placed.insert(d);
            connect(&mut vertices, a, d);
        }
    }
    for id in observations.keys().filter(|id| !placed.contains(id)) {
        vertices.get_mut(id).unwrap().observed = true;
    }

    let mut visited = HashSet::new();
    let mut eliminated = HashSet::new();
    let mut catch_bounds = Vec::new();
    let mut replacements = HashMap::new();
    let mut spellings = poly
        .params
        .iter()
        .map(|p| p.param.spelling.clone())
        .collect();
    for input in &positions_in_body {
        let mut pending = vec![input.ports.0];
        let mut component = Vec::new();
        while let Some(id) = pending.pop() {
            if visited.insert(id) {
                component.push(id);
                pending.extend(&vertices[&id].neighbors);
            }
        }
        if component.is_empty()
            || component.iter().any(|id| {
                let scope = &declarations[id].telescope;
                vertices[id].observed
                    || !definition.iter().all(|name| scope.contains(name))
                    // A function-valued binder cannot be the place named by a capability.
                    || (vertices[id].input
                        && !vertices[id].position.is_some_and(|i| positions_in_body[i].exact)
                        && scope.iter().any(|name| {
                            !definition.contains(name)
                                && !solver
                                    .binder_domains
                                    .get(name)
                                    .is_some_and(|ty| matches!(ty.former(), Type::Fun { .. }))
                        }))
            })
        {
            continue;
        }
        let mut indices: Vec<_> = component
            .iter()
            .filter_map(|id| vertices[id].position)
            .collect();
        indices.sort_unstable();
        let positions: Vec<_> = indices.iter().map(|&i| &positions_in_body[i]).collect();
        let Some(Solution {
            clauses,
            checks,
            facts,
        }) = solve(
            &vertices,
            &declarations,
            &component,
            &positions,
            |premise, assoc| {
                let requirement = poly.requires.get(premise)?;
                // An outer member does not stand for a proof applied to a
                // family of operands under its own binders.
                if !requirement.binders.is_empty() {
                    return None;
                }
                requirement
                    .trait_
                    .effect_assocs
                    .iter()
                    .find(|p| p.param.id == assoc)
                    .map(|p| p.of_causes)
            },
        )
        else {
            continue;
        };
        if checks.iter().any(|&(_, catch)| {
            catches[catch].clauses().iter().any(|ty| {
                crate::ccl::free_names::names_in_type(ty)
                    .iter()
                    .any(|name| !definition.contains(name))
            })
        }) {
            continue;
        }

        let mut parameters = HashMap::new();
        let mut uses = BTreeSet::new();
        let mut shared = HashSet::new();
        for p in &positions {
            for c in &clauses[&p.ports.1] {
                let key = (c.source, c.effect);
                uses.insert(key);
                if c.source != Source::Input(p.ports.0) || c.catch.is_some() || !c.except.is_empty()
                {
                    shared.insert(key);
                }
            }
        }
        for &(source, _) in &checks {
            uses.insert((source, true));
            shared.insert((source, true));
        }
        for (source, effect) in uses.into_iter().filter(|key| shared.contains(key)) {
            let parameter = match source {
                Source::Parameter(id) => {
                    ClauseParam::whole(Rc::clone(&vertices[&id].parameter.unwrap().param), effect)
                }
                Source::Member(premise, assoc) => {
                    let requirement = Rc::make_mut(&mut poly.requires[premise]);
                    if let Some((_, member)) =
                        requirement.effect_assoc.iter().find(|(id, _)| *id == assoc)
                    {
                        member.clone()
                    } else {
                        let declared = requirement
                            .trait_
                            .effect_assocs
                            .iter()
                            .find(|p| p.param.id == assoc)
                            .unwrap();
                        let parameter = TypeParam::declared_except(
                            format!("_::{}", declared.param.spelling),
                            declared.param.clause_except.clone(),
                            declared.param.bound_at,
                        );
                        let kind = if effect {
                            crate::ccl::nominal::effect()
                        } else {
                            crate::ccl::nominal::context()
                        };
                        poly.params.push(PolyParam::with_bound(
                            Rc::clone(&parameter),
                            Some(Type::Nominal(kind, Vec::new())),
                            declared.param.bound_at,
                        ));
                        let member = ClauseParam::whole(parameter, effect);
                        requirement.effect_assoc.push((assoc, member.clone()));
                        member
                    }
                }
                Source::Input(_) => {
                    let (stem, kind) = if effect {
                        ("E", crate::ccl::nominal::effect())
                    } else {
                        ("R", crate::ccl::nominal::context())
                    };
                    let spelling = fresh_clause_spelling(&mut spellings, stem);
                    let parameter = TypeParam::declared(spelling);
                    poly.params.push(PolyParam::with_bound(
                        Rc::clone(&parameter),
                        Some(Type::Nominal(kind, Vec::new())),
                        None,
                    ));
                    ClauseParam::whole(parameter, effect)
                }
            };
            parameters.insert((source, effect), parameter);
        }
        for (source, catch) in checks {
            catch_bounds.push(CapabilityPremise::catchable_by(
                parameters[&(source, true)].clone(),
                Rc::clone(&catches[catch]),
            ));
        }
        for p in positions {
            let fixed = CapabilitySet::from_items(
                &mut super::super::Closed::default(),
                facts[&p.ports.1].iter().map(|fact| fact.item.clone()),
            );
            let clauses = &clauses[&p.ports.1];
            let params = clauses
                .iter()
                .filter(|c| {
                    parameters.contains_key(&(c.source, c.effect))
                        && !clauses.iter().any(|other| *c != other && other.includes(c))
                })
                .map(|c| {
                    let mut parameter = parameters[&(c.source, c.effect)].clone();
                    parameter.except.extend(c.except.iter().cloned());
                    parameter.except.extend(
                        c.catch
                            .into_iter()
                            .flat_map(|catch| catches[catch].excluded_raises()),
                    );
                    parameter
                })
                .collect();
            replacements.insert(
                p.ports,
                Capabilities::from_clause(CapabilityClause {
                    set: CapabilitySet { params, ..fixed },
                    at: vertices[&p.ports.0].at,
                    check_input: p.exact,
                    open_requires: clauses
                        .iter()
                        .any(|c| !c.effect && !parameters.contains_key(&(c.source, false))),
                    open_causes: clauses
                        .iter()
                        .any(|c| c.effect && !parameters.contains_key(&(c.source, true))),
                    ..Default::default()
                }),
            );
        }
        eliminated.extend(component);
    }

    if !eliminated.is_empty() {
        scheme.parameters.retain(|v| !eliminated.contains(&v.uid));
        scheme.premises.retain(|p| {
            let mut keep = true;
            p.walk_held(&mut |held| {
                if let Held::Capability(v) = held {
                    keep &= !eliminated.contains(&v.uid);
                }
            });
            keep
        });
    }
    scheme.premises.extend(catch_bounds);
    poly.capability_scheme = scheme;
    if !replacements.is_empty() {
        let mut replace = ReplaceClauses {
            replacements: &replacements,
            terms: PredMemo::default(),
        };
        poly.rewrite_held(&mut replace);
    }
}

struct ReplaceClauses<'a> {
    replacements: &'a HashMap<Ports, Capabilities>,
    terms: PredMemo,
}

impl HeldRewriter for ReplaceClauses<'_> {
    fn capabilities(&mut self, capabilities: &Capabilities) -> Option<Capabilities> {
        self.replacements.get(&ports(capabilities)?).cloned()
    }

    fn held_term(&mut self, held: &mut dyn TermHolder) -> bool {
        let terms = self.terms.clone();
        rewrite_held_term(&terms, held, |term| term.rewrite_held(self))
    }
}
