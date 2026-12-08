//! Generalization of the checked constraint graph.

use super::Solver;
use super::held::{Held, HeldKey, HeldRewriter, HeldVisitor, HoldsSolverState, visit_handles};
use crate::ccl::capabilities::{
    Capability, CapabilityFlow, CapabilityPremise, CapabilityScheme, CapabilityVar,
    CapabilityVarId, Requirement, registered_ordering,
};
use crate::ccl::free_names::{EVERY_READ, HeldNames};
use crate::ccl::infer_var::{InferBounds, Telescope, has_suspended_memberships};
use crate::ccl::subst::Subst;
use crate::ccl::ty::{
    FunKindVar, FunKindVarId, FunctionKindBound, FunctionKindScheme, HeldTerm, KindPin, PolyType,
    SubtypeContext, SubtypeRequirement, TraitRequirement, TypeLetExit, TypeParam, TypeParamId,
    TypeParameterBinding,
};
use crate::ccl::{Bound, InferVar, InferVarId, Level, Name, Type};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

mod clauses;

pub(super) fn fresh_clause_spelling(
    taken: &mut HashSet<smol_str::SmolStr>,
    stem: &str,
) -> smol_str::SmolStr {
    (0..)
        .map(|i| match i {
            0 => smol_str::SmolStr::new(stem),
            i => smol_str::SmolStr::new(format!("{stem}{i}")),
        })
        .find(|s| taken.insert(s.clone()))
        .expect("an unbounded supply of spellings")
}

/// The native constraints of a scheme after elimination.
#[derive(Debug, Default)]
pub(super) struct Reduction {
    representatives: HashMap<InferVarId, Replacement>,
    bounds: HashMap<InferVarId, InferBounds>,
    term_type_witnesses: HashMap<InferVarId, Type>,
}

/// The witness for an eliminated variable, with the substitution into its scope.
#[derive(Debug, Clone)]
struct Replacement {
    variable: Rc<InferVar>,
    into: Subst,
}

impl Reduction {
    #[cfg(test)]
    pub(super) fn of<'t>(
        solver: &mut Solver,
        cutoff: Level,
        roots: impl IntoIterator<Item = &'t Type>,
    ) -> Self {
        let inventory = Inventory::of(solver, cutoff, roots);
        Self::from_inventory(solver, cutoff, &Telescope::empty(), &inventory)
    }

    fn from_inventory(
        solver: &mut Solver,
        cutoff: Level,
        definition: &Telescope,
        inventory: &Inventory,
    ) -> Self {
        let mut originals = inventory.variables.clone();
        let mut graph = Graph::of(solver, cutoff, definition, inventory);
        let mut reduction = Self::default();
        let allows_element_view = |solver: &Solver, v: &InferVar| {
            inventory.has_only_subtype_bounds(solver, v) && !v.names_domain(solver)
        };
        let mut constrained_views = HashSet::new();
        for mut class in graph.equality_components(|relation, a, b| {
            relation.lower.subst.is_id()
                && relation.upper.subst.is_id()
                && a.level(solver) > cutoff
                && b.level(solver) > cutoff
                && !a.is_barrier()
                && !b.is_barrier()
                && a.telescope.iter().eq(b.telescope.iter())
                && a.has_same_witness_scope(solver, b)
        }) {
            class.sort_unstable_by_key(|id| (graph.vertices[id].variable.level(solver), *id));
            let representative = Rc::clone(&graph.vertices[&class[0]].variable);
            if representative
                .telescope
                .iter()
                .any(|n| n.elem_index().is_some())
                && class
                    .iter()
                    .any(|id| !allows_element_view(solver, &graph.vertices[id].variable))
            {
                constrained_views.insert(representative.uid);
            }
            for &id in &class[1..] {
                let replacement = Replacement {
                    variable: Rc::clone(&representative),
                    into: Subst::id(),
                };
                graph.identify(solver, id, &replacement);
                reduction.representatives.insert(id, replacement);
            }
        }
        // An element index belongs to the stored refinement. A suspension that names
        // it uses the source parameter at the substituted arguments.
        let mut views: Vec<_> = originals
            .iter()
            .filter(|view| {
                view.level(solver) > cutoff
                    && view
                        .telescope
                        .iter()
                        .any(|name| name.elem_index().is_some())
                    && allows_element_view(solver, view)
            })
            .filter_map(|view| element_view(solver, view).map(|source| (view, source)))
            .collect();
        views.sort_unstable_by_key(|(view, _)| view.uid);
        for (view, (mut variable, mut into)) in views {
            let id = reduction.representative(view).uid;
            if constrained_views.contains(&id) || reduction.representatives.contains_key(&id) {
                continue;
            }
            // Whole-variable equalities may already have moved the view or its source.
            while let Some(earlier) = reduction.representatives.get(&variable.uid) {
                into = Subst::then_in(solver, &earlier.into, &into, &earlier.variable.telescope);
                variable = Rc::clone(&earlier.variable);
            }
            if variable.level(solver) <= cutoff
                || !reduction.can_place(solver, cutoff, definition, id, &variable)
            {
                continue;
            }
            let replacement = Replacement { variable, into };
            graph.identify(solver, id, &replacement);
            reduction.representatives.insert(id, replacement);
        }
        while let Some(id) = graph.pending.pop_first() {
            let Some(vertex) = graph.vertices.get(&id) else {
                continue;
            };
            if !vertex.private {
                continue;
            }
            // An extremal bound witnesses an existential variable when it entails
            // the other bounds on its side and fits the original's scope.
            let candidate = [
                (&vertex.incidences.below, true),
                (&vertex.incidences.above, false),
            ]
            .into_iter()
            .filter(|&(_, below)| below || vertex.result_source.is_none())
            .find_map(|(side, below)| graph.witness(solver, cutoff, vertex, side, below));
            let Some(candidate) = candidate else { continue };
            if (vertex.result_source.is_some()
                || vertex.independent_kind
                || vertex.variable.stands_for(solver).is_some()
                || !vertex.variable.suspensions(solver).is_empty())
                && !vertex
                    .variable
                    .telescope
                    .iter()
                    .eq(candidate.variable.telescope.iter())
                && !reduction.can_place(solver, cutoff, definition, id, &candidate.variable)
            {
                continue;
            }
            graph.identify(solver, id, &candidate);
            reduction.representatives.insert(id, candidate);
        }
        let representatives: HashSet<_> = reduction
            .representatives
            .values()
            .map(|r| r.variable.uid)
            .collect();
        for mut class in graph.equality_components(|relation, a, b| {
            a.level(solver) > cutoff
                && b.level(solver) > cutoff
                && !a.is_barrier()
                && !b.is_barrier()
                && a.has_same_witness_scope(solver, b)
                && same_typed_telescope(solver, definition, relation, a, b)
        }) {
            class.sort_unstable_by_key(|id| (graph.vertices[id].variable.level(solver), *id));
            // Every family in the cycle is equal pointwise. Choose a representative
            // for each kind so identifying families preserves their kind incidences.
            let mut by_kind = HashMap::new();
            for id in class {
                let variable = &graph.vertices[&id].variable;
                let representative = by_kind
                    .entry(variable.fun_kind().uid)
                    .or_insert_with(|| Rc::clone(variable));
                if id == representative.uid {
                    continue;
                }
                if representatives.contains(&id)
                    || !inventory.has_only_subtype_bounds(solver, variable)
                    || variable.names_domain(solver)
                    || variable.stands_for(solver).is_some()
                    || variable
                        .suspensions(solver)
                        .iter()
                        .any(|(_, reading)| has_suspended_memberships(solver, reading))
                    || !reduction.can_place(solver, cutoff, definition, id, representative)
                {
                    continue;
                }
                let replacement = Replacement {
                    variable: Rc::clone(representative),
                    into: telescope_rename(representative, variable),
                };
                graph.identify(solver, id, &replacement);
                reduction.representatives.insert(id, replacement);
            }
        }
        // Resolve and shorten each chain before transporting the stored incidences.
        for id in reduction
            .representatives
            .keys()
            .copied()
            .collect::<Vec<_>>()
        {
            let mut path = Vec::new();
            let mut at = id;
            while let Some(next) = reduction.representatives.get(&at) {
                path.push((at, next.clone()));
                at = next.variable.uid;
            }
            let mut tail: Option<Replacement> = None;
            for (id, mut replacement) in path.into_iter().rev() {
                if let Some(next) = &tail {
                    replacement.into = Subst::then_in(
                        solver,
                        &next.into,
                        &replacement.into,
                        &next.variable.telescope,
                    );
                    replacement.variable = Rc::clone(&next.variable);
                }
                tail = Some(replacement.clone());
                reduction.representatives.insert(id, replacement);
            }
        }
        reduction.find_term_type_witnesses(solver, cutoff, inventory, &graph, &originals);
        if !reduction.representatives.is_empty() {
            let mut changed: HashSet<_> = reduction
                .representatives
                .values()
                .map(|r| r.variable.uid)
                .collect();
            for v in &originals {
                if v.level(solver) > cutoff
                    && has_eliminated_neighbor(v.bounds(solver), &reduction.representatives)
                {
                    changed.insert(reduction.representative(v).uid);
                }
            }
            originals.sort_unstable_by_key(|v| {
                let representative = reduction.representative(v).uid;
                (representative, v.uid != representative, v.uid)
            });
            for v in originals {
                if v.level(solver) <= cutoff {
                    continue;
                }
                let mut bounds = v.bounds(solver).clone();
                let owner = reduction.representative(&v);
                if !changed.contains(&owner.uid) {
                    continue;
                }
                transport_bounds(solver, &mut bounds, &v, &reduction.representatives);
                reduction
                    .bounds
                    .entry(owner.uid)
                    .or_default()
                    .conjoin(&bounds);
            }
            for (id, bounds) in &mut reduction.bounds {
                if !graph.vertices[id].variable.is_barrier() {
                    canonicalize(bounds, *id);
                }
            }
        }
        reduction
    }

    /// A private expression type with one closed lower bound can use that type
    /// to witness the already-checked expression.
    fn find_term_type_witnesses(
        &mut self,
        solver: &Solver,
        cutoff: Level,
        inventory: &Inventory,
        graph: &Graph,
        originals: &[Rc<InferVar>],
    ) {
        let mut candidates: HashSet<_> = inventory
            .observed
            .iter()
            .filter(|(_, only_expression_types)| **only_expression_types)
            .map(|(&id, _)| self.representatives.get(&id).map_or(id, |r| r.variable.uid))
            .filter(|id| graph.vertices[id].variable.level(solver) > cutoff)
            .collect();
        if candidates.is_empty() {
            return;
        }
        for variable in originals {
            let id = self.representative(variable).uid;
            if candidates.contains(&id)
                && (inventory.observed.get(&variable.uid) == Some(&false)
                    || !inventory.has_only_subtype_bounds(solver, variable)
                    || variable.names_domain(solver)
                    || variable.stands_for(solver).is_some()
                    || !variable.witness_scopes(solver).is_empty()
                    || variable.fun_kind().has_constraints(solver))
            {
                candidates.remove(&id);
            }
        }
        self.term_type_witnesses = candidates
            .into_iter()
            .filter_map(|id| {
                let vertex = &graph.vertices[&id];
                if !vertex.incidences.above.is_empty() {
                    return None;
                }
                let mut lowers = vertex.incidences.below.iter().map(|&i| &graph.relations[i]);
                let bound = lowers.next()?;
                let EndpointType::Structure(i) = bound.lower.ty else {
                    return None;
                };
                if !bound.lower.subst.is_id()
                    || !bound.upper.subst.is_id()
                    || !lowers.all(|other| other == bound)
                {
                    return None;
                }
                let ty = &graph.structures[i];
                closed_witness(ty).then(|| (id, ty.clone()))
            })
            .collect();
    }

    /// Quantifying the representative reads the types of its indices. Those types
    /// must remain expressible after replacing the variable they may refer to.
    fn can_place(
        &self,
        solver: &Solver,
        cutoff: Level,
        definition: &Telescope,
        eliminated: InferVarId,
        representative: &Rc<InferVar>,
    ) -> bool {
        let mut pending = vec![Rc::clone(representative)];
        let mut seen = HashSet::new();
        let mut indices = HashSet::new();
        while let Some(variable) = pending.pop() {
            if variable.uid == eliminated {
                return false;
            }
            if variable.level(solver) <= cutoff || !seen.insert(variable.uid) {
                continue;
            }
            let mut read = |held| {
                if let Held::Infer(v) = held {
                    pending.push(v);
                }
            };
            if let Some(replacement) = self.representatives.get(&variable.uid) {
                replacement
                    .into
                    .walk_held_payloads(&mut visit_handles(1, &mut read));
                read(Held::Infer(Rc::clone(&replacement.variable)));
                continue;
            }
            for name in variable.telescope.iter().filter(|name| {
                !definition.contains(name)
                    && !variable
                        .opaque()
                        .is_some_and(|opaque| opaque.contains(name))
            }) {
                if indices.insert(name.clone()) {
                    let Some(domain) = solver.binder_domains.get(name) else {
                        return false;
                    };
                    domain.walk_held(&mut visit_handles(1, &mut read));
                }
            }
        }
        true
    }

    pub(super) fn contains(&self, var: &InferVar) -> bool {
        self.representatives.contains_key(&var.uid)
            || self.term_type_witnesses.contains_key(&var.uid)
    }

    fn representative<'a>(&'a self, var: &'a Rc<InferVar>) -> &'a Rc<InferVar> {
        self.representatives
            .get(&var.uid)
            .map_or(var, |replacement| &replacement.variable)
    }

    pub(super) fn bounds<'a>(&'a self, var: &InferVar) -> Option<&'a InferBounds> {
        self.bounds.get(&var.uid)
    }

    #[cfg(test)]
    pub(super) fn is_empty(&self) -> bool {
        self.representatives.is_empty() && self.term_type_witnesses.is_empty()
    }
}

fn closed_witness(ty: &Type) -> bool {
    ty.names_no_variable()
        && !super::held::has_solver_handles(ty)
        && crate::ccl::subst::type_free_vars(ty).is_empty()
        && crate::ccl::ty::witness_references(ty).is_empty()
}

/// The defining equality of a suspension in a stored refinement's scope.
fn element_view(solver: &Solver, view: &InferVar) -> Option<(Rc<InferVar>, Subst)> {
    let bounds = view.bounds(solver);
    bounds.lower().iter().find_map(|lower| {
        let source = lower.variable()?;
        (source.uid < view.uid
            && source.fun_kind().uid == view.fun_kind().uid
            && source.has_same_witness_scope(solver, view)
            && lower.self_subst.is_id()
            && !lower.ty_subst.is_id()
            && lower.ty_subst.is_term_substitution()
            && (lower.ty_subst.binders().all(|name| {
                !source.telescope.contains(name)
                    || lower
                        .ty_subst
                        .renamed(name)
                        .is_none_or(|to| to.elem_index().is_some())
            }) || source
                .suspensions(solver)
                .iter()
                .any(|(subst, target)| target.uid == view.uid && *subst == lower.ty_subst))
            && bounds.upper().iter().any(|upper| {
                upper.self_subst.is_id() && lower.ty == upper.ty && lower.ty_subst == upper.ty_subst
            }))
        .then(|| (Rc::clone(source), lower.ty_subst.clone()))
    })
}

fn has_eliminated_neighbor(
    bounds: &InferBounds,
    representatives: &HashMap<InferVarId, Replacement>,
) -> bool {
    bounds
        .lower()
        .iter()
        .chain(bounds.upper().iter())
        .filter_map(Bound::variable)
        .chain(bounds.incoming_variables())
        .any(|v| representatives.contains_key(&v.uid))
}

/// Move each endpoint's substitution along its witness. An incoming adjacency
/// is an identity-frame relation; when that frame changes it becomes a lower bound.
fn transport_bounds(
    solver: &mut Solver,
    bounds: &mut InferBounds,
    owner: &Rc<InferVar>,
    representatives: &HashMap<InferVarId, Replacement>,
) {
    let identity = Subst::id();
    let new_owner = representatives.get(&owner.uid);
    let owner_id = new_owner.map_or(owner.uid, |r| r.variable.uid);
    let own = new_owner.map_or(&identity, |r| &r.into);
    let owner_scope = new_owner.map_or(&owner.telescope, |r| &r.variable.telescope);
    let transport = |solver: &mut Solver, bound: &mut Bound| {
        if !own.is_id() {
            bound.self_subst = Subst::then_in(solver, own, &bound.self_subst, owner_scope);
            bound.rendered = Default::default();
        }
        if let Some(var) = bound.variable()
            && let Some(r) = representatives.get(&var.uid)
        {
            bound.ty = Type::Infer(Rc::clone(&r.variable));
            if !r.into.is_id() {
                bound.ty_subst =
                    Subst::then_in(solver, &r.into, &bound.ty_subst, &r.variable.telescope);
                bound.rendered = Default::default();
            }
        }
    };
    for bound in bounds.lower_mut() {
        transport(solver, bound);
    }
    for bound in bounds.upper_mut() {
        transport(solver, bound);
    }
    let mut scoped = Vec::new();
    bounds.map_incoming(
        |var| {
            let r = representatives.get(&var.uid);
            let content = r.map_or(&identity, |r| &r.into);
            let var = r.map_or(var, |r| &r.variable);
            if own.is_id() && content.is_id() {
                Some(Rc::clone(var))
            } else {
                scoped.push(Bound {
                    origin: None,
                    self_subst: own.clone(),
                    ty: Type::Infer(Rc::clone(var)),
                    ty_subst: content.clone(),
                    rendered: Default::default(),
                });
                None
            }
        },
        owner_id,
    );
    bounds.lower_mut().extend(scoped);
}

/// A reflexive relation contributes nothing. Keep distinct origins of plain edges and
/// keep a barrier's bound indices in order.
fn canonicalize(bounds: &mut InferBounds, owner: InferVarId) {
    fn side(records: &mut Vec<Bound>, owner: InferVarId) {
        let mut seen = HashMap::<InferVarId, Vec<_>>::new();
        records.retain(|bound| {
            let Some(var) = bound.variable() else {
                return true;
            };
            if var.uid == owner && bound.self_subst == bound.ty_subst {
                return false;
            }
            if !bound.same_scope() {
                return true;
            }
            let origins = seen.entry(var.uid).or_default();
            if origins.contains(&bound.origin) {
                false
            } else {
                origins.push(bound.origin);
                true
            }
        });
    }
    side(bounds.lower_mut(), owner);
    side(bounds.upper_mut(), owner);
}

/// A bound throughout the variable's scope entails the same bound at any typed argument.
fn subtype_bounds<'a>(
    solver: &mut Solver,
    bounds: &'a [Bound],
) -> impl Iterator<Item = &'a Bound> + use<'a> {
    let mut omitted = Vec::new();
    for (i, asked) in bounds.iter().enumerate() {
        if asked.self_subst.is_id()
            || !asked.self_subst.is_term_substitution()
            || asked.self_subst.invert().is_some()
        {
            continue;
        }
        let implied = solver.read(|solver| {
            bounds.iter().any(|given| {
                crate::ccl::ty::cmp_type_for_term(&given.ty, &asked.ty).is_eq()
                    && given
                        .instance_subst(solver, &asked.self_subst)
                        .is_some_and(|at| at.cmp_for_scheme(&asked.ty_subst).is_eq())
            })
        });
        if implied {
            omitted.push(i);
        }
    }
    bounds
        .iter()
        .enumerate()
        .filter_map(move |(i, bound)| omitted.binary_search(&i).is_err().then_some(bound))
}

/// The source definitions demanded by values a scheme's type positions read.
struct LexicalReads {
    outer: Telescope,
    pending: BTreeSet<Name>,
    seen: HashSet<Name>,
}

#[derive(Default)]
struct Inventory {
    pending: Vec<Held>,
    seen: HashSet<HeldKey>,
    /// Whether all direct reads of a variable are in inferred expression types.
    observed: HashMap<InferVarId, bool>,
    expression_types: Vec<bool>,
    result: Option<(InferVarId, InferVarId)>,
    kind_uses: HashMap<FunKindVarId, u8>,
    parameters: HashSet<TypeParamId>,
    terms: HashSet<*const HeldTerm>,
    ordering_views: HashSet<*const crate::ccl::capabilities::OrderableIfRequiredBy>,
    variables: Vec<Rc<InferVar>>,
    kinds: Vec<Rc<FunKindVar>>,
    capability_variables: Vec<Rc<CapabilityVar>>,
    /// The same premises supply the inventory's dependencies and the exported scheme.
    capability_premises: HashMap<CapabilityVarId, Vec<CapabilityPremise>>,
    orderings: Vec<Requirement>,
    obligations: Vec<Rc<super::traits::TraitObligation>>,
    let_exits: HashSet<Name>,
    omitted_indices: HashSet<Name>,
    reads: HashSet<Name>,
    /// Whether a term reads a positional binder when considering removal of formal indices.
    reads_indices: Option<bool>,
    lexical_reads: Option<LexicalReads>,
    names: HeldNames,
}

impl Inventory {
    fn of<'t>(solver: &Solver, cutoff: Level, roots: impl IntoIterator<Item = &'t Type>) -> Self {
        let mut out = Self::default();
        for ty in roots {
            ty.walk_held(&mut out);
        }
        out.finish(solver, cutoff, false, |_, _| true)
    }

    fn for_scheme(solver: &Solver, cutoff: Level, definition: &Telescope, poly: &PolyType) -> Self {
        Self::with_omitted_indices(solver, cutoff, definition, poly, HashSet::new(), false)
    }

    fn with_omitted_indices(
        solver: &Solver,
        cutoff: Level,
        definition: &Telescope,
        poly: &PolyType,
        omitted_indices: HashSet<Name>,
        track_indices: bool,
    ) -> Self {
        let mut roots = Self {
            omitted_indices,
            reads_indices: track_indices.then_some(false),
            lexical_reads: (!solver.lexical_definitions.is_empty()).then(|| LexicalReads {
                outer: definition.clone(),
                pending: BTreeSet::new(),
                seen: HashSet::new(),
            }),
            ..Self::default()
        };
        if let Type::Fun {
            fun_kind: crate::ccl::FunKind::Compute,
            domain,
            codomain,
            ..
        } = &poly.body
            && let (Type::Infer(input), Type::Infer(result)) = (&**domain, &**codomain)
        {
            roots.result = Some((result.uid, input.uid));
        }
        poly.walk_held(&mut roots);
        let mut domains = HashSet::new();
        roots.finish(solver, cutoff, true, |inventory, held| {
            if let Held::Infer(variable) = held {
                inventory.walk_index_types(solver, cutoff, definition, variable, &mut domains);
            }
            if let Held::FunKind(kind) = held
                && !kind.is_quantified()
                && kind.level(solver) > cutoff
            {
                let names = kind_bounds(solver, kind, carries_witness_ranges(solver, kind))
                    .flat_map(|(_, other, frame)| kind_frame_names(kind, &other, &frame));
                for name in names {
                    if !definition.contains(&name)
                        && domains.insert(name.clone())
                        && let Some(domain) = solver.binder_domains.get(&name)
                    {
                        domain.walk_held(inventory);
                    }
                }
            }
            true
        })
    }

    fn project_indices(
        self,
        solver: &Solver,
        cutoff: Level,
        definition: &Telescope,
        poly: &PolyType,
    ) -> Self {
        // A lexical binder indexes a type family when a constraint observes its value.
        // Consider the function's parameters, transparent lets carried by scope exits, and
        // private names checked by its result barriers. Restore each index a retained constraint
        // or index type reads. A positional read can name one of the parameters, so keep their
        // indices when the walk finds one.
        let mut omitted = self.let_exits.clone();
        omitted.extend(
            self.variables
                .iter()
                .filter_map(|v| v.opaque().filter(|_| v.level(solver) > cutoff))
                .flat_map(|private| private.iter().cloned()),
        );
        let formals: HashSet<_> = match poly.body.former() {
            Type::Fun { binder, .. } => binder.names().cloned().collect(),
            _ => HashSet::new(),
        };
        omitted.extend(formals.iter().cloned());
        omitted.retain(|name| !definition.contains(name));
        while !omitted.is_empty() {
            let projected = Self::with_omitted_indices(
                solver,
                cutoff,
                definition,
                poly,
                omitted.clone(),
                !formals.is_empty(),
            );
            let before = omitted.len();
            omitted.retain(|name| {
                !projected.reads.contains(name)
                    && !(formals.contains(name) && projected.reads_indices == Some(true))
            });
            if omitted.len() == before {
                return projected;
            }
        }
        self
    }

    fn finish(
        mut self,
        solver: &Solver,
        cutoff: Level,
        project: bool,
        mut enter: impl FnMut(&mut Self, &Held) -> bool,
    ) -> Self {
        let out = &mut self;
        let mut boundary = HashSet::new();
        let mut deferred = Vec::new();
        let mut reading_boundary = project;
        let mut collection_watches = HashMap::new();
        loop {
            let Some(held) = out.pending.pop() else {
                if out.walk_lexical_reads(solver) {
                    continue;
                }
                if !reading_boundary {
                    break;
                }
                reading_boundary = false;
                out.pending = std::mem::take(&mut deferred);
                continue;
            };
            // Discover the capability positions in the type graph before following the
            // generating premises of any capability variable.
            if reading_boundary && let Held::Capability(c) = &held {
                if boundary.insert(c.uid) {
                    deferred.push(held);
                }
                continue;
            }
            if !out.seen.insert(held.key()) || !enter(out, &held) {
                continue;
            }
            if let Held::Infer(v) = &held {
                // The scheme records its own barrier's private names separately. A
                // captured barrier still shares its original scope with its definition.
                if let Some(private) = v.opaque()
                    && v.level(solver) <= cutoff
                {
                    out.read_names(private.iter());
                }
                out.variables.push(Rc::clone(v));
            }
            if let Held::FunKind(k) = &held
                && !k.is_quantified()
            {
                out.kinds.push(Rc::clone(k));
            }
            if let Held::Capability(c) = &held
                && !c.is_quantified()
            {
                out.capability_variables.push(Rc::clone(c));
                if c.level(solver) > cutoff {
                    let mut premises = c.generating_premises(solver);
                    if project {
                        premises.retain(|p| match p {
                            CapabilityPremise::Contains { value, .. } => match &value.item {
                                Capability::Requires(r) => {
                                    !r.discharged_in_scheme(solver, cutoff, &boundary)
                                }
                                _ => true,
                            },
                            _ => true,
                        });
                    }
                    for p in &premises {
                        p.walk_held(out);
                    }
                    if project {
                        out.capability_premises.insert(c.uid, premises);
                    }
                    for dependent in c.upper_dependents(solver) {
                        out.held(Held::Capability(dependent));
                    }
                    for (obligation, _) in c.trait_effects(solver) {
                        out.held(Held::Obligation(obligation));
                    }
                }
                continue;
            }
            if let Held::Ordering(r) = &held
                && !held.is_quantified()
            {
                let id = r.ordering().expect("ordering handle").id;
                let canonical = registered_ordering(solver, id).unwrap_or(r).clone();
                canonical.walk_held(out);
                out.orderings.push(canonical);
            }
            if let Held::Obligation(o) = &held {
                out.obligations.push(Rc::clone(o));
                if let Some(relation) = o.relation() {
                    relation.walk_held(out);
                }
                continue;
            }
            if held.level(solver).is_none_or(|level| level > cutoff) {
                if project && let Held::FunKind(kind) = &held {
                    if kind.is_quantified() {
                        continue;
                    }
                    let edges = kind_bounds(solver, kind, carries_witness_ranges(solver, kind))
                        .map(|(_, other, frame)| (other, frame));
                    Held::walk_kind_records(kind, edges, out);
                } else {
                    held.walk_records(solver, out, |obligation| {
                        !project
                            || !*collection_watches
                                .entry(obligation.uid)
                                .or_insert_with(|| obligation.collection_bound_answers(solver))
                    });
                }
            }
        }
        self
    }

    fn walk_lexical_reads(&mut self, solver: &Solver) -> bool {
        let Some(reads) = &mut self.lexical_reads else {
            return false;
        };
        let definitions: Vec<_> = std::mem::take(&mut reads.pending)
            .into_iter()
            .filter(|name| !reads.outer.contains(name) && reads.seen.insert(name.clone()))
            .filter_map(|name| solver.lexical_definitions.get(&name))
            .collect();
        for definition in &definitions {
            if self.enter_term(definition) {
                definition.walk_held(self);
                self.leave_term(definition);
            }
        }
        !definitions.is_empty()
    }

    /// Index types can observe a suspension or kind even when the current premises do not read it.
    fn index_uses(&self, solver: &Solver, cutoff: Level, definition: &Telescope) -> Self {
        let mut uses = Self {
            omitted_indices: self.omitted_indices.clone(),
            ..Self::default()
        };
        let mut domains = HashSet::new();
        let mut read = |uses: &mut Self, variable: &InferVar| {
            uses.walk_index_types(solver, cutoff, definition, variable, &mut domains);
        };
        for variable in &self.variables {
            read(&mut uses, variable);
        }
        uses.finish(solver, cutoff, false, |uses, held| {
            if self.seen.contains(&held.key()) {
                return false;
            }
            if let Held::Infer(variable) = held {
                read(uses, variable);
            }
            true
        })
    }

    /// A scheme projects index domains as types. Their handles and call proofs
    /// are dependencies just like the ones in its endpoints.
    fn walk_index_types(
        &mut self,
        solver: &Solver,
        cutoff: Level,
        definition: &Telescope,
        variable: &InferVar,
        visited: &mut HashSet<Name>,
    ) {
        if variable.level(solver) <= cutoff {
            return;
        }
        let domains: Vec<_> = scheme_indices(variable, definition, &self.omitted_indices)
            .filter_map(|name| {
                let domain = solver.binder_domains.get(name)?;
                (!matches!(domain, Type::Infer(v) if v.uid == variable.uid)
                    && visited.insert(name.clone()))
                .then_some(domain)
            })
            .collect();
        for domain in domains {
            domain.walk_held(self);
        }
    }

    fn has_only_subtype_bounds(&self, solver: &Solver, variable: &InferVar) -> bool {
        variable.has_only_subtype_bounds(solver, |watch| {
            self.seen.contains(&HeldKey::Obligation(watch.uid))
        })
    }

    fn read_names<'n>(&mut self, names: impl IntoIterator<Item = &'n Name>) {
        if !self.omitted_indices.is_empty() {
            self.reads.extend(
                names
                    .into_iter()
                    .filter(|name| self.omitted_indices.contains(*name))
                    .cloned(),
            );
        }
    }

    fn parameter(&mut self, p: &TypeParam) {
        if self.parameters.insert(p.id) {
            if p.opened_at.is_some() {
                for domain in p.index_domains() {
                    domain.walk_held(self);
                }
            }
            for t in p
                .bound
                .iter()
                .chain(p.lower.iter().map(|(t, _)| t))
                .chain(p.upper.iter().map(|(t, _)| t))
            {
                t.walk_held(self);
            }
        }
    }
}

fn scheme_indices<'v>(
    variable: &'v InferVar,
    definition: &'v Telescope,
    omitted_indices: &'v HashSet<Name>,
) -> impl Iterator<Item = &'v Name> {
    variable.telescope.iter().filter(|name| {
        !definition.contains(name)
            && !omitted_indices.contains(name)
            && !variable
                .opaque()
                .is_some_and(|opaque| opaque.contains(name))
    })
}

fn carries_witness_ranges(solver: &Solver, kind: &FunKindVar) -> bool {
    !matches!(kind.resolved_in(solver), KindPin::Plain | KindPin::Compute)
}

/// The term binders used when a kind's frame carries a range between two scopes.
fn kind_frame_names(
    kind: &FunKindVar,
    other: &crate::ccl::ty::FunKind,
    frame: &Subst,
) -> BTreeSet<Name> {
    let mut names = frame.mentioned_names();
    names.retain(|name| {
        kind.telescope.contains(name)
            || matches!(other, crate::ccl::ty::FunKind::Var(kind) if kind.telescope.contains(name))
    });
    names
}

/// The same edges supply the scheme's dependencies and its kind premises.
fn kind_bounds(
    solver: &Solver,
    kind: &FunKindVar,
    carries_ranges: bool,
) -> impl Iterator<Item = (bool, crate::ccl::ty::FunKind, Subst)> {
    use crate::ccl::ty::FunKind;
    [true, false].into_iter().flat_map(move |lower| {
        kind.recorded_bounds(solver, lower)
            .iter()
            .filter_map(move |bound| {
                let other = bound.other.clone();
                if carries_ranges {
                    let mut frame = bound.frame().into_owned();
                    frame.normalize_witness_respellings(solver);
                    Some((lower, other, frame))
                } else if matches!(other, FunKind::Data(None) | FunKind::Compute) {
                    None
                } else {
                    Some((lower, other, Subst::id()))
                }
            })
    })
}

impl HeldVisitor for Inventory {
    fn held(&mut self, held: Held) {
        if let Held::Infer(v) = &held {
            let inferred = self.expression_types.last() == Some(&true);
            match self.observed.entry(v.uid) {
                std::collections::hash_map::Entry::Vacant(entry) => {
                    entry.insert(inferred);
                }
                std::collections::hash_map::Entry::Occupied(mut entry) => {
                    *entry.get_mut() &= inferred;
                    if self.result.is_some_and(|(result, _)| result == v.uid) {
                        self.result = None;
                    }
                }
            }
        }
        if let Held::FunKind(kind) = &held {
            let count = self.kind_uses.entry(kind.uid).or_default();
            *count = (*count + 1).min(2);
        }
        self.pending.push(held);
    }

    fn subtype_neighbor(&mut self, variable: Rc<InferVar>) {
        self.pending.push(Held::Infer(variable));
    }

    fn project_bound_frame(&mut self, frame: &Subst) -> Option<Subst> {
        self.let_exits.extend(frame.let_binders().cloned());
        match frame.omit_let_binders(&self.omitted_indices) {
            std::borrow::Cow::Borrowed(_) => None,
            std::borrow::Cow::Owned(frame) => Some(frame),
        }
    }

    fn substitution(&mut self, frame: &Subst) {
        if !self.omitted_indices.is_empty() {
            frame.visit_mentioned_names(|name| {
                if name.pi_bound_index().is_some()
                    && let Some(reads_indices) = &mut self.reads_indices
                {
                    *reads_indices = true;
                }
                if self.omitted_indices.contains(&name) {
                    self.reads.insert(name);
                }
            });
        }
    }

    fn trait_requirement(&mut self, requirement: &TraitRequirement) {
        self.read_names(&requirement.terms);
    }

    fn effect(&mut self, effect: &crate::ccl::capabilities::Effect) {
        self.read_names(effect.variable());
    }

    fn type_node(&mut self, ty: &Type) {
        match ty {
            Type::Param(p) => self.parameter(p),
            Type::FamilyApp(app) => self.parameter(&app.param),
            Type::ChanDom(name, _) => self.read_names([name]),
            Type::Let(binding) => self.read_names([&binding.name]),
            Type::BarrierHole(private) => self.read_names(private.iter()),
            Type::Poly(poly) => {
                let names = poly
                    .result_barriers
                    .iter()
                    .flat_map(|barrier| barrier.private.iter())
                    .chain(
                        poly.function_kinds
                            .bindings
                            .iter()
                            .flat_map(|binding| &binding.indices),
                    );
                self.read_names(names);
            }
            _ => {}
        }
    }

    fn enter_ordering(&mut self, requirement: &Requirement) -> bool {
        self.ordering_views.insert(Rc::as_ptr(
            requirement.ordering().expect("ordering requirement"),
        ))
    }

    fn enter_expression_type(&mut self, inferred: bool) {
        self.expression_types.push(inferred);
    }

    fn leave_expression_type(&mut self) {
        self.expression_types.pop();
    }

    fn enter_term(&mut self, term: &Rc<HeldTerm>) -> bool {
        if !self.terms.insert(Rc::as_ptr(term)) {
            return false;
        }
        if let Some(reads) = &mut self.lexical_reads {
            reads.pending.extend(
                self.names
                    .read(term, crate::ccl::free_names::VALUE_READS)
                    .iter()
                    .cloned(),
            );
        }
        if self.reads_indices == Some(false) && crate::ccl::ty::reads_an_index(term) {
            self.reads_indices = Some(true);
        }
        if !self.omitted_indices.is_empty() {
            let reads = crate::ccl::free_names::Reads {
                capabilities: true,
                ..EVERY_READ
            };
            let names = self.names.read(term, reads);
            self.read_names(&*names);
        }
        true
    }
}

/// Selecting a witness for a type variable must preserve its kind constraints too.
/// A kind that remains in the representative's native records is copied, with all its
/// facts, even though its type variable goes away.
fn carries_kind(
    solver: &mut Solver,
    representative: &Rc<InferVar>,
    eliminated: &Rc<InferVar>,
    into: &Subst,
) -> bool {
    let (keep, gone) = (representative.fun_kind(), eliminated.fun_kind());
    if keep.uid == gone.uid {
        return into.binders_in(&keep.telescope).is_id();
    }
    let back = match into.invert() {
        Some(back) => back,
        None if into.respelling_target().is_some() => Bound::render_comparison(
            solver,
            into,
            &Type::Infer(Rc::clone(eliminated)),
            &Subst::id(),
        ),
        None => return false,
    };
    keep.level(solver) == gone.level(solver)
        && keep
            .lower_edges(solver)
            .into_iter()
            .chain(keep.upper_edges(solver))
            .any(|(k, edge)| {
                matches!(k, crate::ccl::FunKind::Var(v) if v.uid == gone.uid)
                    && edge == *back.binders_in(&gone.telescope)
            })
}

/// Incidence index of the stored subtype relations.
struct Graph {
    vertices: HashMap<InferVarId, Vertex>,
    structures: Vec<Type>,
    relations: Vec<Relation>,
    pending: BTreeSet<InferVarId>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum EndpointType {
    Variable(InferVarId),
    Structure(usize),
}

impl EndpointType {
    fn variable(self) -> Option<InferVarId> {
        match self {
            Self::Variable(id) => Some(id),
            Self::Structure(_) => None,
        }
    }
}

#[derive(Clone, PartialEq)]
struct Endpoint {
    ty: EndpointType,
    subst: Subst,
}

impl Endpoint {
    fn same_view(&self, other: &Self) -> bool {
        self.ty == other.ty && self.subst.cmp_for_scheme(&other.subst).is_eq()
    }
}

#[derive(Clone, PartialEq)]
struct Relation {
    lower: Endpoint,
    upper: Endpoint,
}

impl Relation {
    fn endpoints(&self, reverse: bool) -> (&Endpoint, &Endpoint) {
        if reverse {
            (&self.upper, &self.lower)
        } else {
            (&self.lower, &self.upper)
        }
    }

    fn replace(&mut self, solver: &mut Solver, original: InferVarId, replacement: &Replacement) {
        for endpoint in [&mut self.lower, &mut self.upper] {
            if endpoint.ty == EndpointType::Variable(original) {
                endpoint.ty = EndpointType::Variable(replacement.variable.uid);
                endpoint.subst = Subst::then_in(
                    solver,
                    &replacement.into,
                    &endpoint.subst,
                    &replacement.variable.telescope,
                );
            }
        }
    }
}

fn telescope_rename(from: &InferVar, to: &InferVar) -> Subst {
    from.telescope
        .iter()
        .zip(to.telescope.iter())
        .fold(Subst::id(), |rename, (a, b)| rename.extended_rename(a, b))
}

/// Compare types in one scope using structural equality or a matching pair of stored bounds.
fn same_type_from_bounds(solver: &mut Solver, left: &Type, right: &Type) -> bool {
    use crate::ccl::ty::cmp_type_for_term;
    if cmp_type_for_term(left, right).is_eq() {
        return true;
    }
    [(left, right), (right, left)]
        .into_iter()
        .any(|(ty, other)| {
            let Type::Infer(variable) = ty else {
                return false;
            };
            let bounds = variable.bounds(solver);
            let (lower, upper) = (Rc::clone(bounds.lower()), Rc::clone(bounds.upper()));
            let mut holds_throughout = |bounds: &[Bound]| {
                bounds.iter().any(|bound| {
                    // A holder rename can come from comparison under a narrower domain.
                    // Read facts stated in the holder's own scope.
                    bound.self_subst.is_id()
                        && cmp_type_for_term(
                            &bound.ty_subst.apply_type_in(solver, &bound.ty),
                            other,
                        )
                        .is_eq()
                })
            };
            holds_throughout(&lower) && holds_throughout(&upper)
        })
}

/// Two bounds in the collection's own scope establish its domain after the
/// witness names are put in that scope. Projecting both domains through the
/// same collection replaces each of those names by the same positional witness.
fn same_projected_domain(
    solver: &Solver,
    domain: &Type,
    owner: &Rc<FunKindVar>,
    source: &Type,
    source_kind: &Rc<FunKindVar>,
) -> bool {
    use crate::ccl::ty::cmp_type_for_term;
    let owner = owner.shared_binders_owner(solver);
    if Rc::ptr_eq(owner, source_kind) && cmp_type_for_term(domain, source).is_eq() {
        return true;
    }
    let Type::Infer(domain) = domain else {
        return false;
    };
    if !owner.same_component(solver, source_kind) {
        return false;
    }
    let bounds = domain.bounds(solver);
    let reads_source = |bound: &Bound| {
        bound.self_subst.is_id()
            && cmp_type_for_term(&bound.ty, source).is_eq()
            && bound
                .ty_subst
                .respelling_target()
                .is_some_and(|kind| Rc::ptr_eq(kind.shared_binders_owner(solver), owner))
    };
    bounds.lower().iter().any(reads_source) && bounds.upper().iter().any(reads_source)
}

/// The two endpoint maps enumerate the same typed indices in the comparison's scope.
fn same_typed_telescope(
    solver: &mut Solver,
    definition: &Telescope,
    relation: &Relation,
    lower: &InferVar,
    upper: &InferVar,
) -> bool {
    let (left, right) = (&relation.lower.subst, &relation.upper.subst);
    let is_rename = |frame: &Subst, variable: &InferVar| {
        frame.is_term_substitution()
            && frame
                .binders()
                .all(|name| variable.telescope.contains(name) && frame.renamed(name).is_some())
    };
    if !is_rename(left, lower) || !is_rename(right, upper) {
        return false;
    }
    if lower.telescope.iter().count() != upper.telescope.iter().count() {
        return false;
    }
    let mut compared = HashSet::new();
    for (a, b) in lower.telescope.iter().zip(upper.telescope.iter()) {
        let at = left.renamed(a).unwrap_or(a);
        if at != right.renamed(b).unwrap_or(b)
            || !compared.insert(at)
            || ((definition.contains(a) || definition.contains(b)) && (a != b || a != at))
        {
            return false;
        }
    }
    let into = telescope_rename(lower, upper);
    into.is_id()
        || solver.read(|solver| {
            lower
                .telescope
                .iter()
                .zip(upper.telescope.iter())
                .all(|(a, b)| {
                    if definition.contains(a) {
                        return true;
                    }
                    let Some(left) = solver.binder_domains.get(a).cloned() else {
                        return false;
                    };
                    let Some(right) = solver.binder_domains.get(b).cloned() else {
                        return false;
                    };
                    let left = into.apply_type_in(solver, &left);
                    same_type_from_bounds(solver, &left, &right)
                })
        })
}

struct Vertex {
    variable: Rc<InferVar>,
    private: bool,
    result_source: Option<InferVarId>,
    independent_kind: bool,
    incidences: Incidences,
}

#[derive(Default)]
struct Incidences {
    below: BTreeSet<usize>,
    above: BTreeSet<usize>,
}

impl Incidences {
    fn outgoing(&self, reverse: bool) -> &BTreeSet<usize> {
        if reverse { &self.below } else { &self.above }
    }

    fn views<'a>(&'a self, relations: &'a [Relation]) -> impl Iterator<Item = &'a Endpoint> {
        self.above
            .iter()
            .map(|&i| &relations[i].lower)
            .chain(self.below.iter().map(|&i| &relations[i].upper))
    }
}

impl Vertex {
    /// A respelling can witness an existential in the destination scope when
    /// every bound meets the same two views. Other incidences can impose
    /// constraints on the source scope through this existential.
    fn accepts_witness(&self, relations: &[Relation], into: &Subst, chosen: &Relation) -> bool {
        if into.respelling_target().is_some() {
            return self
                .incidences
                .below
                .iter()
                .chain(&self.incidences.above)
                .all(|&idx| {
                    let other = &relations[idx];
                    (chosen.lower.same_view(&other.lower) && chosen.upper.same_view(&other.upper))
                        || (chosen.lower.same_view(&other.upper)
                            && chosen.upper.same_view(&other.lower))
                });
        }
        let accepts = |own: &Endpoint, neighbor: &Endpoint| {
            own.ty != neighbor.ty && neighbor.subst.is_term_substitution()
        };
        self.incidences.below.iter().all(|&idx| {
            let rel = &relations[idx];
            accepts(&rel.upper, &rel.lower)
        }) && self.incidences.above.iter().all(|&idx| {
            let rel = &relations[idx];
            accepts(&rel.lower, &rel.upper)
        })
    }
}

impl Graph {
    fn of(solver: &Solver, cutoff: Level, definition: &Telescope, inventory: &Inventory) -> Self {
        let mut vertices = HashMap::new();
        let indices = inventory.index_uses(solver, cutoff, definition);
        for variable in &inventory.variables {
            let id = variable.uid;
            let result_source = inventory
                .result
                .and_then(|(result, input)| (result == id).then_some(input));
            let private = variable.level(solver) > cutoff
                && (result_source.is_some() || !inventory.observed.contains_key(&id))
                && !indices.seen.contains(&HeldKey::Infer(id))
                && inventory.has_only_subtype_bounds(solver, variable)
                && variable.suspensions(solver).iter().all(|(_, view)| {
                    let key = HeldKey::Infer(view.uid);
                    !inventory.seen.contains(&key) && !indices.seen.contains(&key)
                })
                && !variable.names_domain(solver);
            let kind = variable.fun_kind();
            let independent_kind = private
                && inventory.kind_uses.get(&kind.uid) == Some(&1)
                && !indices.seen.contains(&HeldKey::FunKind(kind.uid))
                && !kind.has_constraints(solver);
            vertices.insert(
                id,
                Vertex {
                    variable: Rc::clone(variable),
                    private,
                    result_source,
                    independent_kind,
                    incidences: Incidences::default(),
                },
            );
        }
        let mut graph = Self {
            vertices,
            structures: Vec::new(),
            relations: Vec::new(),
            pending: BTreeSet::new(),
        };
        graph.pending.extend(
            graph
                .vertices
                .iter()
                .filter_map(|(&id, v)| v.private.then_some(id)),
        );
        let mut ids: Vec<_> = graph.vertices.keys().copied().collect();
        ids.sort_unstable();
        #[expect(
            clippy::mutable_key_type,
            reason = "type identity does not read solver state"
        )]
        let mut structural_ids = HashMap::<&Type, usize>::new();
        for id in ids {
            let v = &graph.vertices[&id];
            if v.variable.level(solver) <= cutoff {
                continue;
            }
            let b = v.variable.bounds(solver);
            for (lower, bounds) in [(true, b.lower()), (false, b.upper())] {
                for bound in bounds.iter() {
                    let ty = match bound.variable() {
                        Some(var) => EndpointType::Variable(var.uid),
                        None => EndpointType::Structure(
                            *structural_ids.entry(&bound.ty).or_insert_with(|| {
                                let id = graph.structures.len();
                                graph.structures.push(bound.ty.clone());
                                id
                            }),
                        ),
                    };
                    let other = Endpoint {
                        ty,
                        subst: bound.ty_subst.clone(),
                    };
                    let owner = Endpoint {
                        ty: EndpointType::Variable(id),
                        subst: bound.self_subst.clone(),
                    };
                    let (lower, upper) = if lower {
                        (other, owner)
                    } else {
                        (owner, other)
                    };
                    graph.relations.push(Relation { lower, upper });
                }
            }
            graph
                .relations
                .extend(b.incoming_variables().iter().map(|other| Relation {
                    lower: Endpoint {
                        ty: EndpointType::Variable(other.uid),
                        subst: Subst::id(),
                    },
                    upper: Endpoint {
                        ty: EndpointType::Variable(id),
                        subst: Subst::id(),
                    },
                }));
        }
        for idx in 0..graph.relations.len() {
            graph.index(idx);
        }
        graph
    }

    /// Mutual subtyping over whole variable scopes identifies every member of a cycle.
    fn equality_components(
        &self,
        mut relates: impl FnMut(&Relation, &InferVar, &InferVar) -> bool,
    ) -> Vec<Vec<InferVarId>> {
        let mut ids: Vec<_> = self.vertices.keys().copied().collect();
        ids.sort_unstable();
        let index: HashMap<_, _> = ids.iter().enumerate().map(|(i, id)| (*id, i)).collect();
        let mut edges = vec![Vec::new(); ids.len()];
        for relation in &self.relations {
            let (EndpointType::Variable(a), EndpointType::Variable(b)) =
                (relation.lower.ty, relation.upper.ty)
            else {
                continue;
            };
            let (Some(a), Some(b)) = (self.vertices.get(&a), self.vertices.get(&b)) else {
                continue;
            };
            let (a, b) = (&a.variable, &b.variable);
            if a.uid != b.uid && relates(relation, a, b) {
                edges[index[&a.uid]].push(index[&b.uid]);
            }
        }
        crate::util::strongly_connected(&edges)
            .into_iter()
            .filter(|c| c.len() > 1)
            .map(|component| component.into_iter().map(|i| ids[i]).collect())
            .collect()
    }

    fn index(&mut self, idx: usize) {
        let rel = &self.relations[idx];
        if rel.lower == rel.upper {
            return;
        }
        let (lower, upper) = (rel.lower.ty, rel.upper.ty);
        if let Some(incidences) = self.incidences_mut(lower) {
            incidences.above.insert(idx);
        }
        if let Some(incidences) = self.incidences_mut(upper) {
            incidences.below.insert(idx);
        }
    }

    fn incidences(&self, ty: EndpointType) -> Option<&Incidences> {
        self.vertices.get(&ty.variable()?).map(|v| &v.incidences)
    }

    fn incidences_mut(&mut self, ty: EndpointType) -> Option<&mut Incidences> {
        self.vertices
            .get_mut(&ty.variable()?)
            .map(|v| &mut v.incidences)
    }

    fn witness(
        &self,
        solver: &mut Solver,
        cutoff: Level,
        vertex: &Vertex,
        side: &BTreeSet<usize>,
        below: bool,
    ) -> Option<Replacement> {
        side.iter().find_map(|&idx| {
            let relation = &self.relations[idx];
            let candidate = self.witness_for(solver, cutoff, vertex, relation, below)?;
            // Every other lower must already be below the witness (or above it for
            // an upper witness). A relation retained between their endpoints may
            // establish this without another solver query.
            side.iter()
                .all(|&other| {
                    if other == idx {
                        return true;
                    }
                    let mut projected = self.relations[other].clone();
                    projected.replace(solver, vertex.variable.uid, &candidate);
                    self.entails(solver, &projected)
                })
                .then_some(candidate)
        })
    }

    /// Compose stored bounds through equal typed views of their shared endpoint.
    /// A uniform bound can be used at a typed instance already in the graph.
    fn entails(&self, solver: &mut Solver, relation: &Relation) -> bool {
        // Start at the variable when the lower bound is structural. Its recorded
        // instance supplies the typed arguments for the bounds reached in reverse.
        let reverse = matches!(relation.lower.ty, EndpointType::Structure(_));
        let (start, goal) = relation.endpoints(reverse);
        let mut pending = vec![start];
        let mut visited = HashMap::<EndpointType, Vec<&Subst>>::new();
        while let Some(view) = pending.pop() {
            if view.same_view(goal) {
                return true;
            }
            let frames = visited.entry(view.ty).or_default();
            if frames
                .iter()
                .any(|frame| frame.cmp_for_scheme(&view.subst).is_eq())
            {
                continue;
            }
            frames.push(&view.subst);
            let Some(incidences) = self.incidences(view.ty) else {
                continue;
            };
            let mut typed_instance = None;
            for &idx in incidences.outgoing(reverse) {
                let (from, to) = self.relations[idx].endpoints(reverse);
                if from.same_view(view) {
                    pending.push(to);
                    continue;
                }
                let EndpointType::Variable(holder) = from.ty else {
                    continue;
                };
                if !from.subst.is_id()
                    || !to.subst.is_term_substitution()
                    || !*typed_instance.get_or_insert_with(|| {
                        view.subst.is_term_substitution()
                            && incidences
                                .views(&self.relations)
                                .any(|at| at.same_view(view))
                    })
                {
                    continue;
                }
                let scope = &self.vertices[&holder].variable.telescope;
                let Some(next) = self.instantiate_endpoint(solver, view, to, scope) else {
                    continue;
                };
                if next.same_view(goal) {
                    return true;
                }
                // Indexing the next step by a recorded view keeps the search finite
                // even where a relation maps one argument to a term in the next.
                let Some(other) = self.incidences(to.ty) else {
                    continue;
                };
                if let Some(next) = other.views(&self.relations).find(|at| at.same_view(&next)) {
                    pending.push(next);
                }
            }
        }
        false
    }

    fn instantiate_endpoint(
        &self,
        solver: &mut Solver,
        view: &Endpoint,
        to: &Endpoint,
        scope: &Telescope,
    ) -> Option<Endpoint> {
        let ty = match to.ty {
            EndpointType::Variable(id) => Type::Infer(Rc::clone(&self.vertices.get(&id)?.variable)),
            EndpointType::Structure(id) => self.structures[id].clone(),
        };
        let bound = Bound::edge(solver, Subst::id(), ty, to.subst.clone());
        if !bound
            .reachable_names(solver)
            .iter()
            .all(|name| scope.contains(name))
        {
            return None;
        }
        solver.read(|solver| {
            let frame = bound
                .instance_subst(solver, &view.subst)
                .expect("the premise's holder is in its own scope");
            let subst = match bound.variable() {
                Some(var) => frame.acting_on(solver, var).into_owned(),
                None => frame.acting_on_type(&bound.ty),
            };
            Some(Endpoint { ty: to.ty, subst })
        })
    }

    fn witness_for(
        &self,
        solver: &mut Solver,
        cutoff: Level,
        vertex: &Vertex,
        relation: &Relation,
        below: bool,
    ) -> Option<Replacement> {
        let (neighbor, own) = if below {
            (&relation.lower, &relation.upper)
        } else {
            (&relation.upper, &relation.lower)
        };
        let other = &self.vertices.get(&neighbor.ty.variable()?)?.variable;
        let original = &vertex.variable;
        if own.ty == neighbor.ty
            || original.level(solver) != other.level(solver)
            || original.level(solver) <= cutoff
            || other.is_barrier()
        {
            return None;
        }
        // The holder's frame must be invertible to witness the whole variable.
        // The witness may itself be a family's value at particular arguments.
        let inverse = own.subst.invert()?;
        let into = Subst::then_in(solver, &neighbor.subst, &inverse, &other.telescope);
        if let Some(source) = vertex.result_source
            && source != other.uid
        {
            return None;
        }
        let carries_kind = carries_kind(solver, other, original, &into);
        if (vertex.result_source.is_some()
            || original.stands_for(solver).is_some()
            || !original.suspensions(solver).is_empty()
            || !carries_kind)
            && (!below || !into.is_id())
        {
            return None;
        }
        if !moves_between_witness_scopes(solver, other, original, &into)
            || !vertex.accepts_witness(&self.relations, &into, relation)
            || !into
                .names_after(other.telescope.iter().cloned())
                .iter()
                .all(|name| original.telescope.contains(name))
            || !(vertex.independent_kind || carries_kind)
        {
            return None;
        }
        Some(Replacement {
            variable: Rc::clone(other),
            into,
        })
    }

    fn identify(&mut self, solver: &mut Solver, original: InferVarId, replacement: &Replacement) {
        let old = self.vertices.remove(&original).unwrap();
        let new = replacement.variable.uid;
        let new_vertex = self.vertices.get_mut(&new).expect("representative remains");
        new_vertex.private &= old.private;
        new_vertex.result_source = new_vertex.result_source.or(old.result_source);
        for idx in old.incidences.below.into_iter().chain(old.incidences.above) {
            let relation = &mut self.relations[idx];
            relation.replace(solver, original, replacement);
            self.pending.extend(
                [relation.lower.ty.variable(), relation.upper.ty.variable()]
                    .into_iter()
                    .flatten(),
            );
            if relation.lower == relation.upper {
                if let Some(v) = self.vertices.get_mut(&new) {
                    v.incidences.above.remove(&idx);
                    v.incidences.below.remove(&idx);
                }
            } else {
                self.index(idx);
            }
        }
    }
}

fn moves_between_witness_scopes(
    solver: &Solver,
    from: &InferVar,
    to: &InferVar,
    subst: &Subst,
) -> bool {
    use crate::ccl::infer_var::WitnessScope;

    let (source, target) = (from.witness_scopes(solver), to.witness_scopes(solver));
    let can_bind = |scope: &&WitnessScope| match scope {
        WitnessScope::Kind(kind) => {
            !matches!(kind.resolved_in(solver), KindPin::Plain | KindPin::Compute)
        }
        WitnessScope::Binders(binders) => !binders.is_empty(),
    };
    if subst.is_term_substitution() {
        return source == target
            || source
                .iter()
                .filter(can_bind)
                .eq(target.iter().filter(can_bind));
    }
    match (source, target) {
        ([WitnessScope::Kind(from)], [WitnessScope::Kind(to)]) => subst
            .respelling_target()
            .is_some_and(|target| target.uid == to.uid && from.same_component(solver, to)),
        _ => false,
    }
}

/// Check that the codomain is supplied by a single lower bound at each
/// forwarded result slot. Inside a type we need equality: for example, a lower
/// bound on a nominal's invariant argument does not determine that argument.
fn determined_result(
    solver: &mut Solver,
    cutoff: Level,
    definition: &Telescope,
    binder: &crate::ccl::FunBinder,
    ty: &Type,
) -> Option<Type> {
    let Type::Infer(root) = ty else {
        return None;
    };
    let mut pending = vec![(Rc::clone(root), false)];
    let mut seen = HashSet::new();
    while let Some((variable, exact)) = pending.pop() {
        if !seen.insert((variable.uid, exact)) {
            continue;
        }
        let bounds = variable.bounds(solver);
        let [lower] = bounds.lower().as_slice() else {
            return None;
        };
        if variable.level(solver) <= cutoff
            || !variable.has_only_subtype_bounds(solver, |_| true)
            || !variable.suspensions(solver).is_empty()
            || variable.names_domain(solver)
            || !bounds.incoming_variables().is_empty()
            || variable.fun_kind().has_constraints(solver)
            || !lower.self_subst.is_id()
            || !lower.ty_subst.is_term_substitution()
        {
            return None;
        }
        match bounds.upper().as_slice() {
            // A parameter instance can restrict binder use until its type is
            // known. Substitute it only when the bounds give an exact type.
            [] if !exact && variable.stands_for(solver).is_none() => {}
            [upper]
                if upper.self_subst.is_id()
                    && upper.ty_subst.cmp_for_scheme(&lower.ty_subst).is_eq()
                    && upper.ty == lower.ty => {}
            _ => return None,
        }
        let mut has_live_state = false;
        lower
            .ty_subst
            .walk_held_payloads(&mut visit_handles(1, |_| has_live_state = true));
        if has_live_state {
            return None;
        }
        if let Some(other) = lower.variable() {
            pending.push((Rc::clone(other), exact));
        } else {
            lower.ty.walk_held(&mut visit_handles(1, |held| match held {
                Held::Infer(v) => pending.push((v, true)),
                _ => has_live_state = true,
            }));
        }
        if has_live_state {
            return None;
        }
    }
    let result = super::super::solve::value_type(solver, ty)?;
    (!super::held::has_solver_handles(&result)
        && crate::ccl::ty::witness_references(&result).is_empty()
        && crate::ccl::subst::type_free_vars(&result)
            .iter()
            .all(|name| definition.contains(name) || binder.binds(name)))
    .then_some(result)
}

/// Form the type and its premises from the checked graph. The reduction and the
/// inventory exist only during generalization, not in the resulting type.
pub(super) fn generalize(
    solver: &mut Solver,
    cutoff: Level,
    definition: &Telescope,
    mut poly: PolyType,
) -> PolyType {
    poly.expand_subtype_kind_bounds();
    let inventory = Inventory::for_scheme(solver, cutoff, definition, &poly);
    let before = solver.capability_revision();
    for c in &inventory.capability_variables {
        if c.level(solver) > cutoff {
            c.constrain_definite_raises(solver);
        }
    }
    let reduced_result = if let Type::Fun {
        binder, codomain, ..
    } = &mut poly.body
        && let Some(result) = determined_result(solver, cutoff, definition, binder, codomain)
    {
        **codomain = result;
        true
    } else {
        false
    };
    let inventory = if reduced_result || before != solver.capability_revision() {
        Inventory::for_scheme(solver, cutoff, definition, &poly)
    } else {
        inventory
    }
    .project_indices(solver, cutoff, definition, &poly);
    let reduction = Reduction::from_inventory(solver, cutoff, definition, &inventory);
    let mut captured_kind_binders = HashMap::new();
    let captured_kinds = inventory.kinds.iter().chain(
        inventory
            .variables
            .iter()
            .filter(|v| v.level(solver) <= cutoff)
            .flat_map(|v| v.witness_scopes(solver))
            .filter_map(|scope| match scope {
                crate::ccl::infer_var::WitnessScope::Kind(kind) => Some(kind),
                crate::ccl::infer_var::WitnessScope::Binders(_) => None,
            }),
    );
    for kind in captured_kinds {
        if !kind.is_quantified()
            && kind.level(solver) <= cutoff
            && let Some(owner) = kind.binders_of()
            && owner.binders_owner().level(solver) > cutoff
        {
            let anchor = captured_kind_binders
                .entry(owner.binders_owner().uid)
                .or_insert_with(|| Rc::clone(kind));
            if (kind.level(solver), kind.uid) < (anchor.level(solver), anchor.uid) {
                *anchor = Rc::clone(kind);
            }
        }
    }
    let mut local_names = HashSet::new();
    for v in &inventory.variables {
        if v.level(solver) > cutoff {
            local_names.extend(
                v.telescope
                    .iter()
                    .filter(|n| !definition.contains(n))
                    .cloned(),
            );
        }
    }
    for k in &inventory.kinds {
        if k.level(solver) > cutoff {
            local_names.extend(
                k.telescope
                    .iter()
                    .filter(|n| !definition.contains(n))
                    .cloned(),
            );
        }
    }
    for c in &inventory.capability_variables {
        if c.level(solver) > cutoff {
            local_names.extend(
                c.telescope
                    .iter()
                    .filter(|n| !definition.contains(n))
                    .cloned(),
            );
        }
    }
    // Each call proof in the type refers to its actual premise, never to the
    // definition's watch list or narrowed candidate rows.
    let mut obligations: Vec<_> = inventory
        .obligations
        .iter()
        .filter_map(|o| o.relation().map(|r| (o.uid, r)))
        .collect();
    obligations.sort_by_key(|(id, _)| *id);
    let proof_indices = obligations
        .iter()
        .enumerate()
        .map(|(i, (id, _))| (*id, i + poly.requires.len()))
        .collect();
    let mut project = Project {
        solver,
        cutoff,
        definition,
        omitted_indices: &inventory.omitted_indices,
        reduction: &reduction,
        local_names,
        parameters: Vec::new(),
        values: HashMap::new(),
        placing: HashSet::new(),
        proof_indices,
        kind_formals: HashMap::new(),
        captured_kind_binders,
        capability_formals: HashMap::new(),
        ordering_formals: HashMap::new(),
        capability_scheme: CapabilityScheme::default(),
        function_kinds: FunctionKindScheme::default(),
        result_barriers: Vec::new(),
        memo: Default::default(),
        names: HeldNames::default(),
    };
    poly.rewrite_held(&mut project);
    let mut variables = inventory.variables;
    variables.sort_by_key(|v| v.uid);
    for v in variables {
        if v.level(project.solver) <= cutoff || reduction.contains(&v) {
            continue;
        }
        let bounds = reduction
            .bounds(&v)
            .unwrap_or_else(|| v.bounds(project.solver))
            .clone();
        let owner = Type::Infer(Rc::clone(&v));
        // The graph carries the edges once in each incident variable; both
        // directions and delegated incoming adjacency state the same relation.
        for bound in subtype_bounds(project.solver, bounds.lower()) {
            poly.subtypes.extend(
                project
                    .subtype(
                        (&bound.ty, &bound.ty_subst),
                        (&owner, &bound.self_subst),
                        None,
                    )
                    .map(|premise| premise.at((bound.origin, None))),
            );
        }
        for bound in subtype_bounds(project.solver, bounds.upper()) {
            poly.subtypes.extend(
                project
                    .subtype(
                        (&owner, &bound.self_subst),
                        (&bound.ty, &bound.ty_subst),
                        None,
                    )
                    .map(|premise| premise.at((None, bound.origin))),
            );
        }
        for below in bounds.incoming_variables() {
            let lower = project.ty(&Type::Infer(Rc::clone(below)));
            let upper = project.ty(&owner);
            poly.subtypes.extend(project.relation(lower, upper));
        }
        for guarded in &bounds.guarded_upper {
            let bound = &guarded.bound;
            poly.subtypes.extend(
                project
                    .subtype(
                        (&owner, &bound.self_subst),
                        (&bound.ty, &bound.ty_subst),
                        Some(&guarded.guard),
                    )
                    .map(|premise| premise.at((None, bound.origin))),
            );
        }
        for kind in &bounds.type_kinds {
            let ty = project.ty(&owner);
            let kind = kind.map_children(|child| project.ty(child));
            let binders = project.scope(std::iter::once(&ty).chain(kind.children()));
            poly.memberships
                .push(crate::ccl::ty::MembershipRequirement { ty, kind, binders });
        }
    }
    let mut kinds = inventory.kinds;
    let mut range_free_kinds = HashSet::new();
    let mut kind_binders = BTreeSet::new();
    #[expect(
        clippy::mutable_key_type,
        reason = "premise identity does not read solver state"
    )]
    let mut seen_kind_bounds = HashSet::new();
    kinds.sort_by_key(|k| k.uid);
    for k in kinds {
        if k.level(project.solver) <= cutoff {
            continue;
        }
        let owner = project.kind(&k);
        let carries_ranges = carries_witness_ranges(project.solver, &k);
        if !carries_ranges {
            range_free_kinds.insert(owner.uid);
        }
        let edges: Vec<_> = kind_bounds(project.solver, &k, carries_ranges).collect();
        for (lower, mut other, mut frame) in edges {
            kind_binders.extend(kind_frame_names(&k, &other, &frame));
            other.rewrite_held(&mut project);
            frame.rewrite_held_payloads(&mut project);
            let bound = FunctionKindBound {
                owner: Rc::clone(&owner),
                other,
                lower,
                frame,
                reciprocal_at: None,
            };
            if seen_kind_bounds.insert(bound.clone()) {
                project.function_kinds.bounds.push(bound);
            }
        }
    }
    let mut capabilities = inventory.capability_variables;
    let mut capability_premises = inventory.capability_premises;
    capabilities.sort_by_key(|c| c.uid);
    #[expect(
        clippy::mutable_key_type,
        reason = "premise identity does not read solver state"
    )]
    let mut seen_capability_premises = HashSet::new();
    for c in capabilities {
        if c.level(project.solver) <= cutoff {
            continue;
        }
        project.capability(&c);
        for mut premise in capability_premises
            .remove(&c.uid)
            .expect("the scheme inventory recorded this variable's premises")
        {
            premise.rewrite_held(&mut project);
            if seen_capability_premises.insert(premise.clone()) {
                project.capability_scheme.premises.push(premise);
            }
        }
        for (obligation, assoc) in c.trait_effects(project.solver) {
            let premise = *project
                .proof_indices
                .get(&obligation.uid)
                .expect("an associated effect names a generalized trait judgment");
            let owner = project.capability(&c);
            let premise = CapabilityPremise::TraitEffect {
                owner,
                premise,
                assoc,
            };
            if seen_capability_premises.insert(premise.clone()) {
                project.capability_scheme.premises.push(premise);
            }
        }
    }
    let mut orderings = inventory.orderings;
    orderings.sort_by_key(|r| r.ordering().expect("ordering").id);
    for r in orderings {
        let formal = project
            .ordering(&r)
            .expect("an original ordering becomes a declaration");
        project.capability_scheme.orderings.push(formal);
    }
    for (_, requirement) in obligations {
        let mut r = requirement;
        r.rewrite_held(&mut project);
        let mut names: BTreeSet<_> = r
            .args
            .iter()
            .chain(r.assoc.iter().map(|(_, t)| t))
            .flat_map(|ty| project.names.in_type(ty, EVERY_READ))
            .collect();
        if let Some(output) = &r.output_refinement {
            for term in &output.operands {
                names.extend(project.names.read(term, EVERY_READ).iter().cloned());
            }
        }
        r.binders.extend(project.scope_names(names));
        poly.requires.push(Rc::new(r));
    }
    let existing: HashSet<_> = poly
        .function_kinds
        .term_binders
        .iter()
        .map(|(name, _)| name)
        .collect();
    kind_binders.retain(|name| !existing.contains(name));
    poly.function_kinds
        .term_binders
        .extend(project.scope_names(kind_binders));
    let generated = project.parameters.iter().map(|p| p.param.id).collect();
    poly.result_barriers.append(&mut project.result_barriers);
    poly.params.append(&mut project.parameters);
    poly.function_kinds.expand_reciprocal_bounds();
    poly.function_kinds
        .parameters
        .append(&mut project.function_kinds.parameters);
    poly.function_kinds
        .bindings
        .append(&mut project.function_kinds.bindings);
    poly.function_kinds
        .bounds
        .append(&mut project.function_kinds.bounds);
    poly.capability_scheme
        .parameters
        .append(&mut project.capability_scheme.parameters);
    poly.capability_scheme
        .premises
        .append(&mut project.capability_scheme.premises);
    poly.capability_scheme
        .orderings
        .append(&mut project.capability_scheme.orderings);
    minimize_requirements(&mut poly);
    let mut subtype_graph = SubtypeGraph::new(&poly.subtypes);
    let defined = minimize_kind_relations(
        &mut poly,
        definition,
        &range_free_kinds,
        &generated,
        &mut subtype_graph,
    );
    poly.subtypes = subtype_graph.basis();
    if substitute_family_definitions(project.solver, &mut poly) {
        poly.subtypes = SubtypeGraph::new(&poly.subtypes).basis();
        minimize_requirements(&mut poly);
    }
    retain_used_definitions(&mut poly, &defined);
    project_result_bound(project.solver, definition, &generated, &mut poly);
    project_unscoped_body_bounds(project.solver, definition, &generated, &mut poly);
    project_body_kind_bounds(project.solver, definition, &mut poly);
    project_lexical_family_equalities(project.solver, &generated, &mut poly);
    clauses::generalize(project.solver, definition, &mut poly);
    minimize_capability_relations(&mut poly);
    retain_used_barrier_binders(&mut poly);
    poly.compact_kind_bounds();
    struct Audit<'s> {
        solver: &'s Solver,
        cutoff: Level,
        declared: HashSet<HeldKey>,
        scopes: Vec<(*const PolyType, HashSet<HeldKey>)>,
        terms: HashSet<(*const HeldTerm, Vec<*const PolyType>)>,
    }
    impl HeldVisitor for Audit<'_> {
        fn held(&mut self, held: Held) {
            let valid = if held.is_quantified() {
                let key = held.key();
                self.declared.contains(&key) || self.scopes.iter().any(|(_, s)| s.contains(&key))
            } else {
                held.level(self.solver)
                    .is_some_and(|level| level <= self.cutoff)
            };
            assert!(
                valid,
                "a polymorphic type must express local {:?} as a parameter or premise",
                held.key()
            );
        }
        fn type_node(&mut self, ty: &Type) {
            if let Type::Poly(p) = ty {
                self.scopes.push((Rc::as_ptr(p), p.declared_handles()));
            }
        }
        fn leave_type(&mut self, ty: &Type) {
            if matches!(ty, Type::Poly(_)) {
                self.scopes.pop();
            }
        }
        fn enter_term(&mut self, term: &Rc<HeldTerm>) -> bool {
            // The same term can be reached under different declarations.
            let scopes = self.scopes.iter().map(|(poly, _)| *poly).collect();
            self.terms.insert((Rc::as_ptr(term), scopes))
        }
    }
    let mut audit = Audit {
        solver: project.solver,
        cutoff,
        declared: poly.declared_handles(),
        scopes: Vec::new(),
        terms: HashSet::new(),
    };
    poly.walk_held(&mut audit);
    poly
}

#[derive(Default)]
struct BodyProjectionReads {
    types: HashMap<TypeParamId, usize>,
    kinds: HashMap<FunKindVarId, usize>,
    terms: HashSet<*const HeldTerm>,
}

impl BodyProjectionReads {
    /// The parameter occurs once in the body or result chain and once in its bound.
    /// The bound supplies its kind, so the original binding to that kind can go too.
    fn can_replace(&self, binding: &TypeParameterBinding, bound: &Type) -> bool {
        let kind = &binding.kind;
        if self.types.get(&binding.parameter) != Some(&2)
            || self.kinds.get(&kind.uid) != Some(&2)
            || !binding.witness_scopes.is_empty()
            || !kind.is_quantified()
            || kind.has_quantified_names()
            || kind.binders_of().is_some()
        {
            return false;
        }
        let pin = kind.quantified_pin();
        if pin == KindPin::Unpinned {
            return true;
        }
        let replacement = match bound.fun_kind_of() {
            Some(crate::ccl::FunKind::Compute) => KindPin::Compute,
            Some(crate::ccl::FunKind::Data(None)) => KindPin::Plain,
            _ => return false,
        };
        pin.join(replacement.clone()) == replacement
    }
}

impl HeldVisitor for BodyProjectionReads {
    fn held(&mut self, held: Held) {
        if let Held::FunKind(kind) = held {
            *self.kinds.entry(kind.binders_owner().uid).or_default() += 1;
        }
    }
    fn type_node(&mut self, ty: &Type) {
        if let Some((parameter, _)) = ty.applied_parameter() {
            *self.types.entry(parameter.id).or_default() += 1;
        }
    }
    fn enter_term(&mut self, term: &Rc<HeldTerm>) -> bool {
        self.terms.insert(Rc::as_ptr(term))
    }
}

/// A compute result can take its sole lower type through each unobserved parameter.
fn project_result_bound(
    solver: &mut Solver,
    definition: &Telescope,
    generated: &HashSet<TypeParamId>,
    poly: &mut PolyType,
) {
    use crate::ccl::subst::{binder_arguments, close_at_binder, named_binder, open_at_binder_in};
    use crate::ccl::ty::{FunKind, TypeLet, cmp_type_for_term};
    use crate::ccl::{Ids, TypedExprNode};

    let Type::Fun {
        fun_kind: FunKind::Compute,
        binder,
        domain,
        codomain,
        ..
    } = &poly.body
    else {
        return;
    };
    if !TypeLet::peel(codomain)
        .1
        .applied_parameter()
        .is_some_and(|(p, _)| generated.contains(&p.id))
    {
        return;
    }

    let mut reads = BodyProjectionReads::default();
    poly.walk_held(&mut reads);
    let mut bounds: HashMap<_, _> = poly
        .subtypes
        .iter()
        .enumerate()
        .filter(|(_, premise)| !premise.defines_family)
        .filter_map(|(index, premise)| {
            let (parameter, indices) = premise.upper.applied_parameter()?;
            Some((parameter.id, (index, premise, indices)))
        })
        .collect();
    let bindings: HashMap<_, _> = poly
        .function_kinds
        .bindings
        .iter()
        .map(|binding| (binding.parameter, binding))
        .collect();
    let barriers: HashSet<_> = poly.result_barriers.iter().map(|b| b.parameter).collect();
    let mut removed_bounds = HashSet::new();
    let mut removed_parameters = HashSet::new();
    let mut removed_kinds = HashSet::new();
    let mut result = open_at_binder_in(solver, &named_binder(binder), domain, codomain, Ids::Fresh);

    loop {
        let (lets, result_body) = TypeLet::peel(&result);
        let Some((parameter, args)) = result_body.applied_parameter() else {
            break;
        };
        let id = parameter.id;
        let Some(binding) = bindings.get(&id) else {
            break;
        };
        if !generated.contains(&id) || barriers.contains(&id) {
            break;
        }
        let Some((position, premise, indices)) = bounds.remove(&id) else {
            break;
        };
        if !reads.can_replace(binding, &premise.lower) {
            break;
        }
        let scope = premise
            .context
            .as_deref()
            .map_or(&[][..], |scope| scope.binders.as_slice());
        if premise.context.as_ref().is_some_and(|scope| {
            scope.guard.is_some() || !scope.upper.is_id() || !scope.lower.is_term_substitution()
        }) || indices.len() != scope.len()
            || !scope.iter().map(|(name, _)| name).eq(&binding.indices)
            || !indices
                .iter()
                .zip(scope)
                .zip(parameter.index_domains())
                .all(|((arg, (name, domain)), declared)| {
                    matches!(&arg.term.node, TypedExprNode::Var(n) if n == name)
                        && cmp_type_for_term(&arg.term.ty, domain).is_eq()
                        && cmp_type_for_term(domain, declared).is_eq()
                })
        {
            break;
        }
        let producer = premise.context.as_ref().map_or_else(
            || premise.lower.clone(),
            |scope| {
                scope
                    .lower
                    .acting_on_type(&premise.lower)
                    .copying(Ids::Fresh)
                    .apply_type_in(solver, &premise.lower)
            },
        );
        let next = binder_arguments(
            scope
                .iter()
                .zip(args)
                .map(|((name, _), arg)| (name, &arg.term)),
        )
        .copying(Ids::Fresh)
        .apply_type_in(solver, &producer);
        let next = TypeLet::rewrap(&lets, next);
        if crate::ccl::ty::has_free_witness_ref(&next, &[])
            || !crate::ccl::subst::type_free_vars(&next)
                .iter()
                .all(|name| definition.contains(name) || binder.binds(name))
        {
            break;
        }
        result = next;
        removed_bounds.insert(position);
        removed_parameters.insert(id);
        removed_kinds.insert(binding.kind.uid);
    }
    if removed_parameters.is_empty() {
        return;
    }
    let result = close_at_binder(solver, binder, &result, Ids::Fresh);
    let Type::Fun { codomain, .. } = &mut poly.body else {
        unreachable!()
    };
    **codomain = result;
    let mut position = 0;
    poly.subtypes.retain(|_| {
        let remove = removed_bounds.contains(&position);
        position += 1;
        !remove
    });
    poly.params
        .retain(|declaration| !removed_parameters.contains(&declaration.param.id));
    poly.function_kinds
        .bindings
        .retain(|binding| !removed_parameters.contains(&binding.parameter));
    poly.function_kinds
        .parameters
        .retain(|parameter| !removed_kinds.contains(&parameter.uid));
}

/// Use a pointwise family equality where the actual arguments satisfy its let definitions.
fn project_lexical_family_equalities(
    solver: &mut Solver,
    generated: &HashSet<TypeParamId>,
    poly: &mut PolyType,
) {
    use super::held::HeldTypeScope;
    use crate::ccl::subst::binder_arguments;
    use crate::ccl::ty::{cmp_type_for_term, eq_term_reading};
    use crate::ccl::{Ids, TypedExprNode};

    struct Equality<'a> {
        premises: [usize; 2],
        kind: FunKindVarId,
        scope: &'a SubtypeContext,
        value: &'a Type,
    }

    struct ProjectEqualFamilies<'a, 's> {
        solver: &'s mut Solver,
        equalities: HashMap<TypeParamId, Equality<'a>>,
        scope: HeldTypeScope,
        memo: crate::ccl::ccl_utils::PredMemo<Vec<(Name, *const HeldTerm, u32)>>,
    }

    impl HeldRewriter for ProjectEqualFamilies<'_, '_> {
        fn type_scope(&mut self) -> Option<&mut HeldTypeScope> {
            Some(&mut self.scope)
        }

        fn finish_type(&mut self, ty: &mut Type) -> bool {
            let Some((parameter, args)) = ty.applied_parameter() else {
                return false;
            };
            let Some(equality) = self.equalities.get(&parameter.id) else {
                return false;
            };
            let arguments = binder_arguments(
                equality
                    .scope
                    .binders
                    .iter()
                    .zip(args)
                    .map(|((name, _), arg)| (name, &arg.term)),
            )
            .copying(Ids::Fresh);
            for (name, definition) in &equality.scope.lexical {
                let Some((_, arg)) = equality
                    .scope
                    .binders
                    .iter()
                    .zip(args)
                    .find(|((n, _), _)| n == name)
                else {
                    return false;
                };
                let expected = arguments.apply_expr_in(self.solver, definition);
                if !eq_term_reading(&arg.term, &expected, self.scope.reads()) {
                    return false;
                }
            }
            let value = equality
                .scope
                .lower
                .acting_on_type(equality.value)
                .copying(Ids::Fresh)
                .apply_type_in(self.solver, equality.value);
            let answer = arguments.apply_type_in(self.solver, &value);
            if crate::ccl::ty::has_free_witness_ref(&answer, &[]) {
                return false;
            }
            *ty = answer;
            true
        }

        fn held_term(&mut self, held: &mut dyn crate::ccl::ty::TermHolder) -> bool {
            let scope = self
                .scope
                .reads()
                .map(|(name, term, by)| (name.clone(), Rc::as_ptr(term), by))
                .collect();
            let memo = self.memo.clone();
            super::held::rewrite_held_term_in(&memo, &scope, held, |term| term.rewrite_held(self))
        }
    }

    if !poly.subtypes.iter().any(|premise| {
        premise
            .context
            .as_ref()
            .is_some_and(|scope| !scope.lexical.is_empty())
    }) {
        return;
    }
    #[expect(
        clippy::mutable_key_type,
        reason = "premise equality does not read solver state"
    )]
    let premises: HashMap<_, _> = poly.subtypes.iter().zip(0..).collect();
    let bindings: HashMap<_, _> = poly
        .function_kinds
        .bindings
        .iter()
        .map(|binding| (binding.parameter, binding))
        .collect();
    let barriers: HashSet<_> = poly.result_barriers.iter().map(|b| b.parameter).collect();
    let mut families = HashMap::new();
    for (position, premise) in poly.subtypes.iter().enumerate() {
        let Some((parameter, indices)) = premise.upper.applied_parameter() else {
            continue;
        };
        let id = parameter.id;
        let Some(scope) = &premise.context else {
            continue;
        };
        let Some(binding) = bindings.get(&id) else {
            continue;
        };
        if !generated.contains(&id)
            || barriers.contains(&id)
            || premise.defines_family
            || !premise.lower.has_no_fun_kind()
            || scope.lexical.is_empty()
            || scope.guard.is_some()
            || !scope.upper.is_id()
            || !scope.lower.is_term_substitution()
            || !binding.witness_scopes.is_empty()
            || !binding.kind.is_quantified()
            || binding.kind.quantified_pin() != KindPin::Unpinned
            || binding.kind.has_quantified_names()
            || binding.kind.binders_of().is_some()
            || indices.len() != scope.binders.len()
            || !scope.binders.iter().map(|(n, _)| n).eq(&binding.indices)
            || !indices
                .iter()
                .zip(&scope.binders)
                .zip(parameter.index_domains())
                .all(|((arg, (name, domain)), declared)| {
                    matches!(&arg.term.node, TypedExprNode::Var(n) if n == name)
                        && cmp_type_for_term(&arg.term.ty, domain).is_eq()
                        && cmp_type_for_term(domain, declared).is_eq()
                })
        {
            continue;
        }
        let mut reverse = premise.clone();
        std::mem::swap(&mut reverse.lower, &mut reverse.upper);
        let scope_reverse = reverse
            .context
            .as_mut()
            .expect("reversing a scoped premise");
        std::mem::swap(&mut scope_reverse.lower, &mut scope_reverse.upper);
        let Some(&other) = premises.get(&reverse) else {
            continue;
        };
        // An equality cannot define a type in terms of itself.
        let mut reads = ParameterReads::default();
        premise.lower.walk_held(&mut reads);
        scope.lower.walk_held_payloads(&mut reads);
        if reads.seen.contains(&id) {
            continue;
        }
        families.entry(id).or_insert(Equality {
            premises: [position, other],
            kind: binding.kind.uid,
            scope,
            value: &premise.lower,
        });
    }
    if families.is_empty() {
        return;
    }
    let _frame = crate::ccl::provenance::copy_frame("infer.project_lexical_family_equalities");
    let mut rewrite = ProjectEqualFamilies {
        solver,
        equalities: families,
        scope: HeldTypeScope::default(),
        memo: Default::default(),
    };
    if !poly.body.rewrite_held(&mut rewrite) {
        return;
    }
    // Both premises are still present. Drop them only where the reduced scheme
    // has no occurrence of the parameter beyond their two endpoints and no
    // occurrence of its kind beyond its declaration and binding.
    let mut reads = BodyProjectionReads::default();
    poly.walk_held(&mut reads);
    let mut removed_positions = HashSet::new();
    let mut removed_params = HashSet::new();
    let mut removed_kinds = HashSet::new();
    for (id, equality) in rewrite.equalities {
        if reads.types.get(&id) == Some(&2) && reads.kinds.get(&equality.kind) == Some(&2) {
            removed_positions.extend(equality.premises);
            removed_params.insert(id);
            removed_kinds.insert(equality.kind);
        }
    }
    let mut position = 0;
    poly.subtypes.retain(|_| {
        let keep = !removed_positions.contains(&position);
        position += 1;
        keep
    });
    poly.params
        .retain(|p| !removed_params.contains(&p.param.id));
    poly.function_kinds
        .bindings
        .retain(|b| !removed_params.contains(&b.parameter));
    poly.function_kinds
        .parameters
        .retain(|k| !removed_kinds.contains(&k.uid));
}

/// A body parameter used on one side can take its sole bound on that side.
fn project_unscoped_body_bounds(
    solver: &Solver,
    definition: &Telescope,
    generated: &HashSet<TypeParamId>,
    poly: &mut PolyType,
) {
    use super::transport::Side;

    if poly.subtypes.is_empty() {
        return;
    }
    let mut positions = HashMap::new();
    Side::Pos.walk_scheme_positions(solver, &poly.body, &mut |ty, side| {
        if let Type::Param(p) = ty {
            positions.insert(p.id, side);
        }
    });
    let is_candidate =
        |p: &TypeParam, side| generated.contains(&p.id) && positions.get(&p.id) == Some(&side);
    let offered: Vec<_> = poly
        .subtypes
        .iter()
        .enumerate()
        .filter_map(|(i, relation)| {
            if relation.context.is_some() || relation.defines_family {
                return None;
            }
            match (&relation.lower, &relation.upper) {
                (Type::Param(p), upper) if is_candidate(p, Side::Neg) => Some((i, p.id, upper)),
                (lower, Type::Param(p)) if is_candidate(p, Side::Pos) => Some((i, p.id, lower)),
                _ => None,
            }
        })
        .collect();
    if offered.is_empty() {
        return;
    }
    let mut reads = BodyProjectionReads::default();
    poly.walk_held(&mut reads);
    let bindings: HashMap<_, _> = poly
        .function_kinds
        .bindings
        .iter()
        .map(|b| (b.parameter, b))
        .collect();
    let declarations: HashMap<_, _> = poly.params.iter().map(|p| (p.param.id, p)).collect();
    let barriers: HashSet<_> = poly.result_barriers.iter().map(|b| b.parameter).collect();
    let mut projected = HashMap::new();
    let mut kind_ids = HashSet::new();
    let mut premises = HashSet::new();
    for (index, id, bound) in offered {
        let Some(binding) = bindings.get(&id) else {
            continue;
        };
        let declaration = declarations[&id];
        if barriers.contains(&id)
            || !reads.can_replace(binding, bound)
            || !matches!(declaration.kind, crate::ccl::ty::TypeKind::Type)
            || !declaration.lower.is_empty()
            || !declaration.upper.is_empty()
            || !binding.indices.is_empty()
            || crate::ccl::ty::has_free_witness_ref(bound, &[])
            || !crate::ccl::subst::type_free_vars(bound)
                .iter()
                .all(|name| definition.contains(name))
        {
            continue;
        }
        projected.insert(id, bound.clone());
        kind_ids.insert(binding.kind.uid);
        premises.insert(index);
    }
    if projected.is_empty() {
        return;
    }
    fn replace(ty: &mut Type, projected: &HashMap<TypeParamId, Type>) {
        if let Type::Param(p) = ty
            && let Some(value) = projected.get(&p.id)
        {
            *ty = value.clone();
        } else if !matches!(ty, Type::Poly(_)) {
            ty.walk_children_mut(|child| replace(child, projected));
        }
    }
    replace(&mut poly.body, &projected);
    let mut i = 0;
    poly.subtypes.retain(|_| {
        let retained = !premises.contains(&i);
        i += 1;
        retained
    });
    poly.params.retain(|p| !projected.contains_key(&p.param.id));
    poly.function_kinds
        .bindings
        .retain(|b| !projected.contains_key(&b.parameter));
    poly.function_kinds
        .parameters
        .retain(|k| !kind_ids.contains(&k.uid));
}

/// A covariant collection of an otherwise unused kind can use its sole lower range.
fn project_body_kind_bounds(solver: &mut Solver, definition: &Telescope, poly: &mut PolyType) {
    use super::transport::Side;
    use crate::ccl::free_names::names_in_type_with_capabilities;
    use crate::ccl::ty::FunKind;

    if poly.function_kinds.bounds.is_empty() {
        return;
    }
    let mut positive = HashSet::new();
    Side::Pos.walk_scheme_positions(solver, &poly.body, &mut |ty, side| {
        if side == Side::Pos
            && let Type::Fun {
                fun_kind: FunKind::Var(kind),
                ..
            } = ty
        {
            positive.insert(kind.uid);
        }
    });
    if positive.is_empty() {
        return;
    }

    let mut reads = BodyProjectionReads::default();
    poly.walk_held(&mut reads);
    let mut projected = HashMap::new();
    for bound in &poly.function_kinds.bounds {
        let kind = &bound.owner;
        let FunKind::Data(Some(range)) = &bound.other else {
            continue;
        };
        let names = kind.declared_binder_ids();
        // The declaration, this bound and the body are the kind's only occurrences.
        if !positive.contains(&kind.uid)
            || !kind.is_quantified()
            || kind.binders_of().is_some()
            || names.len() != range.len()
            || reads.kinds.get(&kind.uid) != Some(&3)
            || !bound.lower
            || !bound.frame.is_id()
            || !matches!(kind.quantified_pin(), KindPin::Data | KindPin::Sum(_))
        {
            continue;
        }
        let mut rename = Subst::id();
        for (witness, name) in range.iter().zip(names) {
            rename.insert_witness_rename(witness.id(), name);
        }
        let range = range
            .iter()
            .zip(names)
            .map(|(witness, name)| {
                witness
                    .map_types(|ty| rename.apply_witnesses(solver, ty))
                    .renamed(*name)
            })
            .collect();
        projected.insert(kind.uid, FunKind::Data(Some(Rc::new(range))));
    }
    if projected.is_empty() {
        return;
    }

    fn replace(ty: &mut Type, projected: &HashMap<FunKindVarId, FunKind>) {
        if let Type::Fun { fun_kind, .. } = ty
            && let FunKind::Var(kind) = fun_kind
            && let Some(replacement) = projected.get(&kind.uid)
        {
            *fun_kind = replacement.clone();
        }
        if !matches!(ty, Type::Poly(_)) {
            ty.walk_children_mut(|child| replace(child, projected));
        }
    }
    let mut body = poly.body.clone();
    replace(&mut body, &projected);
    // A range may carry term bindings or refer to an enclosing witness. The
    // direct result must bind those reads or retain their original scope.
    let names = names_in_type_with_capabilities(&poly.body);
    let witnesses = crate::ccl::ty::free_witness_refs(&poly.body, &[]);
    if names_in_type_with_capabilities(&body)
        .iter()
        .any(|name| !definition.contains(name) && !names.contains(name))
        || crate::ccl::ty::free_witness_refs(&body, &[])
            .iter()
            .any(|witness| !witnesses.contains(witness))
    {
        return;
    }
    poly.body = body;
    poly.function_kinds
        .parameters
        .retain(|kind| !projected.contains_key(&kind.uid));
    poly.function_kinds
        .bounds
        .retain(|bound| !projected.contains_key(&bound.owner.uid));
}

fn retain_used_barrier_binders(poly: &mut PolyType) {
    use crate::ccl::Name;
    let candidates: BTreeSet<_> = poly
        .result_barriers
        .iter()
        .flat_map(|r| r.private.iter().cloned())
        .collect();
    if candidates.is_empty() {
        return;
    }
    struct Reads<'a> {
        candidates: &'a BTreeSet<Name>,
        found: BTreeSet<Name>,
        terms: HashSet<*const HeldTerm>,
    }
    impl Reads<'_> {
        fn names<'a>(&mut self, names: impl IntoIterator<Item = &'a Name>) {
            self.found.extend(
                names
                    .into_iter()
                    .filter(|n| self.candidates.contains(*n))
                    .cloned(),
            );
        }

        fn premise_names(&mut self, poly: &PolyType) {
            for r in &poly.requires {
                self.trait_requirement(r);
            }
            for binding in &poly.function_kinds.bindings {
                self.names(&binding.indices);
            }
        }
    }
    impl HeldVisitor for Reads<'_> {
        fn type_node(&mut self, ty: &Type) {
            if let Type::Poly(poly) = ty {
                self.premise_names(poly);
            }
        }
        fn held(&mut self, held: Held) {
            // A captured handle can receive further bounds in its existing scope.
            match held {
                Held::Infer(v) => self.names(v.telescope.iter()),
                Held::FunKind(v) => self.names(v.telescope.iter()),
                Held::Capability(v) => self.names(v.telescope.iter()),
                _ => {}
            }
        }
        fn effect(&mut self, effect: &crate::ccl::capabilities::Effect) {
            self.names(effect.variable());
        }
        fn trait_requirement(&mut self, requirement: &TraitRequirement) {
            self.names(&requirement.terms);
        }
        fn substitution(&mut self, frame: &Subst) {
            frame.visit_mentioned_names(|name| self.names([&name]));
        }
        fn enter_term(&mut self, term: &Rc<HeldTerm>) -> bool {
            if !self.terms.insert(Rc::as_ptr(term)) {
                return false;
            }
            let found = crate::ccl::free_names::among(
                self.candidates
                    .iter()
                    .filter(|name| !self.found.contains(*name)),
                term,
                EVERY_READ,
            );
            self.found.extend(found);
            true
        }
    }
    let mut reads = Reads {
        candidates: &candidates,
        found: BTreeSet::new(),
        terms: HashSet::new(),
    };
    poly.walk_held(&mut reads);
    reads.premise_names(poly);
    for barrier in &mut poly.result_barriers {
        if barrier
            .private
            .iter()
            .any(|name| !reads.found.contains(name))
        {
            barrier.private = barrier
                .private
                .iter()
                .filter(|name| reads.found.contains(*name))
                .cloned()
                .collect();
        }
    }
}

#[derive(Default)]
struct ParameterReads {
    seen: HashSet<TypeParamId>,
    pending: Vec<TypeParamId>,
    terms: HashSet<*const HeldTerm>,
}

impl HeldVisitor for ParameterReads {
    fn held(&mut self, _: Held) {}
    fn type_node(&mut self, ty: &Type) {
        let parameter = match ty {
            Type::Param(p) => p,
            Type::FamilyApp(app) => &app.param,
            _ => return,
        };
        if self.seen.insert(parameter.id) {
            self.pending.push(parameter.id);
        }
    }
    fn enter_term(&mut self, term: &Rc<HeldTerm>) -> bool {
        self.terms.insert(Rc::as_ptr(term))
    }
}

/// A generated parameter can take an equal view at every index. A definition must
/// also preserve the function-kind constraints of the original parameter.
fn projected_type_aliases(
    poly: &PolyType,
    generated: &HashSet<TypeParamId>,
    graph: &SubtypeGraph,
) -> HashMap<TypeParamId, (usize, usize)> {
    use crate::ccl::ty::cmp_type_for_term;
    use crate::ccl::{ccl_utils::free_witnesses, infer_var::WitnessScope};

    let bindings: HashMap<_, _> = poly
        .function_kinds
        .bindings
        .iter()
        .map(|b| (b.parameter, b))
        .collect();
    let order: HashMap<_, _> = poly
        .params
        .iter()
        .enumerate()
        .map(|(i, p)| (p.param.id, i))
        .collect();
    let defined: HashSet<_> = poly
        .subtypes
        .iter()
        .filter_map(|r| r.defined_parameter().map(|(param, _)| param.id))
        .chain(poly.result_barriers.iter().map(|b| b.parameter))
        .collect();

    let families: HashMap<_, _> = graph
        .vertices
        .iter()
        .enumerate()
        .filter_map(|(vertex, endpoint)| {
            let (parameter, args) = endpoint.ty.applied_parameter()?;
            let id = parameter.id;
            if !endpoint.frame.is_id()
                || !generated.contains(&id)
                || defined.contains(&id)
                || !graph.scopes[endpoint.scope].lexical.is_empty()
            {
                return None;
            }
            let binding = bindings.get(&id)?;
            let binders = &graph.scopes[endpoint.scope].binders;
            let indices = &binding.indices;
            if args.len() != binders.len() || args.len() != indices.len() {
                return None;
            }
            let domains = parameter.index_domains();
            args.iter()
                .zip(domains)
                .zip(indices)
                .all(|((arg, domain), index)| {
                    matches!(&arg.term.node, crate::ccl::TypedExprNode::Var(name) if name == index)
                        && cmp_type_for_term(&arg.term.ty, domain).is_eq()
                        && binders.iter().any(|(binder, ty)| {
                            binder == index && cmp_type_for_term(ty, domain).is_eq()
                        })
                })
                .then_some((vertex, id))
        })
        .collect();
    let scopes: BTreeSet<_> = families
        .keys()
        .map(|&vertex| graph.vertices[vertex].scope)
        .collect();

    let mut aliases = HashMap::new();
    for scope in scopes {
        for class in graph.equality_components(scope) {
            if !class.iter().any(|v| families.contains_key(v)) {
                continue;
            }
            // A definition can use earlier declarations, closed types, and witnesses
            // bound in the family's scope. Include the reads of substitution payloads.
            let mut anchors = Vec::new();
            for &vertex in &class {
                let endpoint = &graph.vertices[vertex];
                let parameter = match &endpoint.ty {
                    Type::Param(p) => Some(p.id),
                    Type::FamilyApp(app)
                        if app
                            .args
                            .iter()
                            .all(|arg| free_witnesses(&arg.term).is_empty()) =>
                    {
                        Some(app.param.id)
                    }
                    _ => None,
                };
                let (anchor_scopes, rank) = match parameter {
                    Some(id) => {
                        let Some(&rank) = order.get(&id) else {
                            continue;
                        };
                        (
                            bindings
                                .get(&id)
                                .map_or(&[][..], |b| b.witness_scopes.as_slice()),
                            rank + 1,
                        )
                    }
                    None if endpoint.frame.is_id()
                        && (closed_witness(&endpoint.ty)
                            || matches!(endpoint.ty, Type::WitnessRef(_))
                            || matches!(&endpoint.ty, Type::CollectionProjection(p)
                            if p.part == crate::ccl::ty::CollectionPart::Keys
                                && free_witnesses(&p.term).is_empty())) =>
                    {
                        (&[][..], 0)
                    }
                    None => continue,
                };
                let mut reads = ParameterReads::default();
                endpoint.ty.walk_held(&mut reads);
                endpoint.frame.walk_held_payloads(&mut reads);
                let latest = reads
                    .seen
                    .iter()
                    .filter_map(|id| order.get(id))
                    .copied()
                    .max();
                anchors.push((rank, vertex, anchor_scopes, latest));
            }
            anchors.sort_unstable_by_key(|&(rank, vertex, _, _)| (rank, vertex));
            for family in class {
                let Some(&id) = families.get(&family) else {
                    continue;
                };
                if graph.vertices[family].scope != scope || aliases.contains_key(&id) {
                    continue;
                }
                let scopes = &bindings[&id].witness_scopes;
                let anchor = anchors.iter().find(|&&(_, vertex, anchor_scopes, latest)| {
                    if latest.is_some_and(|rank| rank >= order[&id]) {
                        return false;
                    }
                    let frame = &graph.vertices[vertex].frame;
                    if let Type::WitnessRef(witness) = &graph.vertices[vertex].ty {
                        return frame.is_id()
                            && scopes.iter().any(|scope| match scope {
                                WitnessScope::Binders(binders) => binders.contains(witness),
                                WitnessScope::Kind(kind) => {
                                    kind.declared_binder_ids().contains(witness)
                                }
                            });
                    }
                    if frame.is_id() {
                        // The equality already holds. Its defining type can read any witness
                        // available to the family, even if it uses fewer of those scopes.
                        anchor_scopes.iter().all(|scope| scopes.contains(scope))
                    } else if bindings[&id].indices.is_empty() {
                        false
                    } else {
                        let term = match anchor_scopes {
                            [] => frame.top_elimination_term(),
                            [WitnessScope::Kind(source)] => frame.kind_elimination_term(source),
                            _ => None,
                        };
                        term.is_some_and(|term| free_witnesses(term).is_empty())
                            && scopes.iter().all(|scope| match scope {
                                WitnessScope::Kind(k) => {
                                    k.is_quantified()
                                        && matches!(
                                            k.quantified_pin(),
                                            KindPin::Plain | KindPin::Compute
                                        )
                                }
                                WitnessScope::Binders(binders) => binders.is_empty(),
                            })
                    }
                });
                if let Some(&(_, anchor, _, _)) = anchor {
                    aliases.insert(id, (family, anchor));
                }
            }
        }
    }
    aliases
}

/// Apply a definition readable in the scheme's own types at every reference to
/// its parameter. A witness projection that needs the caller's kinds stays scoped
/// in its defining premise.
fn substitute_family_definitions(solver: &mut Solver, poly: &mut PolyType) -> bool {
    use crate::ccl::{Ids, TypedExprNode, subst::binder_arguments};

    struct FamilyDefinition {
        /// Argument positions read by the defining type.
        indices: Vec<(usize, Name)>,
        body: Type,
    }

    struct Definitions<'s> {
        solver: &'s mut Solver,
        families: HashMap<TypeParamId, FamilyDefinition>,
        parameters: HashMap<*const TypeParam, (Rc<TypeParam>, Rc<TypeParam>)>,
        memo: crate::ccl::ccl_utils::PredMemo,
    }

    impl HeldRewriter for Definitions<'_> {
        fn type_parameter(&mut self, parameter: &mut Rc<TypeParam>) -> bool {
            if self.families.contains_key(&parameter.id) {
                return false;
            }
            let key = Rc::as_ptr(parameter);
            // Different views of a parameter can hold different clause bounds.
            // Keep the original allocation alive for the duration of the memo.
            if let std::collections::hash_map::Entry::Vacant(entry) = self.parameters.entry(key) {
                entry.insert((Rc::clone(parameter), Rc::clone(parameter)));
                let mut rewritten = (**parameter).clone();
                if rewritten.rewrite_type_payloads(self) {
                    self.parameters.get_mut(&key).unwrap().1 = Rc::new(rewritten);
                }
            }
            let (_, rewritten) = &self.parameters[&key];
            if Rc::ptr_eq(parameter, rewritten) {
                return false;
            }
            *parameter = Rc::clone(rewritten);
            true
        }

        fn replace_type(&mut self, ty: &Type) -> Option<Type> {
            let (parameter, _) = ty.applied_parameter()?;
            let definition = self.families.get(&parameter.id)?;
            definition
                .indices
                .is_empty()
                .then(|| definition.body.clone())
        }

        fn finish_type(&mut self, ty: &mut Type) -> bool {
            let Type::FamilyApp(app) = ty else {
                return false;
            };
            let Some(definition) = self.families.get(&app.param.id) else {
                return false;
            };
            let bindings = definition
                .indices
                .iter()
                .map(|(i, name)| (name, &app.args[*i].term));
            *ty = binder_arguments(bindings)
                .copying(Ids::Fresh)
                .apply_type_in(self.solver, &definition.body);
            true
        }

        fn held_term(&mut self, held: &mut dyn crate::ccl::ty::TermHolder) -> bool {
            let memo = self.memo.clone();
            super::held::rewrite_held_term(&memo, held, |term| term.rewrite_held(self))
        }
    }

    let mut equations: HashMap<_, _> = poly
        .subtypes
        .extract_if(.., |relation| {
            relation.defines_family
                && relation
                    .context
                    .as_ref()
                    .is_none_or(|scope| scope.upper.is_term_substitution())
        })
        .map(|relation| (relation.defined_parameter().unwrap().0.id, relation))
        .collect();
    if equations.is_empty() {
        return false;
    }

    let _frame = crate::ccl::provenance::copy_frame("infer.substitute_family_definitions");
    let mut rewrite = Definitions {
        solver,
        families: HashMap::new(),
        parameters: HashMap::new(),
        memo: Default::default(),
    };
    // A definition names only earlier declarations. Expand each body once.
    poly.params.retain(|declaration| {
        let id = declaration.param.id;
        let Some(equation) = equations.remove(&id) else {
            return true;
        };
        let indices: Vec<_> = equation
            .defined_parameter()
            .unwrap()
            .1
            .iter()
            .map(|arg| {
                let TypedExprNode::Var(name) = &arg.term.node else {
                    unreachable!("a defining equation names the family's indices");
                };
                name.clone()
            })
            .collect();
        let mut body = equation.upper;
        if let Some(context) = &equation.context {
            body = context
                .upper
                .acting_on_type(&body)
                .copying(Ids::Fresh)
                .apply_type_in(rewrite.solver, &body);
        }
        body.rewrite_held(&mut rewrite);
        let reads = crate::ccl::free_names::possible_among_in_type(&indices, &body);
        let indices = indices
            .into_iter()
            .enumerate()
            .filter(|(_, name)| reads.contains(name))
            .collect();
        rewrite
            .families
            .insert(id, FamilyDefinition { indices, body });
        false
    });
    assert!(
        equations.is_empty(),
        "a defining equation names a declared family"
    );
    poly.rewrite_held(&mut rewrite);
    true
}

/// A defining equation is needed only while the scheme or another retained
/// definition reads its parameter.
fn retain_used_definitions(poly: &mut PolyType, defined: &HashSet<TypeParamId>) {
    if defined.is_empty() {
        return;
    }
    let mut equations: HashMap<_, _> = poly
        .subtypes
        .extract_if(.., |r| {
            r.defined_parameter()
                .is_some_and(|(param, _)| defined.contains(&param.id))
        })
        .map(|r| (r.defined_parameter().unwrap().0.id, r))
        .collect();
    if equations.is_empty() {
        return;
    }
    let order: HashMap<_, _> = poly
        .params
        .iter()
        .enumerate()
        .map(|(i, p)| (p.param.id, i))
        .collect();
    let mut declarations: HashMap<_, _> = poly
        .params
        .extract_if(.., |p| defined.contains(&p.param.id))
        .map(|p| (p.param.id, p))
        .collect();
    let mut reads = ParameterReads::default();
    poly.walk_held(&mut reads);
    let mut retained = Vec::new();
    while let Some(id) = reads.pending.pop() {
        let Some(parameter) = declarations.remove(&id) else {
            continue;
        };
        let relation = equations
            .remove(&id)
            .expect("a defined parameter has an equation");
        for ty in parameter.kind.children().iter().chain(
            parameter
                .lower
                .iter()
                .chain(&parameter.upper)
                .map(|(ty, _)| ty),
        ) {
            ty.walk_held(&mut reads);
        }
        relation.walk_held(&mut reads);
        poly.params.push(parameter);
        retained.push((order[&id], relation));
    }
    poly.params.sort_unstable_by_key(|p| order[&p.param.id]);
    retained.sort_unstable_by_key(|(rank, _)| *rank);
    poly.subtypes
        .extend(retained.into_iter().map(|(_, relation)| relation));
}

/// Project kind agreement and witness-range contributions onto the kinds the scheme reads.
fn minimize_kind_relations(
    poly: &mut PolyType,
    definition: &Telescope,
    range_free_kinds: &HashSet<FunKindVarId>,
    generated: &HashSet<TypeParamId>,
    graph: &mut SubtypeGraph,
) -> HashSet<TypeParamId> {
    use crate::ccl::ty::{FunKind, KindPin};
    type Id = FunKindVarId;
    let mut observed = HashSet::<Id>::new();
    let mut observe = visit_handles(1, |held| {
        if let Held::FunKind(k) = held {
            observed.insert(k.uid);
        }
    });
    for ty in poly.types() {
        ty.walk_held(&mut observe);
    }
    for relation in &poly.subtypes {
        relation.walk_metadata(&mut observe);
    }
    for requirement in &poly.requires {
        for (_, member) in &requirement.effect_assoc {
            member.walk_held(&mut observe);
        }
    }
    for b in &poly.function_kinds.bounds {
        match &b.other {
            FunKind::Var(_) => {}
            kind => kind.walk_held(&mut observe),
        }
    }
    poly.capability_scheme.walk_held(&mut observe);
    drop(observe);
    let mut aliases = projected_type_aliases(poly, generated, graph);
    let kinds = &mut poly.function_kinds;
    let mut owners = HashSet::new();
    for binding in &kinds.bindings {
        if !owners.insert(binding.kind.uid) {
            observed.insert(binding.kind.uid);
        }
        for scope in &binding.witness_scopes {
            if let crate::ccl::infer_var::WitnessScope::Kind(k) = scope {
                observed.insert(k.uid);
            }
        }
    }
    let mut declarations: HashMap<_, _> = kinds
        .parameters
        .iter()
        .map(|k| (k.uid, Rc::clone(k)))
        .collect();
    let discarded = discard_unobserved_kind_components(kinds, &mut declarations, &observed, |id| {
        !aliases.contains_key(&id)
    });
    for binding in &kinds.bindings {
        if !discarded.contains(&binding.kind.uid)
            && aliases
                .get(&binding.parameter)
                .is_some_and(|&(_, anchor)| !graph.vertices[anchor].ty.has_no_fun_kind())
        {
            aliases.remove(&binding.parameter);
        }
    }
    // Equal projections in the same telescope need one scoped definition.
    // Later families can name it using an ordinary term substitution.
    let mut scoped_definitions = HashMap::new();
    for parameter in &poly.params {
        let Some(&(family, mut anchor)) = aliases.get(&parameter.param.id) else {
            continue;
        };
        let view = &graph.vertices[anchor];
        if !view.frame.is_term_substitution() {
            let scope = graph.vertices[family].scope;
            let first = *scoped_definitions
                .entry((scope, view.view))
                .or_insert(family);
            if first != family {
                anchor = first;
            }
        }
        graph.define(family, anchor);
    }
    kinds
        .bindings
        .retain(|b| !aliases.contains_key(&b.parameter));
    let mut related = HashSet::<Id>::new();
    let mut observe = visit_handles(1, |held| {
        if let Held::FunKind(k) = held {
            observed.insert(k.uid);
        }
    });
    for b in &kinds.bounds {
        related.insert(b.owner.uid);
        if let FunKind::Var(k) = &b.other {
            related.insert(k.uid);
        }
        b.frame.walk_held_metadata(&mut observe);
    }
    drop(observe);
    for k in &kinds.parameters {
        if let Some(o) = k.binders_of() {
            observed.insert(o.uid);
            observed.insert(k.uid);
        }
    }
    // An ordinary parameter already gets a fresh kind in the caller's scope.
    kinds.bindings.retain(|binding| {
        let kind = &binding.kind;
        !declarations.contains_key(&kind.uid)
            || observed.contains(&kind.uid)
            || related.contains(&kind.uid)
            || kind.quantified_pin() != KindPin::Unpinned
            || kind.has_quantified_names()
            || !kind.telescope.iter().eq(definition.iter())
            || !binding.indices.is_empty()
            || !binding.witness_scopes.is_empty()
    });
    observed.extend(kinds.bindings.iter().map(|binding| binding.kind.uid));
    let mut blocked = HashSet::new();
    let pin_relation = |a: Id, b: Id| {
        range_free_kinds.contains(&a)
            && range_free_kinds.contains(&b)
            && declarations.contains_key(&a)
            && declarations.contains_key(&b)
    };
    let mut pin_edges = BTreeSet::new();
    // A construction answers its range before consulting lower contributions.
    // Identity edges without independent range evidence carry directed reachability.
    let mut lower = BTreeSet::<(Id, Id)>::new();
    let mut upper = BTreeSet::<(Id, Id)>::new();
    for b in &kinds.bounds {
        let FunKind::Var(other) = &b.other else {
            blocked.insert(b.owner.uid);
            continue;
        };
        if pin_relation(b.owner.uid, other.uid) {
            debug_assert!(b.frame.is_id());
            pin_edges.insert((b.owner.uid, other.uid));
            continue;
        }
        if !b.frame.is_id()
            || !declarations.contains_key(&b.owner.uid)
            || !declarations.contains_key(&other.uid)
            || !b.owner.telescope.iter().eq(other.telescope.iter())
            || range_free_kinds.contains(&b.owner.uid)
            || range_free_kinds.contains(&other.uid)
        {
            blocked.insert(b.owner.uid);
            blocked.insert(other.uid);
            continue;
        }
        if b.lower {
            lower.insert((other.uid, b.owner.uid));
        } else {
            upper.insert((b.owner.uid, other.uid));
        }
    }
    for &(a, b) in lower.symmetric_difference(&upper) {
        blocked.insert(a);
        blocked.insert(b);
    }
    for k in declarations.values() {
        if (!range_free_kinds.contains(&k.uid) && k.quantified_pin() != KindPin::Unpinned)
            || k.has_quantified_names()
        {
            observed.insert(k.uid);
        }
    }
    let (removed_pins, pins) = pin_basis(pin_edges, |kind| {
        blocked.contains(&kind) || observed.contains(&kind)
    });
    let arcs = lower
        .intersection(&upper)
        .map(|&(a, b)| (a, b, ()))
        .collect();
    let IdentityProjection {
        blocked,
        removed,
        arcs,
    } = project_identity_graph(
        declarations
            .keys()
            .copied()
            .filter(|id| !range_free_kinds.contains(id)),
        arcs,
        blocked,
        observed,
        Connectivity::DirectedAndUndirected,
        |id| &declarations[&id].telescope,
        |(), ()| (),
    );
    kinds
        .parameters
        .retain(|k| !removed.contains(&k.uid) && !removed_pins.contains(&k.uid));
    kinds.bounds.retain(|b| {
        let FunKind::Var(other) = &b.other else {
            return true;
        };
        if pin_relation(b.owner.uid, other.uid) {
            return false;
        }
        // All reciprocal arcs in an unblocked component are rebuilt below.
        blocked.contains(&b.owner.uid)
            || blocked.contains(&other.uid)
            || !declarations.contains_key(&b.owner.uid)
            || !declarations.contains_key(&other.uid)
    });
    for (a, b) in pins {
        kinds.bounds.push(FunctionKindBound {
            owner: Rc::clone(&declarations[&a]),
            other: FunKind::Var(Rc::clone(&declarations[&b])),
            lower: true,
            frame: Subst::id(),
            reciprocal_at: None,
        });
    }
    for (a, b, ()) in arcs {
        let (a, b) = (&declarations[&a], &declarations[&b]);
        kinds.bounds.push(FunctionKindBound {
            owner: Rc::clone(b),
            other: FunKind::Var(Rc::clone(a)),
            lower: true,
            frame: Subst::id(),
            reciprocal_at: None,
        });
        kinds.bounds.push(FunctionKindBound {
            owner: Rc::clone(a),
            other: FunKind::Var(Rc::clone(b)),
            lower: false,
            frame: Subst::id(),
            reciprocal_at: None,
        });
    }
    aliases.into_keys().collect()
}

/// A component of private kinds with at most one neighbor outside the component
/// cannot contribute a witness range to that neighbor. The component's pin must
/// follow from the neighbor's pin, and its names must remain unread.
fn discard_unobserved_kind_components(
    kinds: &mut FunctionKindScheme,
    declarations: &mut HashMap<FunKindVarId, Rc<FunKindVar>>,
    observed: &HashSet<FunKindVarId>,
    observes_binding: impl Fn(TypeParamId) -> bool,
) -> HashSet<FunKindVarId> {
    use crate::ccl::ty::FunKind;
    let mut related = BTreeSet::new();
    let mut ranges = HashSet::new();
    for bound in &kinds.bounds {
        if let FunKind::Var(other) = &bound.other {
            if declarations.contains_key(&bound.owner.uid) && declarations.contains_key(&other.uid)
            {
                related.insert((bound.owner.uid, other.uid));
                continue;
            }
            ranges.insert(other.uid);
        }
        ranges.insert(bound.owner.uid);
    }
    let mut observed = observed.clone();
    observed.extend(
        kinds
            .bindings
            .iter()
            .filter(|binding| observes_binding(binding.parameter))
            .map(|binding| binding.kind.uid),
    );
    observed.extend(
        kinds
            .parameters
            .iter()
            .filter(|kind| kind.has_quantified_names())
            .map(|kind| kind.uid),
    );
    related.extend(
        declarations
            .values()
            .filter(|kind| kind.quantified_pin() == KindPin::Unpinned)
            .map(|kind| (kind.uid, kind.uid)),
    );
    for kind in &kinds.parameters {
        if let Some(owner) = kind.binders_of() {
            if declarations.contains_key(&owner.uid) {
                related.insert((kind.uid, owner.uid));
            } else {
                ranges.insert(kind.uid);
            }
        }
    }
    let mut neighbors = HashMap::<_, BTreeSet<_>>::new();
    for (a, b) in related {
        neighbors.entry(a).or_default().insert(b);
        neighbors.entry(b).or_default().insert(a);
    }

    // Retained frames and binder owners can make private kinds observable.
    // Recompute the private components until those dependencies close.
    let removed = loop {
        let private = |id| !observed.contains(&id) && !ranges.contains(&id);
        let mut edges = BTreeSet::new();
        for (&id, adjacent) in &neighbors {
            if private(id) {
                edges.insert((id, id));
                edges.extend(adjacent.iter().filter(|&&n| private(n)).map(|&n| (id, n)));
            }
        }
        let mut removed = HashSet::new();
        for component in kind_components(&edges) {
            let mut boundary = component
                .iter()
                .flat_map(|id| &neighbors[id])
                .filter(|&&id| !private(id));
            let neighbor = boundary.next().copied();
            if boundary.any(|&id| Some(id) != neighbor) {
                continue;
            }
            let pin = component.iter().fold(KindPin::Unpinned, |pin, id| {
                pin.join(declarations[id].quantified_pin())
            });
            if pin != KindPin::Conflict
                && neighbor.is_none_or(|id| {
                    let required = declarations[&id].quantified_pin();
                    pin.clone().join(required.clone()) == required
                })
            {
                removed.extend(component);
            }
        }
        let before = observed.len();
        let mut observe = visit_handles(1, |held| {
            if let Held::FunKind(k) = held {
                observed.insert(k.uid);
            }
        });
        for bound in &kinds.bounds {
            if !removed.contains(&bound.owner.uid)
                && !matches!(&bound.other, FunKind::Var(k) if removed.contains(&k.uid))
            {
                bound.frame.walk_held_metadata(&mut observe);
            }
        }
        for k in &kinds.parameters {
            if !removed.contains(&k.uid)
                && let Some(owner) = k.binders_of()
            {
                observe.held(Held::FunKind(Rc::clone(owner)));
            }
        }
        drop(observe);
        if observed.len() == before {
            break removed;
        }
    };
    kinds.bounds.retain(|b| {
        !removed.contains(&b.owner.uid)
            && !matches!(&b.other, FunKind::Var(k) if removed.contains(&k.uid))
    });
    kinds.parameters.retain(|k| !removed.contains(&k.uid));
    declarations.retain(|id, _| !removed.contains(id));
    removed
}

/// In a kind class with no witness ranges, edges only connect the kinds that must agree.
/// A chain through the kinds still read by the scheme preserves the class.
fn pin_basis(
    edges: BTreeSet<(FunKindVarId, FunKindVarId)>,
    observed: impl Fn(FunKindVarId) -> bool,
) -> (HashSet<FunKindVarId>, Vec<(FunKindVarId, FunKindVarId)>) {
    let mut removed = HashSet::new();
    let mut basis = Vec::new();
    for mut component in kind_components(&edges) {
        component.sort_unstable();
        let mut previous = None;
        for kind in component {
            if observed(kind) {
                if let Some(prior) = previous.replace(kind) {
                    basis.push((prior, kind));
                }
            } else {
                removed.insert(kind);
            }
        }
    }
    (removed, basis)
}

fn kind_components(edges: &BTreeSet<(FunKindVarId, FunKindVarId)>) -> Vec<Vec<FunKindVarId>> {
    let kinds: Vec<_> = edges
        .iter()
        .flat_map(|&(a, b)| [a, b])
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let index: HashMap<_, _> = kinds.iter().enumerate().map(|(i, &id)| (id, i)).collect();
    let mut neighbors = vec![Vec::new(); kinds.len()];
    for &(a, b) in edges {
        let (a, b) = (index[&a], index[&b]);
        neighbors[a].push(b);
        neighbors[b].push(a);
    }
    crate::util::strongly_connected(&neighbors)
        .into_iter()
        .map(|component| component.into_iter().map(|i| kinds[i]).collect())
        .collect()
}

/// Project flows that leave the capability intact, carrying the last call site along each path.
/// A filter that changes admission and any other judgment retain the variables they read.
fn minimize_capability_relations(poly: &mut PolyType) {
    use crate::ccl::capabilities::Filter;
    type Id = CapabilityVarId;
    let mut caps = std::mem::take(&mut poly.capability_scheme);
    let mut observed = HashSet::<Id>::new();
    let mut observe = visit_handles(1, |held| {
        if let Held::Capability(v) = held {
            observed.insert(v.uid);
        }
    });
    poly.walk_held(&mut observe);
    for r in &caps.orderings {
        r.walk_held(&mut observe);
    }
    let declarations: HashMap<_, _> = caps
        .parameters
        .iter()
        .map(|v| (v.uid, Rc::clone(v)))
        .collect();
    let mut arcs = BTreeSet::new();
    let preserves_item = |flow: &CapabilityFlow| {
        flow.filter
            == (Filter {
                at: flow.filter.at,
                ..Filter::default()
            })
            && declarations.contains_key(&flow.source.uid)
            && declarations.contains_key(&flow.target.uid)
    };
    for p in &caps.premises {
        match p {
            CapabilityPremise::Flows(flow) if preserves_item(flow) => {
                arcs.insert((flow.source.uid, flow.target.uid, flow.filter.at));
            }
            p => p.walk_held(&mut observe),
        }
    }
    drop(observe);
    let IdentityProjection { removed, arcs, .. } = project_identity_graph(
        declarations.keys().copied(),
        arcs,
        HashSet::new(),
        observed,
        Connectivity::Directed,
        |id| &declarations[&id].telescope,
        |before, after| after.or(before),
    );
    caps.parameters.retain(|v| !removed.contains(&v.uid));
    caps.premises
        .retain(|p| !matches!(p, CapabilityPremise::Flows(flow) if preserves_item(flow)));
    for (a, b, at) in arcs {
        caps.premises.push(CapabilityPremise::Flows(CapabilityFlow {
            source: Rc::clone(&declarations[&a]),
            target: Rc::clone(&declarations[&b]),
            filter: Filter {
                at,
                ..Filter::default()
            },
        }));
    }
    caps.premises.sort_by(CapabilityPremise::cmp_for_scheme);
    caps.premises.dedup();
    poly.capability_scheme = caps;
}

#[derive(Clone, Copy)]
enum Connectivity {
    Directed,
    DirectedAndUndirected,
}

struct IdentityProjection<K, L> {
    blocked: HashSet<K>,
    removed: HashSet<K>,
    arcs: Vec<(K, K, L)>,
}

/// Project an identity-framed graph onto its observed vertices. A private vertex can be
/// removed when its incidence has a no-larger generating set. Edges may carry a composable
/// label whose default is the identity. Kind edges also impose undirected pin connectivity.
fn project_identity_graph<'scope, K, L>(
    vertices: impl IntoIterator<Item = K>,
    arcs: BTreeSet<(K, K, L)>,
    mut blocked: HashSet<K>,
    observed: HashSet<K>,
    connectivity: Connectivity,
    scope: impl Fn(K) -> &'scope Telescope,
    compose: impl Fn(L, L) -> L,
) -> IdentityProjection<K, L>
where
    K: Copy + Ord + std::hash::Hash,
    L: Copy + Default + Ord,
{
    let identity = L::default();
    let mut below = HashMap::<K, BTreeSet<(K, L)>>::new();
    let mut above = HashMap::<K, BTreeSet<(K, L)>>::new();
    for (a, b, label) in arcs {
        if a != b {
            below.entry(b).or_default().insert((a, label));
            above.entry(a).or_default().insert((b, label));
        }
    }
    let mut pending: Vec<_> = blocked.iter().copied().collect();
    while let Some(id) = pending.pop() {
        for &(next, _) in below.get(&id).into_iter().chain(above.get(&id)).flatten() {
            if blocked.insert(next) {
                pending.push(next);
            }
        }
    }
    let mut vertices: Vec<_> = vertices
        .into_iter()
        .filter(|id| !blocked.contains(id))
        .collect();
    vertices.sort_unstable();
    let eligible: HashSet<_> = vertices
        .iter()
        .copied()
        .filter(|id| !observed.contains(id))
        .collect();
    let mut work: BTreeSet<_> = eligible.iter().copied().collect();
    let mut removed = HashSet::new();
    while let Some(id) = work.pop_first() {
        let ins = below.get(&id).cloned().unwrap_or_default();
        let outs = above.get(&id).cloned().unwrap_or_default();
        if ins.is_empty() || outs.is_empty() {
            if matches!(connectivity, Connectivity::DirectedAndUndirected)
                && ins.len() + outs.len() > 1
            {
                continue;
            }
        } else {
            let through = scope(id);
            let fits = |end| scope(end).iter().all(|name| through.contains(name));
            if ins.len().saturating_mul(outs.len()) > ins.len() + outs.len()
                || (ins.iter().any(|&(a, _)| !fits(a)) && outs.iter().any(|&(b, _)| !fits(b)))
            {
                continue;
            }
            // The capability solver discards self-flows. Keep a relay that can bring an
            // item back to the same variable at a different site.
            if ins.iter().any(|&(a, before)| {
                outs.iter()
                    .any(|&(b, after)| a == b && compose(before, after) != identity)
            }) {
                continue;
            }
        }
        removed.insert(id);
        below.remove(&id);
        above.remove(&id);
        for &(a, before) in &ins {
            above.entry(a).or_default().remove(&(id, before));
            for &(b, after) in &outs {
                if a != b {
                    let label = compose(before, after);
                    above.entry(a).or_default().insert((b, label));
                    below.entry(b).or_default().insert((a, label));
                }
            }
        }
        for &(b, after) in &outs {
            below.entry(b).or_default().remove(&(id, after));
        }
        work.extend(
            ins.iter()
                .chain(&outs)
                .map(|&(id, _)| id)
                .filter(|n| eligible.contains(n) && !removed.contains(n)),
        );
    }
    vertices.retain(|id| !removed.contains(id));
    let index: HashMap<_, _> = vertices
        .iter()
        .enumerate()
        .map(|(i, id)| (*id, i))
        .collect();
    let (identity_arcs, other_arcs): (Vec<_>, Vec<_>) = above
        .into_iter()
        .flat_map(|(a, bs)| bs.into_iter().map(move |(b, label)| (a, b, label)))
        .filter(|(a, b, _)| index.contains_key(a) && index.contains_key(b))
        .partition(|&(a, b, label)| label == identity && scope(a).iter().eq(scope(b).iter()));
    let arcs = directed_basis(
        vertices.len(),
        identity_arcs
            .into_iter()
            .map(|(a, b, _)| ((index[&a], index[&b]), (None, None)))
            .collect(),
    )
    .into_iter()
    .map(|(a, b, _)| (vertices[a], vertices[b], identity))
    .chain(other_arcs)
    .collect();
    IdentityProjection {
        blocked,
        removed,
        arcs,
    }
}

/// Replace local inference variables by the type families they quantify. A
/// parameter's index types are the types of its lexical binders.
struct Project<'s> {
    solver: &'s mut Solver,
    cutoff: Level,
    definition: &'s Telescope,
    omitted_indices: &'s HashSet<Name>,
    reduction: &'s Reduction,
    local_names: HashSet<Name>,
    parameters: Vec<crate::ccl::ty::PolyParam>,
    values: HashMap<InferVarId, Type>,
    placing: HashSet<InferVarId>,
    proof_indices: HashMap<super::traits::TraitObligationId, usize>,
    kind_formals: HashMap<FunKindVarId, Rc<FunKindVar>>,
    captured_kind_binders: HashMap<FunKindVarId, Rc<FunKindVar>>,
    capability_formals: HashMap<CapabilityVarId, Rc<CapabilityVar>>,
    ordering_formals: HashMap<u32, Requirement>,
    capability_scheme: CapabilityScheme,
    function_kinds: FunctionKindScheme,
    result_barriers: Vec<crate::ccl::ty::ResultBarrier>,
    memo: crate::ccl::ccl_utils::PredMemo,
    names: HeldNames,
}

impl Project<'_> {
    fn ty(&mut self, ty: &Type) -> Type {
        let mut result = ty.clone();
        result.rewrite_held(self);
        result
    }

    fn binder(&mut self, name: &Name) -> Type {
        let domain = self
            .solver
            .binder_domains
            .get(name)
            .unwrap_or_else(|| panic!("no type recorded for scheme binder {name:?}"))
            .clone();
        self.ty(&domain)
    }

    fn kind(&mut self, k: &Rc<FunKindVar>) -> Rc<FunKindVar> {
        if k.is_quantified() || k.level(self.solver) <= self.cutoff {
            return Rc::clone(k);
        }
        if let Some(formal) = self.kind_formals.get(&k.uid) {
            return Rc::clone(formal);
        }
        // A shallower view can still bind this kind's witnesses. Its namespace
        // is captured even when the kind supplying those names is local.
        let owner = k
            .binders_of()
            .map(|o| self.kind(o))
            .or_else(|| self.captured_kind_binders.get(&k.uid).cloned());
        // These pins are fully determined and have no witness ranges to replay.
        let pin = match k.resolved_in(self.solver) {
            pin @ (KindPin::Plain | KindPin::Compute) => pin,
            _ => k.stamped(self.solver),
        };
        let formal = FunKindVar::quantified(
            self.cutoff + 1,
            k.telescope.clone(),
            pin,
            k.named_binder_ids(self.solver),
            owner,
        );
        self.kind_formals.insert(k.uid, Rc::clone(&formal));
        self.function_kinds.parameters.push(Rc::clone(&formal));
        formal
    }

    fn capability(&mut self, c: &Rc<CapabilityVar>) -> Rc<CapabilityVar> {
        if c.is_quantified() || c.level(self.solver) <= self.cutoff {
            return Rc::clone(c);
        }
        if let Some(formal) = self.capability_formals.get(&c.uid) {
            return Rc::clone(formal);
        }
        let formal =
            CapabilityVar::declare(self.cutoff + 1, c.telescope.clone(), Default::default());
        self.capability_formals.insert(c.uid, Rc::clone(&formal));
        self.capability_scheme.parameters.push(Rc::clone(&formal));
        formal
    }

    /// Recover the lexical source of a variable read under a stored refinement.
    /// Its element index scopes an occurrence of the source family. Any constraints
    /// on that occurrence are still projected under their original frames.
    fn element_source(&mut self, original: &Rc<InferVar>) -> Option<Replacement> {
        let mut variable = Rc::clone(original);
        let mut into = Subst::id();
        while scheme_indices(&variable, self.definition, self.omitted_indices)
            .any(|name| name.elem_index().is_some())
        {
            let (source, step) = element_view(self.solver, &variable)?;
            if source.level(self.solver) <= self.cutoff || self.placing.contains(&source.uid) {
                return None;
            }
            into = Subst::then_in(self.solver, &step, &into, &source.telescope);
            variable = source;
        }
        (variable.uid != original.uid
            && self.reduction.can_place(
                self.solver,
                self.cutoff,
                self.definition,
                original.uid,
                &variable,
            ))
        .then_some(Replacement { variable, into })
    }

    fn at_source(&mut self, replacement: Replacement) -> Type {
        let ty = self.variable(&replacement.variable);
        let mut into = replacement
            .into
            .omit_let_binders(self.omitted_indices)
            .into_owned();
        into.rewrite_held_payloads(self);
        into.apply_type_in(self.solver, &ty)
    }

    fn variable(&mut self, variable: &Rc<InferVar>) -> Type {
        if let Some(ty) = self.reduction.term_type_witnesses.get(&variable.uid) {
            return ty.clone();
        }
        if let Some(value) = self.values.get(&variable.uid) {
            return value.clone();
        }
        if let Some(replacement) = self.reduction.representatives.get(&variable.uid).cloned() {
            return self.at_source(replacement);
        }
        assert!(
            self.placing.insert(variable.uid),
            "a lexical index type must not read a variable bound under that index: {:?} under {:?}",
            variable.uid,
            variable.telescope,
        );
        if let Some(source) = self.element_source(variable) {
            let value = self.at_source(source);
            self.placing.remove(&variable.uid);
            self.values.insert(variable.uid, value.clone());
            return value;
        }
        let mut indices = HashSet::new();
        let scope: Vec<_> = scheme_indices(variable, self.definition, self.omitted_indices)
            .filter(|n| {
                // An opaque name is in scope for the whole body and is entered again
                // at its let. Both entries denote the same value, under one index.
                // A variable standing for a binder's type cannot be indexed by a
                // value whose domain is the variable itself.
                indices.insert(*n)
                    && !matches!(self.solver.binder_domains.get(n), Some(Type::Infer(domain))
                        if self.reduction.representative(domain).uid == variable.uid)
            })
            .cloned()
            .collect();
        let binders: Vec<_> = scope
            .into_iter()
            .rev()
            .map(|name| {
                let domain = self.binder(&name);
                (name, domain)
            })
            .collect();
        let domains: Vec<_> = binders.iter().map(|(_, t)| t.clone()).collect();
        let parameter = TypeParam::opened_family(
            format!("T{}", self.parameters.len() + 1),
            self.cutoff + 1,
            None,
            None,
            domains.clone(),
        );
        let kind = if domains.is_empty() {
            crate::ccl::ty::TypeKind::Type
        } else {
            crate::ccl::ty::TypeKind::family(domains, None)
        };
        self.parameters.push(crate::ccl::ty::PolyParam {
            param: Rc::clone(&parameter),
            kind,
            bound_at: None,
            lower: Vec::new(),
            upper: Vec::new(),
        });
        let function_kind = self.kind(variable.fun_kind());
        let scopes = variable.witness_scopes(self.solver).to_vec();
        let witness_scopes = scopes
            .into_iter()
            .map(|s| {
                use crate::ccl::infer_var::WitnessScope;
                match s {
                    WitnessScope::Kind(kind) => WitnessScope::Kind(self.kind(&kind)),
                    WitnessScope::Binders(_) => s,
                }
            })
            .collect();
        self.function_kinds.bindings.push(TypeParameterBinding {
            parameter: parameter.id,
            kind: function_kind,
            indices: binders.iter().map(|(n, _)| n.clone()).collect(),
            witness_scopes,
        });
        if let Some(private) = variable.opaque() {
            self.result_barriers.push(crate::ccl::ty::ResultBarrier {
                parameter: parameter.id,
                private: Rc::clone(private),
            });
        }
        let ty = if binders.is_empty() {
            Type::Param(parameter)
        } else {
            let args = binders
                .into_iter()
                .map(|(name, ty)| HeldTerm::new(crate::ccl::Expr::var(name).with_ty(ty)))
                .collect();
            Type::FamilyApp(crate::ccl::ty::FamilyApp::new(parameter, args))
        };
        self.values.insert(variable.uid, ty.clone());
        self.placing.remove(&variable.uid);
        ty
    }

    fn subtype(
        &mut self,
        (lower, lower_frame): (&Type, &Subst),
        (upper, upper_frame): (&Type, &Subst),
        guard: Option<&Type>,
    ) -> Option<SubtypeRequirement> {
        // A barrier's lower bounds name its private binders. Keep their names in the
        // premise's context so re-emission checks against the same scope.
        let barrier = [lower, upper]
            .iter()
            .any(|ty| matches!(ty, Type::Infer(v) if v.is_barrier()));
        let mut lower_frame = lower_frame
            .omit_let_binders(self.omitted_indices)
            .into_owned();
        let mut upper_frame = upper_frame
            .omit_let_binders(self.omitted_indices)
            .into_owned();
        let lower_explicit = self.explicit_endpoint(lower, &mut lower_frame);
        let upper_explicit = self.explicit_endpoint(upper, &mut upper_frame);
        let lower = self.ty(lower_explicit.as_ref().unwrap_or(lower));
        let upper = self.ty(upper_explicit.as_ref().unwrap_or(upper));
        lower_frame.rewrite_held_payloads(self);
        upper_frame.rewrite_held_payloads(self);
        if !barrier
            && guard.is_none()
            && lower_frame.is_term_substitution()
            && upper_frame.is_term_substitution()
        {
            // A predicate's element index only has meaning inside the predicate.
            // If both operands enter that scope by the same rename, state the
            // premise under the original typed binders.
            if !lower_frame.is_id()
                && lower_frame == upper_frame
                && lower_frame.binders().all(|name| {
                    self.local_names.contains(name)
                        && lower_frame
                            .renamed(name)
                            .is_some_and(|target| target.elem_index().is_some())
                })
                && let Some(back) = lower_frame.invert()
            {
                let reads = [&lower, &upper].map(|ty| self.names.in_type(ty, EVERY_READ));
                if back
                    .binders()
                    .all(|index| reads.iter().all(|names| !names.contains(index)))
                {
                    return self.relation(lower, upper);
                }
            }
            let lower = lower_frame
                .copying(crate::ccl::Ids::Fresh)
                .apply_type_in(self.solver, &lower);
            let upper = upper_frame
                .copying(crate::ccl::Ids::Fresh)
                .apply_type_in(self.solver, &upper);
            return self.relation(lower, upper);
        }

        let guard = guard.map(|guard| self.ty(guard));
        let mut names = BTreeSet::new();
        for (ty, frame) in [(&lower, &lower_frame), (&upper, &upper_frame)] {
            names.extend(self.names.in_framed_type(ty, frame));
        }
        if let Some(guard) = &guard {
            names.extend(self.names.in_type(guard, EVERY_READ));
        }
        let identity = Subst::id();
        let values = self.premise_value_reads(
            [(&lower, &lower_frame), (&upper, &upper_frame)]
                .into_iter()
                .chain(guard.iter().map(|ty| (ty, &identity))),
        );
        let (binders, lexical) = self.premise_scope(names, &values);
        let mut relation = SubtypeRequirement::new(lower, upper);
        relation.context = Some(Box::new(SubtypeContext {
            lexical,
            binders,
            lower: lower_frame,
            upper: upper_frame,
            guard,
        }));
        Some(relation)
    }

    fn explicit_endpoint(&mut self, ty: &Type, frame: &mut Subst) -> Option<Type> {
        use crate::ccl::{Duplicate, ty::FunKind};
        frame.normalize_witness_respellings(self.solver);
        // A settled name can cross a pure respelling before either endpoint is
        // quantified. Keep the frame whenever its witness still lacks a position.
        if let Type::WitnessRef(witness) = ty
            && let Some(target) = frame.respelling_target()
            && !target.is_quantified()
            && let Some(position) = target.binder_position(self.solver, witness)
            && target
                .arity(self.solver)
                .is_some_and(|arity| position < arity)
        {
            let renamed = frame.apply_witnesses(self.solver, ty);
            *frame = Subst::id();
            return Some(renamed);
        }
        let (kind, term) = frame.kind_elimination()?;
        let keys = crate::ccl::ty::CollectionProjection::keys(Rc::clone(term));
        let shape = keys.collection_domain(self.solver, |domain, owner, shape, upper_path| {
            let FunKind::Var(owner) = owner else {
                return None;
            };
            (upper_path && same_projected_domain(self.solver, domain, owner, ty, kind))
                .then(|| shape.clone())
        })?;
        // The upper collection type carries the known domain into uses of the projection.
        let term = if matches!(term.ty, Type::Infer(_)) {
            HeldTerm::derived(term.clone_preserving_ids().with_ty(shape), term)
        } else {
            Rc::clone(term)
        };
        *frame = Subst::id();
        Some(Type::CollectionProjection(keys.with_term(term)))
    }

    fn scope<'t>(&mut self, types: impl IntoIterator<Item = &'t Type>) -> Vec<(Name, Type)> {
        let names = types
            .into_iter()
            .flat_map(|ty| self.names.in_type(ty, EVERY_READ))
            .collect();
        self.scope_names(names)
    }

    fn scope_names(&mut self, names: BTreeSet<Name>) -> Vec<(Name, Type)> {
        self.premise_scope(names, &HashSet::new()).0
    }

    /// Find the definitions a refinement comparison may unfold. A projection or family
    /// application already gives the value at which it is read. Its equality is governed by
    /// its own type `let`s and frames.
    fn premise_value_reads<'t>(
        &mut self,
        endpoints: impl IntoIterator<Item = (&'t Type, &'t Subst)>,
    ) -> HashSet<Name> {
        let mut watched = HashSet::new();
        if self.solver.lexical_definitions.is_empty() {
            return watched;
        }
        let reads = crate::ccl::free_names::Reads {
            skip_type_arguments: true,
            ..crate::ccl::free_names::VALUE_READS
        };
        let mut work: Vec<_> = endpoints
            .into_iter()
            .flat_map(|(ty, frame)| frame.names_after(self.names.in_type(ty, reads)))
            .collect();
        while let Some(name) = work.pop() {
            if !self.local_names.contains(&name) || !watched.insert(name.clone()) {
                continue;
            }
            if let Some(definition) = self.solver.lexical_definitions.get(&name) {
                work.extend(self.names.read(definition, reads).iter().cloned());
            }
        }
        watched
    }

    fn premise_scope(
        &mut self,
        names: BTreeSet<Name>,
        values: &HashSet<Name>,
    ) -> (Vec<(Name, Type)>, Vec<TypeLetExit>) {
        #[derive(Default)]
        struct Scope {
            active: HashSet<Name>,
            entered: HashSet<Name>,
            binders: Vec<(Name, Type)>,
            lexical: Vec<TypeLetExit>,
        }

        fn enter(project: &mut Project<'_>, name: Name, values: &HashSet<Name>, scope: &mut Scope) {
            if scope.entered.contains(&name) || !project.local_names.contains(&name) {
                return;
            }
            assert!(
                scope.active.insert(name.clone()),
                "a lexical index cannot be recursively typed"
            );
            let domain = project.binder(&name);
            if values.contains(&name)
                && let Some(mut definition) = project.solver.lexical_definitions.get(&name).cloned()
            {
                project.held_term(&mut definition);
                for dependency in project.names.read(&definition, EVERY_READ).iter().cloned() {
                    if !scope.active.contains(&dependency) {
                        enter(project, dependency, values, scope);
                    }
                }
                scope.lexical.push((name.clone(), definition));
            }
            for dependency in project.names.in_type(&domain, EVERY_READ) {
                enter(project, dependency, values, scope);
            }
            scope.active.remove(&name);
            scope.entered.insert(name.clone());
            scope.binders.push((name, domain));
        }

        let mut scope = Scope::default();
        for name in names {
            enter(self, name, values, &mut scope);
        }
        (scope.binders, scope.lexical)
    }

    fn relation(&mut self, lower: Type, upper: Type) -> Option<SubtypeRequirement> {
        // A reflexive comparison needs no premise. In particular, the defining equality
        // of a refinement view can name an element scoped only by that refinement.
        if lower == upper {
            return None;
        }
        // Both endpoints read the same local binders in the premise's scope.
        let names = [&lower, &upper]
            .into_iter()
            .flat_map(|ty| self.names.in_type(ty, EVERY_READ))
            .collect();
        let identity = Subst::id();
        let values = self.premise_value_reads([(&lower, &identity), (&upper, &identity)]);
        let (binders, lexical) = self.premise_scope(names, &values);
        let mut relation = SubtypeRequirement::new(lower, upper);
        if !binders.is_empty() {
            relation.context = Some(Box::new(SubtypeContext {
                lexical,
                binders,
                lower: Subst::id(),
                upper: Subst::id(),
                guard: None,
            }));
        }
        Some(relation)
    }
}

impl HeldRewriter for Project<'_> {
    fn type_node(&mut self, ty: &mut Type) -> bool {
        use crate::ccl::Ids;
        let bindings: Vec<_> = match ty {
            Type::Fun {
                binder: crate::ccl::FunBinder::Whole(name),
                domain,
                ..
            } => vec![(name.clone(), (**domain).clone())],
            Type::Fun {
                binder: crate::ccl::FunBinder::Parameters(names),
                domain,
                ..
            } if names.iter().all(Option::is_some)
                && matches!(domain.former(), Type::Tuple(_) | Type::DepTuple(_)) =>
            {
                crate::ccl::subst::binder_scope(
                    self.solver,
                    &crate::ccl::FunBinder::Parameters(names.clone()),
                    domain,
                    Ids::Fresh,
                )
            }
            Type::Family { binders, .. } | Type::DepTuple(binders) => binders
                .iter()
                .filter_map(|(name, domain)| Some((name.clone()?, domain.clone())))
                .collect(),
            _ => Vec::new(),
        };
        for (name, domain) in bindings {
            self.solver.binder_domains.entry(name).or_insert(domain);
        }
        false
    }

    fn finish_type(&mut self, ty: &mut Type) -> bool {
        use crate::ccl::Ids;
        match ty {
            Type::Fun {
                binder, codomain, ..
            } => {
                let closed =
                    crate::ccl::subst::close_at_binder(self.solver, binder, codomain, Ids::Fresh);
                if closed != **codomain {
                    **codomain = closed;
                    true
                } else {
                    false
                }
            }
            Type::Family { binders, body } => {
                let names: Vec<_> = binders.iter().map(|(n, _)| n.clone()).collect();
                let closed =
                    crate::ccl::subst::close_pi_binders(self.solver, &names, body, Ids::Fresh);
                if closed != **body {
                    **body = closed;
                    true
                } else {
                    false
                }
            }
            Type::DepTuple(components) => {
                let closed = Type::dep_tuple_in(self.solver, components.clone());
                if *ty != closed {
                    *ty = closed;
                    true
                } else {
                    false
                }
            }
            _ => false,
        }
    }

    fn type_variable(&mut self, ty: &Type) -> Option<Type> {
        let Type::Infer(v) = ty else { return None };
        (v.level(self.solver) > self.cutoff).then(|| self.variable(v))
    }

    fn fun_kind_variable(&mut self, k: &Rc<FunKindVar>) -> Option<Rc<FunKindVar>> {
        (!k.is_quantified() && k.level(self.solver) > self.cutoff).then(|| self.kind(k))
    }

    fn capability_variable(&mut self, c: &Rc<CapabilityVar>) -> Option<Rc<CapabilityVar>> {
        (!c.is_quantified() && c.level(self.solver) > self.cutoff).then(|| self.capability(c))
    }

    fn ordering(&mut self, r: &Requirement) -> Option<Requirement> {
        let order = r.ordering()?;
        if order.quantified {
            return None;
        }
        let identity = self
            .ordering_formals
            .entry(order.id)
            .or_insert_with(|| r.quantified_ordering(self.solver))
            .clone();
        let mut view = r.ordering_view(&identity, order.assumptions(self.solver));
        view.rewrite_ordering_parts(self);
        Some(view)
    }

    fn obligation(&mut self, slot: &mut crate::ccl::expr::CallObligation) -> bool {
        let Some(o) = slot.get() else { return false };
        if o.method_level().is_some_and(|level| level <= self.cutoff) {
            // The enclosing scope selects this method for the captured receiver.
            return false;
        }
        let index = self
            .proof_indices
            .get(&o.uid)
            .expect("a call in a scheme's type must name its premise");
        *slot = crate::ccl::expr::CallObligation::Premise(*index);
        true
    }

    fn expression(&mut self, expr: &mut crate::ccl::Expr) -> bool {
        // Project the type already checked at this call. Its target is now known.
        super::super::solve::replace_selected_method(expr).is_some()
    }

    fn held_term(&mut self, held: &mut dyn crate::ccl::ty::TermHolder) -> bool {
        let memo = self.memo.clone();
        super::held::rewrite_held_term(&memo, held, |term| term.rewrite_held(self))
    }
}

/// Identify equal requirements, retaining all associated effect parameters.
fn minimize_requirements(poly: &mut PolyType) {
    #[expect(
        clippy::mutable_key_type,
        reason = "requirement equality does not read solver state"
    )]
    let mut canonical = HashMap::<Rc<TraitRequirement>, usize>::new();
    let mut mapping = Vec::with_capacity(poly.requires.len());
    let mut requirements: Vec<Rc<TraitRequirement>> = Vec::new();
    for requirement in std::mem::take(&mut poly.requires) {
        let index = if let Some(&index) = canonical.get(&requirement) {
            let existing = Rc::make_mut(&mut requirements[index]);
            for association in &requirement.effect_assoc {
                if !existing.effect_assoc.contains(association) {
                    existing.effect_assoc.push(association.clone());
                }
            }
            index
        } else {
            let index = requirements.len();
            canonical.insert(Rc::clone(&requirement), index);
            requirements.push(requirement);
            index
        };
        mapping.push(index);
    }
    poly.requires = requirements;
    for premise in &mut poly.capability_scheme.premises {
        if let CapabilityPremise::TraitEffect { premise, .. } = premise {
            *premise = mapping[*premise];
        }
    }
    if mapping.iter().enumerate().any(|(i, &j)| i != j) {
        rewrite_premises(
            |r| {
                poly.rewrite_held(r);
            },
            |i| (mapping[i] != i).then(|| crate::ccl::expr::CallObligation::Premise(mapping[i])),
        );
    }
}

fn rewrite_premises(
    visit: impl FnOnce(&mut dyn HeldRewriter),
    replacement: impl FnMut(usize) -> Option<crate::ccl::expr::CallObligation>,
) {
    visit(&mut premise_rewriter(replacement));
}

fn premise_rewriter(
    replacement: impl FnMut(usize) -> Option<crate::ccl::expr::CallObligation>,
) -> impl HeldRewriter {
    use crate::ccl::expr::CallObligation;
    struct Rebind<F> {
        replacement: F,
        memo: crate::ccl::ccl_utils::PredMemo,
        nested: usize,
    }
    impl<F: FnMut(usize) -> Option<CallObligation>> HeldRewriter for Rebind<F> {
        fn type_node(&mut self, ty: &mut Type) -> bool {
            if matches!(ty, Type::Poly(_)) {
                self.nested += 1;
            }
            false
        }
        fn finish_type(&mut self, ty: &mut Type) -> bool {
            if matches!(ty, Type::Poly(_)) {
                self.nested -= 1;
            }
            false
        }
        fn obligation(&mut self, slot: &mut CallObligation) -> bool {
            if self.nested != 0 {
                return false;
            }
            let CallObligation::Premise(i) = slot else {
                return false;
            };
            let Some(answer) = (self.replacement)(*i) else {
                return false;
            };
            *slot = answer;
            true
        }
        fn held_term(&mut self, held: &mut dyn crate::ccl::ty::TermHolder) -> bool {
            if self.nested != 0 {
                return false;
            }
            let memo = self.memo.clone();
            super::held::rewrite_held_term(&memo, held, |term| term.rewrite_held(self))
        }
    }
    Rebind {
        replacement,
        memo: Default::default(),
        nested: 0,
    }
}

/// Connect each call in a scheme's held terms to the premise instantiated for it.
#[cfg(test)]
pub(in crate::ccl::infer) fn bind_premises<'t>(
    types: impl IntoIterator<Item = &'t mut Type>,
    proofs: &[Rc<super::traits::TraitObligation>],
) {
    let _frame = crate::ccl::provenance::copy_frame("infer.bind_scheme_premises");
    let mut rebind = bind_premises_to(proofs);
    for ty in types {
        ty.rewrite_held(&mut rebind);
    }
}

/// Use one rewriter for the types and premises of a use so references to the
/// same predicate also share the same term after attaching their proofs.
pub(in crate::ccl::infer) fn bind_premises_to(
    proofs: &[Rc<super::traits::TraitObligation>],
) -> impl HeldRewriter + '_ {
    premise_rewriter(|index| {
        Some(crate::ccl::expr::CallObligation::placed(Rc::clone(
            &proofs[index],
        )))
    })
}

struct ScopedEndpoint {
    view: usize,
    scope: usize,
    ty: Type,
    frame: Subst,
}

#[derive(Default)]
struct ComparisonScope {
    binders: Vec<(Name, Type)>,
    lexical: Vec<TypeLetExit>,
    edges: Vec<(usize, usize, Origins)>,
    equalities: Vec<(usize, usize)>,
}

/// Unconditional subtype comparisons between typed views. Defining equations
/// add equality edges. Guarded premises remain outside the graph.
struct SubtypeGraph {
    vertices: Vec<ScopedEndpoint>,
    vertex_ids: HashMap<(usize, usize), usize>,
    scopes: Vec<ComparisonScope>,
    view_count: usize,
    retained: Vec<SubtypeRequirement>,
}

impl SubtypeGraph {
    fn new(relations: &[SubtypeRequirement]) -> Self {
        #[expect(
            clippy::mutable_key_type,
            reason = "type identity does not read solver state"
        )]
        let mut types = HashMap::<Type, Vec<usize>>::new();
        let mut views: Vec<usize> = Vec::new();
        let mut vertices = Vec::<ScopedEndpoint>::new();
        let mut vertex_ids = HashMap::new();
        let mut node = |ty: &Type, scope: usize, frame: &Subst| {
            let matches = types.entry(ty.clone()).or_default();
            let view = if let Some(&id) = matches
                .iter()
                .find(|&&id| vertices[views[id]].frame.cmp_for_scheme(frame).is_eq())
            {
                id
            } else {
                let id = views.len();
                views.push(vertices.len());
                matches.push(id);
                id
            };
            *vertex_ids.entry((view, scope)).or_insert_with(|| {
                let id = vertices.len();
                vertices.push(ScopedEndpoint {
                    view,
                    scope,
                    ty: ty.clone(),
                    frame: frame.clone(),
                });
                id
            })
        };
        #[expect(clippy::mutable_key_type, reason = "scope types use detached equality")]
        let mut scope_ids = HashMap::<_, Vec<usize>>::new();
        let mut scopes = vec![ComparisonScope::default()];
        #[expect(
            clippy::mutable_key_type,
            reason = "premise identity does not read solver state"
        )]
        let mut seen = HashMap::<&SubtypeRequirement, usize>::new();
        let mut retained: Vec<SubtypeRequirement> = Vec::new();
        let identity = Subst::id();
        for relation in relations {
            let context = relation.context.as_deref();
            if !context.is_some_and(|context| context.guard.is_some()) {
                let scope = context
                    .filter(|context| !context.binders.is_empty())
                    .map_or(0, |context| {
                        let candidates = scope_ids.entry(context.binders.clone()).or_default();
                        if let Some(&id) = candidates.iter().find(|&&id| {
                            let scope = &scopes[id];
                            scope.lexical.len() == context.lexical.len()
                                && lexical_scope_contains(&scope.lexical, &context.lexical)
                        }) {
                            id
                        } else {
                            let id = scopes.len();
                            scopes.push(ComparisonScope {
                                binders: context.binders.clone(),
                                lexical: context.lexical.clone(),
                                ..Default::default()
                            });
                            candidates.push(id);
                            id
                        }
                    });
                let (lower_frame, upper_frame) = context
                    .map(|c| (&c.lower, &c.upper))
                    .unwrap_or((&identity, &identity));
                let lower = node(&relation.lower, scope, lower_frame);
                let upper = node(&relation.upper, scope, upper_frame);
                if relation.defines_family {
                    scopes[scope].equalities.push((lower, upper));
                } else {
                    scopes[scope].edges.push((lower, upper, relation.origins));
                    continue;
                }
            }
            if let Some(&index) = seen.get(relation) {
                let origin = &mut retained[index].origins;
                origin.0 = origin.0.or(relation.origins.0);
                origin.1 = origin.1.or(relation.origins.1);
            } else {
                seen.insert(relation, retained.len());
                retained.push(relation.clone());
            }
        }
        Self {
            vertices,
            vertex_ids,
            scopes,
            view_count: views.len(),
            retained,
        }
    }

    /// A cycle establishes equality throughout the given telescope, using
    /// any premise quantified over binders present in that telescope.
    fn equality_components(&self, scope: usize) -> Vec<Vec<usize>> {
        let mut index = HashMap::new();
        let mut representatives = Vec::new();
        let mut node = |vertex: usize| {
            let view = &self.vertices[vertex];
            let id = *index.entry(view.view).or_insert_with(|| {
                let id = representatives.len();
                representatives.push(vertex);
                id
            });
            if view.scope == scope {
                representatives[id] = vertex;
            }
            id
        };
        let mut links = Vec::new();
        for smaller in &self.scopes {
            if !scope_contains(&self.scopes[scope], smaller) {
                continue;
            }
            for &(lower, upper, _) in &smaller.edges {
                links.push((node(lower), node(upper)));
            }
            for &(lower, upper) in &smaller.equalities {
                let (lower, upper) = (node(lower), node(upper));
                links.push((lower, upper));
                links.push((upper, lower));
            }
        }
        let mut edges = vec![Vec::new(); representatives.len()];
        for (lower, upper) in links {
            edges[lower].push(upper);
        }
        crate::util::strongly_connected(&edges)
            .into_iter()
            .filter(|c| c.len() > 1)
            .map(|c| c.into_iter().map(|view| representatives[view]).collect())
            .collect()
    }

    fn relation(&self, lower: usize, upper: usize, at: Origins) -> SubtypeRequirement {
        let (lower, upper) = (&self.vertices[lower], &self.vertices[upper]);
        let mut relation = SubtypeRequirement::new(lower.ty.clone(), upper.ty.clone()).at(at);
        if lower.scope != 0 || !lower.frame.is_id() || !upper.frame.is_id() {
            relation.context = Some(Box::new(SubtypeContext {
                lexical: self.scopes[lower.scope].lexical.clone(),
                binders: self.scopes[lower.scope].binders.clone(),
                lower: lower.frame.clone(),
                upper: upper.frame.clone(),
                guard: None,
            }));
        }
        relation
    }

    fn define(&mut self, family: usize, anchor: usize) {
        let scope = self.vertices[family].scope;
        let view = self.vertices[anchor].view;
        let anchor = *self.vertex_ids.entry((view, scope)).or_insert_with(|| {
            let id = self.vertices.len();
            let source = &self.vertices[anchor];
            self.vertices.push(ScopedEndpoint {
                view,
                scope,
                ty: source.ty.clone(),
                frame: source.frame.clone(),
            });
            id
        });
        let mut definition = self.relation(family, anchor, (None, None));
        definition.defines_family = true;
        self.scopes[scope].equalities.push((family, anchor));
        self.retained.push(definition);
    }

    /// Contract defining equalities onto their anchors and retain a
    /// reachability basis of the remaining comparisons.
    fn basis(self) -> Vec<SubtypeRequirement> {
        let equalities: Vec<_> = self
            .scopes
            .iter()
            .flat_map(|scope| scope.equalities.iter().copied())
            .collect();
        let mut representative: Vec<_> = (0..self.vertices.len()).collect();
        if !equalities.is_empty() {
            let defined: HashSet<_> = equalities.iter().map(|&(lower, _)| lower).collect();
            let mut neighbors = vec![Vec::new(); self.vertices.len()];
            for &(lower, upper) in &equalities {
                neighbors[lower].push(upper);
                neighbors[upper].push(lower);
            }
            for class in crate::util::strongly_connected(&neighbors) {
                let rep = *class
                    .iter()
                    .min_by_key(|&&vertex| (defined.contains(&vertex), vertex))
                    .unwrap();
                for vertex in class {
                    representative[vertex] = rep;
                }
            }
        }
        let mut origins = HashMap::new();
        for &(lower, upper, at) in self.scopes.iter().flat_map(|scope| &scope.edges) {
            let (lower, upper) = (representative[lower], representative[upper]);
            if lower == upper {
                continue;
            }
            let origin = origins.entry((lower, upper)).or_insert((None, None));
            origin.0 = origin.0.or(at.0);
            origin.1 = origin.1.or(at.1);
        }
        let mut basis = directed_basis(self.vertices.len(), origins);
        remove_scope_implied_edges(
            &mut basis,
            &equalities,
            &self.vertices,
            &self.scopes,
            self.view_count,
        );
        let mut result: Vec<_> = basis
            .into_iter()
            .map(|(a, b, at)| self.relation(a, b, at))
            .collect();
        result.extend(self.retained);
        result
    }
}

#[cfg(test)]
fn subtype_basis(relations: Vec<SubtypeRequirement>) -> Vec<SubtypeRequirement> {
    SubtypeGraph::new(&relations).basis()
}

fn scope_contains(ambient: &ComparisonScope, smaller: &ComparisonScope) -> bool {
    let mut binders = ambient.binders.iter();
    smaller
        .binders
        .iter()
        .all(|binder| binders.any(|at| at == binder))
        && lexical_scope_contains(&ambient.lexical, &smaller.lexical)
}

fn lexical_scope_contains(ambient: &[TypeLetExit], smaller: &[TypeLetExit]) -> bool {
    smaller.iter().all(|(name, definition)| {
        ambient.iter().any(|(other, term)| {
            name == other
                && (Rc::ptr_eq(definition, term)
                    || crate::ccl::eq_term_modulo_ty_slots(definition, term))
        })
    })
}

/// A premise quantified over a typed subscope also holds in the larger scope.
/// Remove an edge only when the retained comparisons give a path in its scope.
fn remove_scope_implied_edges(
    basis: &mut Vec<(usize, usize, Origins)>,
    equalities: &[(usize, usize)],
    vertices: &[ScopedEndpoint],
    scopes: &[ComparisonScope],
    view_count: usize,
) {
    if scopes.len() == 1 {
        return;
    }
    let mut outgoing = vec![Vec::new(); view_count];
    let mut in_scope = vec![Vec::new(); scopes.len()];
    let mut occupied = vec![false; scopes.len()];
    for (index, &(lower, upper, _)) in basis.iter().enumerate() {
        let (from, to) = (&vertices[lower], &vertices[upper]);
        outgoing[from.view].push((to.view, from.scope, Some(index)));
        in_scope[from.scope].push(index);
        occupied[from.scope] = true;
    }
    for &(lower, upper) in equalities {
        let (from, to) = (&vertices[lower], &vertices[upper]);
        outgoing[from.view].push((to.view, from.scope, None));
        outgoing[to.view].push((from.view, from.scope, None));
        occupied[from.scope] = true;
    }

    let mut order: Vec<_> = (1..scopes.len()).collect();
    let size = |scope: &ComparisonScope| (scope.binders.len(), scope.lexical.len());
    order.sort_unstable_by_key(|&id| (size(&scopes[id]), id));
    let mut removed = vec![false; basis.len()];
    let mut visited = vec![usize::MAX; view_count];
    let mut pending = Vec::new();
    for scope in order {
        if in_scope[scope].is_empty() {
            continue;
        }
        let mut available: Vec<_> = scopes
            .iter()
            .enumerate()
            .map(|(id, smaller)| {
                occupied[id]
                    && size(smaller) < size(&scopes[scope])
                    && scope_contains(&scopes[scope], smaller)
            })
            .collect();
        if !available.iter().any(|&present| present) {
            continue;
        }
        available[scope] = true;
        for &index in &in_scope[scope] {
            let (lower, upper, _) = basis[index];
            let (from, to) = (vertices[lower].view, vertices[upper].view);
            removed[index] = true;
            pending.clear();
            pending.push(from);
            while let Some(view) = pending.pop() {
                if visited[view] == index {
                    continue;
                }
                visited[view] = index;
                if view == to {
                    break;
                }
                pending.extend(
                    outgoing[view]
                        .iter()
                        .filter(|(_, at, edge)| {
                            available[*at] && edge.is_none_or(|edge| !removed[edge])
                        })
                        .map(|&(next, _, _)| next),
                );
            }
            removed[index] = visited[to] == index;
        }
    }
    let mut index = 0;
    basis.retain(|_| {
        let keep = !removed[index];
        index += 1;
        keep
    });
}

type Origins = (
    Option<crate::ccl::infer_var::Origin>,
    Option<crate::ccl::infer_var::Origin>,
);

/// Directed reachability basis shared by subtype and reciprocal kind
/// relations. The input vertices have no implicit semantics beyond their
/// directed arcs. Diagnostics are carried along where provided.
fn directed_basis(
    vertices: usize,
    origins: HashMap<(usize, usize), Origins>,
) -> Vec<(usize, usize, Origins)> {
    let mut edges = vec![Vec::<usize>::new(); vertices];
    for &(lower, upper) in origins.keys() {
        edges[lower].push(upper);
    }
    for successors in &mut edges {
        successors.sort_unstable();
    }
    let components = crate::util::strongly_connected(&edges);
    let mut component_of = vec![0; vertices];
    for (i, members) in components.iter().enumerate() {
        for &member in members {
            component_of[member] = i;
        }
    }
    let mut arcs = vec![std::collections::BTreeMap::new(); components.len()];
    for (&(lower, upper), &at) in &origins {
        let (a, b) = (component_of[lower], component_of[upper]);
        if a != b {
            arcs[a]
                .entry(b)
                .and_modify(|edge: &mut (usize, usize, _)| {
                    if (lower, upper) < (edge.0, edge.1) {
                        *edge = (lower, upper, at);
                    }
                })
                .or_insert((lower, upper, at));
        }
    }
    let mut result = Vec::new();
    for members in &components {
        if members.len() <= 1 {
            continue;
        }
        let mut members = members.clone();
        members.sort_unstable();
        let at = members
            .iter()
            .flat_map(|&from| {
                let origins = &origins;
                edges[from]
                    .iter()
                    .filter_map(move |&to| origins.get(&(from, to)).copied())
            })
            .fold((None, None), |(a, b), (c, d)| (a.or(c), b.or(d)));
        for (&a, &b) in members.iter().zip(members.iter().cycle().skip(1)) {
            result.push((a, b, at));
        }
    }
    // Tarjan emits components in reverse topological order. Among the direct
    // successors of a component, a larger index can reach a smaller one, never
    // the reverse. Traverse only successors not already reached by a kept arc.
    let mut visited = vec![usize::MAX; components.len()];
    let mut basis_arcs = vec![Vec::<usize>::new(); components.len()];
    let mut pending = Vec::new();
    for (source, successors) in arcs.iter().enumerate() {
        for (&target, &(lower, upper, at)) in successors.iter().rev() {
            if visited[target] == source {
                continue;
            }
            result.push((lower, upper, at));
            basis_arcs[source].push(target);
            pending.push(target);
            while let Some(next) = pending.pop() {
                if visited[next] == source {
                    continue;
                }
                visited[next] = source;
                pending.extend(
                    basis_arcs[next]
                        .iter()
                        .copied()
                        .filter(|&child| visited[child] != source),
                );
            }
        }
    }
    result
}

/// The obligations reached by a type's quantified solver state.
pub fn scheme_obligations(
    solver: &mut Solver,
    ty: &Type,
    cutoff: Level,
) -> Vec<Rc<super::traits::TraitObligation>> {
    let mut obligations = Inventory::of(solver, cutoff, [ty]).obligations;
    obligations.sort_by_key(|o| o.uid);
    obligations
}

/// Native obligations that a bounded `requires` clause must account for.
pub(in crate::ccl::infer) fn unanswered_requirements(
    solver: &mut Solver,
    ty: &Type,
    cutoff: Level,
) -> Vec<(Rc<super::traits::TraitObligation>, TraitRequirement)> {
    scheme_obligations(solver, ty, cutoff)
        .into_iter()
        .filter_map(|o| o.unanswered_requirement().map(|r| (o, r)))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::infer::solver::scheme::PolyScheme;
    use crate::ccl::infer::solver::{ConstrainCache, constrain_subtype};
    use crate::ccl::{BaseType, Name};

    #[test]
    fn unread_parameters_do_not_index_later_argument_types() {
        let solver = &mut Solver::new();
        let mut scope = Telescope::empty();
        let components: Vec<_> = ["a", "b", "c", "d"]
            .into_iter()
            .map(|spelling| {
                let name = Name::fresh(spelling);
                let ty = Type::Infer(InferVar::fresh_in(solver, 1, &scope));
                solver.binder_domains.insert(name.clone(), ty.clone());
                scope = scope.extended(name.clone());
                (Some(name), ty)
            })
            .collect();
        let body = Type::fun_binding(
            crate::ccl::FunBinder::Parameters(components.iter().map(|(n, _)| n.clone()).collect()),
            Type::DepTuple(components.clone()),
            components[0].1.clone(),
            crate::ccl::ty::FunKind::Compute,
        );
        let scheme = PolyScheme::poly(0, body).generalize(solver);
        assert_eq!(scheme.polymorphic.params.len(), components.len());
        assert!(
            scheme
                .polymorphic
                .params
                .iter()
                .all(|parameter| { matches!(parameter.kind, crate::ccl::ty::TypeKind::Type) })
        );
    }

    #[test]
    fn a_result_barrier_checks_each_use_in_its_own_scope() {
        use crate::ccl::infer::solver::constrain::constrain_subtype_premise;
        use crate::ccl::infer::solver::smt::NoScope;
        use crate::ccl::infer::solver::{barrier, coalesce, compact};
        use crate::ccl::{Expr, Refinement};

        let solver = &mut Solver::new();
        let hidden = Name::fresh("hidden");
        let unread = Name::fresh("unread");
        let boolean = Type::Base(BaseType::Bool);
        solver
            .binder_domains
            .insert(hidden.clone(), boolean.clone());
        let original = InferVar::barrier(
            solver,
            1,
            &Telescope::empty(),
            Rc::from([hidden.clone(), unread]),
        );
        let refined = Type::refined_one(
            boolean.clone(),
            Refinement::born(HeldTerm::new(
                Expr::var(hidden.clone()).with_ty(boolean.clone()),
            )),
        );
        let ty = Type::Infer(original.clone());
        constrain_subtype(solver, &refined, &ty, &mut ConstrainCache::new()).unwrap();
        let scheme = PolyScheme::poly(0, ty).generalize(solver);
        let Type::Param(result) = &scheme.polymorphic.body else {
            panic!("the result has no private indices")
        };
        let [check] = &scheme.polymorphic.result_barriers[..] else {
            panic!("the scheme has one result check")
        };
        assert_eq!(check.parameter, result.id);
        assert_eq!(*check.private, [hidden]);

        let at = crate::ccl::provenance::NodeId::fresh();
        let mut instantiate = || {
            let instance = scheme.instantiate_with_params(
                solver,
                0,
                &Telescope::empty(),
                at.into(),
                &[],
                Default::default(),
            );
            for edge in &instance.bounds {
                constrain_subtype_premise(solver, edge, &mut ConstrainCache::new(), &NoScope)
                    .unwrap();
            }
            let Type::Infer(v) = instance.ty else {
                panic!("expected a result barrier")
            };
            let (result, escaped) = compact::barrier_resolution(solver, &v);
            assert!(escaped.is_empty());
            assert_eq!(
                coalesce::coalesce_compact(solver, &result).unwrap(),
                boolean
            );
            v
        };
        let a = instantiate();
        let b = instantiate();
        assert_ne!(a.opaque().unwrap()[0], original.opaque().unwrap()[0]);
        assert_ne!(a.opaque(), b.opaque());
        constrain_subtype(
            solver,
            &Type::Infer(a),
            &Type::Base(BaseType::Int),
            &mut ConstrainCache::new(),
        )
        .unwrap();
        assert!(matches!(
            &barrier::solve_barrier_vars(solver)[..],
            [barrier::BarrierFailure::Upper { .. }]
        ));
    }

    fn edge(solver: &mut Solver, a: &Rc<InferVar>, b: &Rc<InferVar>) {
        constrain_subtype(
            solver,
            &Type::Infer(Rc::clone(a)),
            &Type::Infer(Rc::clone(b)),
            &mut ConstrainCache::new(),
        )
        .unwrap();
    }

    #[test]
    fn a_subtype_basis_preserves_reachability() {
        let n = 4usize;
        let pairs: Vec<_> = (0..n)
            .flat_map(|a| (0..n).filter(move |&b| b != a).map(move |b| (a, b)))
            .collect();
        let ty = |i| Type::UIntRange(i as u64);
        let index = |t: &Type| match t {
            Type::UIntRange(i) => *i as usize,
            _ => unreachable!(),
        };
        let closure = |relations: &[SubtypeRequirement]| {
            let mut reachable = vec![vec![false; n]; n];
            for (i, row) in reachable.iter_mut().enumerate() {
                row[i] = true;
            }
            for edge in relations {
                reachable[index(&edge.lower)][index(&edge.upper)] = true;
            }
            for k in 0..n {
                for a in 0..n {
                    for b in 0..n {
                        reachable[a][b] |= reachable[a][k] && reachable[k][b];
                    }
                }
            }
            reachable
        };
        for mask in 0..(1usize << pairs.len()) {
            let input: Vec<_> = pairs
                .iter()
                .enumerate()
                .filter(|(i, _)| mask & (1 << i) != 0)
                .map(|(_, &(a, b))| SubtypeRequirement::new(ty(a), ty(b)))
                .collect();
            let expected = closure(&input);
            let actual = subtype_basis(input);
            assert_eq!(closure(&actual), expected, "graph {mask}");
        }
    }

    #[test]
    fn a_scoped_subtype_basis_preserves_which_assignments_satisfy_the_premises() {
        use crate::ccl::{TypedExpr, ty::FamilyApp};

        let index = Name::fresh("index");
        let extra = Name::fresh("extra");
        let domain = Type::UIntRange(3);
        let family = TypeParam::opened_family("F", 1, None, None, vec![domain.clone()]);
        let indexed = Type::FamilyApp(FamilyApp::new(
            family,
            vec![HeldTerm::new(
                TypedExpr::var(index.clone()).with_ty(domain.clone()),
            )],
        ));
        let source = Name::fresh("source");
        let views = [
            (Type::UIntRange(1), Subst::id()),
            (Type::UIntRange(1), Subst::rename(source, index.clone())),
            (Type::UIntRange(2), Subst::id()),
            (indexed, Subst::id()),
        ];
        let scopes = [
            vec![],
            vec![(index.clone(), domain.clone())],
            vec![(index.clone(), domain), (extra.clone(), Type::UIntRange(2))],
            vec![(index, Type::UIntRange(4)), (extra, Type::UIntRange(2))],
        ];
        let visible: [&[usize]; 4] = [&[0], &[0, 1], &[0, 1, 2], &[0, 3]];
        let relation = |lower: usize, upper: usize, scope: usize| {
            let (lower, lower_frame) = &views[lower];
            let (upper, upper_frame) = &views[upper];
            let mut relation = SubtypeRequirement::new(lower.clone(), upper.clone());
            relation.context = Some(Box::new(SubtypeContext {
                lexical: Vec::new(),
                binders: scopes[scope].clone(),
                lower: lower_frame.clone(),
                upper: upper_frame.clone(),
                guard: None,
            }));
            relation
        };
        let mut definition = relation(3, 1, 1);
        definition.defines_family = true;
        let mut guarded = relation(1, 2, 1);
        guarded.context.as_mut().unwrap().guard = Some(Type::Base(BaseType::Bool));
        let candidates = [
            relation(0, 2, 0),
            relation(2, 0, 0),
            relation(0, 1, 1),
            relation(1, 0, 1),
            relation(1, 2, 2),
            relation(2, 3, 2),
            relation(3, 2, 2),
            relation(0, 3, 2),
            relation(0, 3, 3),
            relation(2, 3, 3),
        ];

        let identity = Subst::id();
        let view = |ty: &Type, frame: &Subst| {
            views
                .iter()
                .position(|(t, f)| t == ty && f == frame)
                .unwrap()
        };
        // A Boolean assignment can witness a missing directed path by making its source true
        // and its destination false. Defining equalities require both implications.
        let models = |premises: &[SubtypeRequirement], ambient: usize, guard_holds: bool| {
            let judgments: Vec<_> = premises
                .iter()
                .filter_map(|r| {
                    let context = r.context.as_deref();
                    let scope = context.map_or(0, |c| {
                        scopes.iter().position(|scope| *scope == c.binders).unwrap()
                    });
                    if !visible[ambient].contains(&scope)
                        || (!guard_holds && context.is_some_and(|c| c.guard.is_some()))
                    {
                        return None;
                    }
                    let (lower, upper) =
                        context.map_or((&identity, &identity), |c| (&c.lower, &c.upper));
                    Some((
                        view(&r.lower, lower),
                        view(&r.upper, upper),
                        r.defines_family,
                    ))
                })
                .collect();
            (0..(1 << views.len()))
                .filter(|assignment| {
                    let value = |i| assignment & (1 << i) != 0;
                    judgments.iter().all(|&(a, b, equality)| {
                        (!value(a) || value(b)) && (!equality || !value(b) || value(a))
                    })
                })
                .collect::<Vec<_>>()
        };
        for mask in 0..(1 << candidates.len()) {
            let original: Vec<_> = [definition.clone(), guarded.clone()]
                .into_iter()
                .chain(
                    candidates
                        .iter()
                        .enumerate()
                        .filter(|(i, _)| mask & (1 << i) != 0)
                        .map(|(_, edge)| edge.clone()),
                )
                .collect();
            let reduced = SubtypeGraph::new(&original).basis();
            for scope in 0..scopes.len() {
                for guard_holds in [false, true] {
                    assert_eq!(
                        models(&original, scope, guard_holds),
                        models(&reduced, scope, guard_holds),
                        "graph {mask}, scope {scope}, guard {guard_holds}"
                    );
                }
            }
        }
    }

    #[test]
    fn a_subtype_basis_compares_endpoints_in_the_same_typed_scope() {
        let index = Name::fresh("index");
        let edge = |lower, upper, domain| {
            let mut premise =
                SubtypeRequirement::new(Type::UIntRange(lower), Type::UIntRange(upper));
            premise.context = Some(Box::new(SubtypeContext {
                lexical: Vec::new(),
                binders: vec![(index.clone(), Type::UIntRange(domain))],
                lower: Subst::id(),
                upper: Subst::id(),
                guard: None,
            }));
            premise
        };
        let basis = subtype_basis(vec![
            edge(0, 1, 3),
            edge(1, 2, 3),
            edge(0, 2, 3),
            edge(0, 2, 4),
        ]);
        assert_eq!(basis.len(), 3);
        assert!(basis.contains(&edge(0, 1, 3)));
        assert!(basis.contains(&edge(1, 2, 3)));
        assert!(basis.contains(&edge(0, 2, 4)));
    }

    #[rstest::rstest]
    #[case::all_sites_satisfy_the_premise(1, true)]
    #[case::a_site_has_a_different_definition(2, false)]
    fn lexical_family_equality_applies_only_at_matching_arguments(
        #[case] second: i64,
        #[case] removed: bool,
    ) {
        use crate::ccl::ty::{FamilyApp, PolyParam, TypeKind, TypeLet};
        use crate::ccl::{Lit, TypedExpr};

        let int = Type::Base(BaseType::Int);
        let value = |n| HeldTerm::new(TypedExpr::lit(Lit::Int(n)).with_ty(int.clone()));
        let index = Name::fresh("index");
        let family = TypeParam::opened_family("Item", 1, None, None, vec![int.clone()]);
        let at = |name: &Name| {
            Type::FamilyApp(FamilyApp::new(
                Rc::clone(&family),
                vec![HeldTerm::new(TypedExpr::var(name).with_ty(int.clone()))],
            ))
        };
        let result = Type::Base(BaseType::String);
        let mut lower = SubtypeRequirement::new(result.clone(), at(&index));
        lower.context = Some(Box::new(SubtypeContext {
            binders: vec![(index.clone(), int.clone())],
            lexical: vec![(index.clone(), value(1))],
            lower: Subst::id(),
            upper: Subst::id(),
            guard: None,
        }));
        let mut upper = lower.clone();
        std::mem::swap(&mut upper.lower, &mut upper.upper);
        let bound = |n| {
            let name = Name::fresh("a");
            Type::Let(Rc::new(TypeLet::new(name.clone(), value(n), at(&name))))
        };
        let mut poly = PolyScheme::poly(0, Type::Tuple(vec![bound(1), bound(second)]))
            .polymorphic
            .as_ref()
            .clone();
        poly.params.push(PolyParam {
            param: Rc::clone(&family),
            kind: TypeKind::family(vec![int.clone()], None),
            bound_at: None,
            lower: vec![],
            upper: vec![],
        });
        let kind = FunKindVar::quantified(1, Telescope::empty(), KindPin::Unpinned, vec![], None);
        poly.function_kinds.parameters.push(Rc::clone(&kind));
        poly.function_kinds.bindings.push(TypeParameterBinding {
            parameter: family.id,
            kind,
            indices: vec![index],
            witness_scopes: vec![],
        });
        poly.subtypes.extend([lower, upper]);

        project_lexical_family_equalities(
            &mut Solver::new(),
            &HashSet::from([family.id]),
            &mut poly,
        );
        let Type::Tuple(parts) = &poly.body else {
            panic!("expected the result tuple")
        };
        assert_eq!(TypeLet::peel(&parts[0]).1, &result);
        assert_eq!(TypeLet::peel(&parts[1]).1 == &result, removed);
        assert_eq!(poly.params.is_empty(), removed);
        assert_eq!(poly.subtypes.is_empty(), removed);
        assert_eq!(poly.function_kinds.bindings.is_empty(), removed);
    }

    #[test]
    fn a_subtype_basis_keeps_an_edge_under_a_different_lexical_definition() {
        use crate::ccl::{Lit, TypedExpr};

        let index = Name::fresh("index");
        let edge = |lower, upper, defined_as| {
            let mut premise =
                SubtypeRequirement::new(Type::UIntRange(lower), Type::UIntRange(upper));
            let definition = HeldTerm::new(TypedExpr::lit(Lit::Int(defined_as)));
            premise.context = Some(Box::new(SubtypeContext {
                lexical: vec![(index.clone(), definition)],
                binders: vec![(index.clone(), Type::Base(BaseType::Int))],
                lower: Subst::id(),
                upper: Subst::id(),
                guard: None,
            }));
            premise
        };
        let basis = subtype_basis(vec![
            edge(0, 1, 1),
            edge(1, 2, 1),
            edge(0, 2, 1),
            edge(0, 2, 2),
        ]);
        assert_eq!(basis.len(), 3);
        assert!(!basis.contains(&edge(0, 2, 1)));
        assert!(basis.contains(&edge(0, 2, 2)));
    }

    #[test]
    fn a_subtype_basis_uses_a_bound_under_more_binders() {
        let index = Name::fresh("index");
        let extra = Name::fresh("extra");
        let small = vec![(index.clone(), Type::UIntRange(3))];
        let large = vec![
            (index.clone(), Type::UIntRange(3)),
            (extra.clone(), Type::Base(BaseType::Int)),
        ];
        let different = vec![
            (index, Type::UIntRange(4)),
            (extra, Type::Base(BaseType::Int)),
        ];
        let edge = |lower, upper, binders: &[(Name, Type)]| {
            let mut relation =
                SubtypeRequirement::new(Type::UIntRange(lower), Type::UIntRange(upper));
            relation.context = Some(Box::new(SubtypeContext {
                lexical: Vec::new(),
                binders: binders.to_vec(),
                lower: Subst::id(),
                upper: Subst::id(),
                guard: None,
            }));
            relation
        };
        let first = edge(0, 1, &small);
        let last = edge(1, 2, &large);
        let implied = edge(0, 2, &large);
        let other_scope = edge(0, 2, &different);
        let basis = subtype_basis(vec![
            first.clone(),
            last.clone(),
            implied.clone(),
            edge(0, 1, &large),
            other_scope.clone(),
        ]);
        assert_eq!(basis.len(), 3);
        assert!(basis.contains(&first));
        assert!(basis.contains(&last));
        assert!(basis.contains(&other_scope));

        let throughout = edge(0, 2, &small);
        let first_larger = edge(0, 1, &large);
        let basis = subtype_basis(vec![first_larger, last.clone(), throughout.clone()]);
        assert!(basis.contains(&throughout));

        let mut guarded = first;
        guarded.context.as_mut().unwrap().guard = Some(Type::Base(BaseType::Bool));
        let basis = subtype_basis(vec![guarded, last, implied.clone()]);
        assert!(basis.contains(&implied));
    }

    #[test]
    fn equality_components_include_bounds_under_fewer_binders() {
        let index = Name::fresh("index");
        let binders = vec![(index, Type::UIntRange(3))];
        let edge = |lower, upper, binders: &[(Name, Type)]| {
            let mut relation =
                SubtypeRequirement::new(Type::UIntRange(lower), Type::UIntRange(upper));
            relation.context = Some(Box::new(SubtypeContext {
                lexical: Vec::new(),
                binders: binders.to_vec(),
                lower: Subst::id(),
                upper: Subst::id(),
                guard: None,
            }));
            relation
        };
        let a = edge(0, 1, &[]);
        let b = edge(1, 2, &binders);
        let c = edge(2, 0, &binders);
        let graph = SubtypeGraph::new(&[a.clone(), b.clone(), c.clone()]);
        assert!(graph.equality_components(0).is_empty());
        let classes = graph.equality_components(1);
        assert_eq!(classes.len(), 1);
        assert_eq!(classes[0].len(), 3);
        let mut guarded = a;
        guarded.context.as_mut().unwrap().guard = Some(Type::Base(BaseType::Bool));
        let graph = SubtypeGraph::new(&[guarded, b, c]);
        assert!(graph.equality_components(1).is_empty());
    }

    #[test]
    fn a_subtype_basis_uses_a_defining_equality_in_its_own_scope() {
        use crate::ccl::TypedExpr;
        use crate::ccl::ty::FamilyApp;

        let index = Name::fresh("index");
        let int = Type::Base(BaseType::Int);
        let f = TypeParam::opened_family("F", 1, None, None, vec![int.clone()]);
        let app = Type::FamilyApp(FamilyApp::new(
            f,
            vec![HeldTerm::new(TypedExpr::var(&index).with_ty(int))],
        ));
        let anchor = Type::UIntRange(1);
        let other = Type::UIntRange(2);
        let edge = |lower: &Type, upper: &Type, domain| {
            let mut premise = SubtypeRequirement::new(lower.clone(), upper.clone());
            premise.context = Some(Box::new(SubtypeContext {
                lexical: Vec::new(),
                binders: vec![(index.clone(), Type::UIntRange(domain))],
                lower: Subst::id(),
                upper: Subst::id(),
                guard: None,
            }));
            premise
        };
        let mut definition = edge(&app, &anchor, 3);
        definition.defines_family = true;
        let other_scope = edge(&anchor, &app, 4);
        let basis = subtype_basis(vec![
            definition.clone(),
            edge(&app, &other, 3),
            edge(&other, &anchor, 3),
            edge(&anchor, &other, 3),
            other_scope.clone(),
        ]);
        assert_eq!(basis.len(), 4);
        assert!(basis.contains(&definition));
        assert!(basis.contains(&other_scope));
        assert!(basis.contains(&edge(&anchor, &other, 3)));
        assert!(basis.contains(&edge(&other, &anchor, 3)));
    }

    #[rstest::rstest]
    #[case::equal(true)]
    #[case::only_a_lower_bound(false)]
    fn a_parameter_without_indices_uses_its_equal_type(#[case] reciprocal: bool) {
        use crate::ccl::ty::{PolyParam, TypeKind};

        let domain = Type::UIntRange(3);
        let parameter = TypeParam::opened_family("Keys", 1, None, None, vec![]);
        let keys = Type::Param(Rc::clone(&parameter));
        let mut scheme = PolyScheme::poly(0, keys.clone());
        let poly = Rc::make_mut(&mut scheme.polymorphic);
        poly.params.push(PolyParam {
            param: Rc::clone(&parameter),
            kind: TypeKind::Type,
            bound_at: None,
            lower: Vec::new(),
            upper: Vec::new(),
        });
        let scope = Telescope::empty();
        let kind = FunKindVar::quantified(1, scope.clone(), KindPin::Unpinned, vec![], None);
        poly.function_kinds.parameters.push(Rc::clone(&kind));
        poly.function_kinds.bindings.push(TypeParameterBinding {
            parameter: parameter.id,
            kind,
            indices: Vec::new(),
            witness_scopes: Vec::new(),
        });
        poly.subtypes
            .push(SubtypeRequirement::new(domain.clone(), keys.clone()));
        if reciprocal {
            poly.subtypes
                .push(SubtypeRequirement::new(keys.clone(), domain.clone()));
        }

        let mut graph = SubtypeGraph::new(&poly.subtypes);
        minimize_kind_relations(
            poly,
            &scope,
            &HashSet::new(),
            &HashSet::from([parameter.id]),
            &mut graph,
        );
        poly.subtypes = graph.basis();
        assert_eq!(
            substitute_family_definitions(&mut Solver::new(), poly),
            reciprocal
        );
        if reciprocal {
            assert_eq!(poly.body, domain);
            assert!(poly.params.is_empty());
            assert!(poly.subtypes.is_empty());
            assert!(poly.function_kinds.is_empty());
        } else {
            assert_eq!(poly.body, keys);
            assert_eq!(poly.params.len(), 1);
            assert_eq!(poly.subtypes.len(), 1);
        }
    }

    #[rstest::rstest]
    #[case::equality_in_the_declared_scope(true, false)]
    #[case::only_one_direction(false, false)]
    #[case::enclosing_witness_is_still_in_scope(true, true)]
    fn equal_families_share_the_same_outer_collection_projection(
        #[case] reciprocal: bool,
        #[case] enclosing_witness: bool,
    ) {
        use crate::ccl::TypedExpr;
        use crate::ccl::infer_var::WitnessScope;
        use crate::ccl::ty::{FamilyApp, PolyParam, TypeKind, Witness};

        let int = Type::Base(BaseType::Int);
        let index = Name::fresh("index");
        let value = Name::fresh("collection");
        let params = ["Collection", "View", "SameView"]
            .map(|name| TypeParam::opened_family(name, 1, None, None, vec![int.clone()]));
        let [collection, view, same_view] = params.each_ref().map(|param| {
            Type::FamilyApp(FamilyApp::new(
                Rc::clone(param),
                vec![HeldTerm::new(TypedExpr::var(&index).with_ty(int.clone()))],
            ))
        });
        let term = HeldTerm::new(TypedExpr::var(&value).with_ty(collection.clone()));
        let projection = Subst::eliminating(term);
        let edge = |lower, upper, lower_frame, upper_frame| {
            let mut relation = SubtypeRequirement::new(lower, upper);
            relation.context = Some(Box::new(SubtypeContext {
                lexical: Vec::new(),
                binders: vec![(index.clone(), int.clone())],
                lower: lower_frame,
                upper: upper_frame,
                guard: None,
            }));
            relation
        };
        let scope = Telescope::empty().extended(value);
        let mut scheme = PolyScheme::poly(0, Type::Tuple(vec![view.clone(), same_view.clone()]));
        let poly = Rc::make_mut(&mut scheme.polymorphic);
        for param in &params {
            poly.params.push(PolyParam {
                param: Rc::clone(param),
                kind: TypeKind::family(vec![int.clone()], None),
                bound_at: None,
                lower: Vec::new(),
                upper: Vec::new(),
            });
            let kind = FunKindVar::quantified(1, scope.clone(), KindPin::Unpinned, vec![], None);
            let mut witness_scopes = Vec::new();
            if enclosing_witness && param.id == params[0].id {
                let witness = Witness::mint(TypeKind::Enumerated(vec![int.clone()]));
                witness_scopes.push(WitnessScope::Binders(vec![*witness.id()]));
            }
            poly.function_kinds.parameters.push(Rc::clone(&kind));
            poly.function_kinds.bindings.push(TypeParameterBinding {
                parameter: param.id,
                kind,
                indices: vec![index.clone()],
                witness_scopes,
            });
        }
        for family in [&view, &same_view] {
            poly.subtypes.push(edge(
                family.clone(),
                collection.clone(),
                Subst::id(),
                projection.clone(),
            ));
            if reciprocal {
                poly.subtypes.push(edge(
                    collection.clone(),
                    family.clone(),
                    projection.clone(),
                    Subst::id(),
                ));
            }
        }

        let generated = HashSet::from([params[1].id, params[2].id]);
        let mut graph = SubtypeGraph::new(&poly.subtypes);
        let defined =
            minimize_kind_relations(poly, &scope, &HashSet::new(), &generated, &mut graph);
        poly.subtypes = graph.basis();
        let expected = match (reciprocal, enclosing_witness) {
            (false, _) => HashSet::new(),
            (true, true) => HashSet::from([params[2].id]),
            (true, false) => generated,
        };
        assert_eq!(defined, expected);
        assert_eq!(poly.function_kinds.bindings.len(), 3 - defined.len());
        if reciprocal {
            assert!(substitute_family_definitions(&mut Solver::new(), poly));
            assert_eq!(poly.body, Type::Tuple(vec![view.clone(), view]));
            assert_eq!(poly.params.len(), 2);
        }
        if reciprocal && !enclosing_witness {
            let [definition] = poly.subtypes.as_slice() else {
                panic!("expected one definition of the shared projection");
            };
            assert_eq!(definition.defined_parameter().unwrap().0.id, params[1].id);
            assert_eq!(definition.context.as_ref().unwrap().upper, projection);
        } else {
            assert!(poly.subtypes.iter().all(|r| !r.defines_family));
            if enclosing_witness {
                assert_eq!(poly.subtypes.len(), 2);
                assert!(
                    poly.subtypes
                        .iter()
                        .any(|r| r.context.as_ref().unwrap().lower == projection)
                );
                assert!(
                    poly.subtypes
                        .iter()
                        .any(|r| r.context.as_ref().unwrap().upper == projection)
                );
            }
        }
    }

    #[test]
    fn a_defining_family_substitutes_its_argument_throughout_the_scheme() {
        use crate::ccl::capabilities::{Capabilities, Requirement};
        use crate::ccl::ty::{FamilyApp, PolyParam, TypeKind};
        use crate::ccl::{Lit, TypedExpr};

        let solver = &mut Solver::new();
        let int = Type::Base(BaseType::Int);
        let index = Name::fresh("index");
        let ignored = Name::fresh("ignored");
        let source = Name::fresh("source");
        let result = TypeParam::opened_family("Result", 1, None, None, vec![int.clone()]);
        let alias = TypeParam::opened_family("Alias", 1, None, None, vec![int.clone(); 2]);
        let app = |param: &Rc<TypeParam>, argument| {
            Type::FamilyApp(FamilyApp::new(
                Rc::clone(param),
                vec![HeldTerm::new(argument)],
            ))
        };
        let var = |name| TypedExpr::var(name).with_ty(int.clone());
        let arg = || TypedExpr::lit(Lit::Int(42)).with_ty(int.clone());
        let alias_at = |ignored, index| {
            Type::FamilyApp(FamilyApp::new(
                Rc::clone(&alias),
                vec![HeldTerm::new(ignored), HeldTerm::new(index)],
            ))
        };
        let original = alias_at(TypedExpr::lit(Lit::Int(17)).with_ty(int.clone()), arg());
        let expected = app(&result, arg());
        let dependent =
            TypeParam::opened_family("Dependent", 1, None, None, vec![original.clone()]);

        let mut definition = SubtypeRequirement::new(
            alias_at(var(&ignored), var(&index)),
            app(&result, var(&source)),
        );
        definition.context = Some(Box::new(SubtypeContext {
            lexical: Vec::new(),
            binders: vec![(ignored, int.clone()), (index.clone(), int.clone())],
            lower: Subst::id(),
            upper: Subst::rename(&source, &index),
            guard: None,
        }));
        definition.defines_family = true;

        let mut relation = SubtypeRequirement::new(int.clone(), int.clone());
        relation.context = Some(Box::new(SubtypeContext {
            lexical: Vec::new(),
            binders: Vec::new(),
            lower: Subst::discharge(Name::fresh("value"), arg().with_ty(original.clone())),
            upper: Subst::id(),
            guard: None,
        }));
        let mut scheme = PolyScheme::poly(0, original.clone());
        let poly = Rc::make_mut(&mut scheme.polymorphic);
        poly.params = [&result, &alias, &dependent]
            .into_iter()
            .map(|param| PolyParam {
                param: Rc::clone(param),
                kind: TypeKind::family(param.index_domains().to_vec(), None),
                bound_at: None,
                lower: Vec::new(),
                upper: Vec::new(),
            })
            .collect();
        poly.subtypes = vec![definition, relation];
        poly.capability_scheme.orderings = vec![Requirement::written_orderable_if_required_by(
            original,
            Capabilities::none(),
        )];

        assert!(substitute_family_definitions(solver, poly));
        assert_eq!(poly.body, expected);
        let [result_decl, dependent_decl] = poly.params.as_slice() else {
            panic!("only the two independent declarations should remain");
        };
        assert_eq!(result_decl.param.id, result.id);
        assert_eq!(dependent_decl.param.id, dependent.id);
        assert_eq!(
            dependent_decl.param.index_domains(),
            std::slice::from_ref(&expected)
        );
        assert_eq!(
            dependent_decl.kind.family_domains(),
            Some(std::slice::from_ref(&expected))
        );
        assert_eq!(
            poly.capability_scheme.orderings[0]
                .ordering()
                .unwrap()
                .positions,
            expected
        );
        let [relation] = poly.subtypes.as_mut_slice() else {
            panic!("only the premise with the typed substitution should remain");
        };
        let mut types = Vec::new();
        relation
            .context
            .as_mut()
            .unwrap()
            .lower
            .for_each_term_type_mut(&mut |ty| types.push(ty.clone()));
        assert_eq!(types, vec![expected]);
    }

    #[test]
    fn substituting_a_key_family_preserves_its_instantiated_domains() {
        use crate::ccl::ty::{
            CollectionProjection, FamilyApp, FunKind, PolyParam, TypeKind, Witness,
        };
        use crate::ccl::{FunBinder, TypedExpr};

        let int = Type::Base(BaseType::Int);
        let list = Type::list_of(int.clone());
        let index = Name::fresh("collection");
        let family = TypeParam::opened_family("KeysOf", 1, None, None, vec![list.clone()]);
        let apply =
            |term: Rc<HeldTerm>| Type::FamilyApp(FamilyApp::new(Rc::clone(&family), vec![term]));
        let formal = HeldTerm::new(TypedExpr::var(index.clone()).with_ty(list.clone()));
        let mut definition = SubtypeRequirement::new(
            apply(Rc::clone(&formal)),
            Type::CollectionProjection(CollectionProjection::keys(formal)),
        );
        definition.defines_family = true;
        definition.context = Some(Box::new(SubtypeContext {
            lexical: Vec::new(),
            binders: vec![(index, list.clone())],
            lower: Subst::id(),
            upper: Subst::id(),
            guard: None,
        }));

        for length in [1, 3] {
            let witness = Witness::mint(TypeKind::Enumerated(vec![Type::UIntRange(length)]));
            let boxed = Type::fun_binding(
                FunBinder::None,
                Type::WitnessRef(*witness.id()),
                int.clone(),
                FunKind::Data(Some(Rc::new(vec![witness]))),
            );
            let argument = Name::fresh("argument");
            let actual = HeldTerm::new(
                TypedExpr::apply(
                    TypedExpr::var(argument.clone()).with_ty(boxed.clone()),
                    TypedExpr::builtin(crate::ccl::Builtin::Id)
                        .with_ty(Type::fun(boxed.clone(), boxed.clone())),
                )
                .with_ty(boxed.clone()),
            );
            let scheme = PolyScheme::poly(0, Type::data_fun(apply(actual), int.clone()));
            let mut original = (*scheme.polymorphic).clone();
            original.params.push(PolyParam {
                param: Rc::clone(&family),
                kind: TypeKind::family(vec![list.clone()], None),
                bound_at: None,
                lower: Vec::new(),
                upper: Vec::new(),
            });
            original.subtypes.push(definition.clone());
            let mut reduced = original.clone();
            assert!(substitute_family_definitions(
                &mut Solver::new(),
                &mut reduced
            ));
            assert!(reduced.params.is_empty() && reduced.subtypes.is_empty());

            for (label, poly) in [("original", original), ("reduced", reduced)] {
                for demanded_length in [length, length + 1] {
                    let solver = &mut Solver::new();
                    solver
                        .binder_domains
                        .insert(argument.clone(), boxed.clone());
                    let scope = Telescope::empty().extended(argument.clone());
                    let value = PolyScheme::from_poly(0, poly.clone()).instantiate_with_params(
                        solver,
                        0,
                        &scope,
                        crate::ccl::provenance::NodeId::fresh().into(),
                        &[],
                        Default::default(),
                    );
                    assert_eq!(
                        crate::ccl::subst::type_free_vars(&value.ty),
                        BTreeSet::from([argument.clone()]),
                        "{label} with length {length}",
                    );
                    let demanded = Type::data_fun(Type::UIntRange(demanded_length), int.clone());
                    let comparison =
                        constrain_subtype(solver, &value.ty, &demanded, &mut ConstrainCache::new());
                    assert_eq!(
                        comparison.is_ok(),
                        demanded_length == length,
                        "{label} with length {length} against {demanded_length}: {:?} compared as {comparison:?}",
                        value.ty
                    );
                }
            }
        }
    }

    #[rstest::rstest]
    #[case::result(false)]
    #[case::argument(true)]
    fn replacing_a_sole_bound_preserves_the_types_a_caller_can_use(#[case] argument: bool) {
        use crate::ccl::infer::solver::constrain::constrain_subtype_premise;
        use crate::ccl::infer::solver::smt::NoScope;
        use crate::ccl::ty::{PolyParam, TypeKind};

        let scope = Telescope::empty();
        let int = Type::Base(BaseType::Int);
        let uint = Type::Base(BaseType::UInt);
        let parameter = TypeParam::opened_family("T", 1, None, None, Vec::new());
        let place = Type::Param(Rc::clone(&parameter));
        let kind = FunKindVar::quantified(1, scope.clone(), KindPin::Plain, Vec::new(), None);
        let signature = |ty| {
            if argument {
                Type::fun(ty, int.clone())
            } else {
                Type::fun(int.clone(), ty)
            }
        };
        let scheme = PolyScheme::poly(0, signature(place.clone()));
        let mut original = (*scheme.polymorphic).clone();
        original.params.push(PolyParam {
            param: Rc::clone(&parameter),
            kind: TypeKind::Type,
            bound_at: None,
            lower: Vec::new(),
            upper: Vec::new(),
        });
        original.function_kinds.parameters.push(Rc::clone(&kind));
        original.function_kinds.bindings.push(TypeParameterBinding {
            parameter: parameter.id,
            kind,
            indices: Vec::new(),
            witness_scopes: Vec::new(),
        });
        let bound = Type::data_fun(Type::UIntRange(3), Type::UIntRange(2));
        original.subtypes.push(if argument {
            SubtypeRequirement::new(place.clone(), bound)
        } else {
            SubtypeRequirement::new(bound, place.clone())
        });
        let generated = HashSet::from([parameter.id]);
        let project = |poly: &mut PolyType| {
            let mut solver = Solver::new();
            if argument {
                project_unscoped_body_bounds(&solver, &scope, &generated, poly);
            } else {
                project_result_bound(&mut solver, &scope, &generated, poly);
            }
        };
        let mut reduced = original.clone();
        project(&mut reduced);
        assert!(reduced.params.is_empty() && reduced.subtypes.is_empty());
        assert!(reduced.function_kinds.parameters.is_empty());
        for (label, poly) in [("original", &original), ("projected", &reduced)] {
            for (keys, element, fits) in [
                (3, Type::UIntRange(2), true),
                (3, uint.clone(), !argument),
                (3, Type::UIntRange(1), argument),
                (2, uint.clone(), false),
                (3, int.clone(), false),
            ] {
                let solver = &mut Solver::new();
                let use_ = PolyScheme::from_poly(0, poly.clone()).instantiate_with_params(
                    solver,
                    0,
                    &scope,
                    crate::ccl::provenance::NodeId::fresh().into(),
                    &[],
                    Default::default(),
                );
                for premise in &use_.bounds {
                    constrain_subtype_premise(
                        solver,
                        premise,
                        &mut ConstrainCache::new(),
                        &NoScope,
                    )
                    .unwrap();
                }
                let demanded = signature(Type::data_fun(Type::UIntRange(keys), element));
                assert_eq!(
                    constrain_subtype(solver, &use_.ty, &demanded, &mut ConstrainCache::new())
                        .is_ok(),
                    fits,
                    "{label}: {demanded}",
                );
            }
        }

        // If another requirement reads the parameter, choosing the sole bound
        // for it could change whether that requirement is satisfied.
        let other_bound = Type::data_fun(Type::UIntRange(3), uint);
        original.subtypes.push(if argument {
            SubtypeRequirement::new(other_bound, place)
        } else {
            SubtypeRequirement::new(place, other_bound)
        });
        let observed = original.clone();
        project(&mut original);
        assert_eq!(original, observed);
    }

    #[test]
    fn a_subtype_basis_joins_premises_without_local_binders() {
        let edge =
            |lower, upper| SubtypeRequirement::new(Type::UIntRange(lower), Type::UIntRange(upper));
        let frame = Subst::rename(Name::fresh("from"), Name::fresh("to"));
        let framed_edge = |lower, upper| {
            let mut relation = edge(lower, upper);
            relation.context = Some(Box::new(SubtypeContext {
                lexical: Vec::new(),
                binders: Vec::new(),
                lower: frame.clone(),
                upper: Subst::id(),
                guard: None,
            }));
            relation
        };

        let first = framed_edge(0, 1);
        let second = edge(1, 2);
        let basis = subtype_basis(vec![first.clone(), second.clone(), framed_edge(0, 2)]);
        assert_eq!(basis.len(), 2);
        assert!(basis.contains(&first));
        assert!(basis.contains(&second));
    }

    #[test]
    fn a_subtype_basis_joins_only_equal_views_of_an_endpoint() {
        let scope = vec![(Name::fresh("index"), Type::UIntRange(3))];
        let source = Name::fresh("parameter");
        let at = |value| {
            Subst::discharge(
                source.clone(),
                crate::ccl::Expr::lit(crate::ccl::Lit::Int(value)),
            )
        };
        let edge = |lower, lower_frame, upper, upper_frame| {
            let mut relation =
                SubtypeRequirement::new(Type::UIntRange(lower), Type::UIntRange(upper));
            relation.context = Some(Box::new(SubtypeContext {
                lexical: Vec::new(),
                binders: scope.clone(),
                lower: lower_frame,
                upper: upper_frame,
                guard: None,
            }));
            relation
        };
        let first = edge(0, at(0), 1, at(1));
        let second = edge(1, at(1), 2, at(2));
        let different = edge(1, at(3), 2, at(2));
        let implied = edge(0, at(0), 2, at(2));

        let basis = subtype_basis(vec![
            first.clone(),
            second.clone(),
            different.clone(),
            implied.clone(),
        ]);
        assert_eq!(basis.len(), 3);
        assert!(basis.contains(&first));
        assert!(basis.contains(&second));
        assert!(basis.contains(&different));
        assert!(subtype_basis(vec![first, different, implied.clone()]).contains(&implied));
    }

    #[test]
    fn a_uniform_bound_entails_only_its_typed_instances() {
        let solver = &mut Solver::new();
        let index = Name::fresh("index");
        let scope = Telescope::empty().extended(index.clone());
        let ty = Type::Infer(InferVar::fresh_in(solver, 1, &scope));
        let at = |width| {
            Subst::discharge(
                &index,
                crate::ccl::Expr::lit(crate::ccl::Lit::Int(1)).with_ty(Type::UIntRange(width)),
            )
        };
        let bounds = [
            Bound::conc(ty.clone()),
            Bound::edge(solver, at(3), ty.clone(), at(3)),
            Bound::edge(solver, at(3), ty, at(7)),
        ];
        let kept: Vec<_> = subtype_bounds(solver, &bounds).collect();
        assert_eq!(kept.len(), 2);
        assert!(std::ptr::eq(kept[0], &bounds[0]));
        assert!(std::ptr::eq(kept[1], &bounds[2]));
        assert_eq!(subtype_bounds(solver, &bounds[1..]).count(), 2);
    }

    fn cap_type(v: &Rc<CapabilityVar>) -> Type {
        Type::fun(Type::Base(BaseType::UInt), Type::Base(BaseType::UInt))
            .with_capabilities(crate::ccl::capabilities::Capabilities::var(Rc::clone(v)))
    }

    fn cap_variables(ty: &Type) -> Vec<Rc<CapabilityVar>> {
        use crate::ccl::capabilities::Repr;
        let Type::Tuple(parts) = ty else {
            panic!("tuple of functions");
        };
        parts
            .iter()
            .map(|ty| {
                let Type::Fun { capabilities, .. } = ty else {
                    panic!("function");
                };
                let Repr::Var(v) = capabilities.repr() else {
                    panic!("capability variable");
                };
                Rc::clone(v)
            })
            .collect()
    }

    #[rstest::rstest]
    #[case::identity(None, 2)]
    #[case::effects_only(Some(true), 4)]
    fn capability_flow_uses_the_same_projected_basis_as_subtyping(
        #[case] of_causes: Option<bool>,
        #[case] retained: usize,
    ) {
        use crate::ccl::capabilities::{
            Capability, Effect, Filter, LocatedCapability, Requirement,
        };
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let original: Vec<_> = (0..40)
            .map(|i| CapabilityVar::fresh(solver, 1 + (i % 2), &scope))
            .collect();
        for (i, pair) in original.windows(2).enumerate() {
            let direction = if i == 20 { of_causes } else { None };
            pair[1].flows_from(
                solver,
                &pair[0],
                Filter {
                    of_causes: direction,
                    ..Filter::default()
                },
            );
        }
        assert!(
            original[0]
                .out_edges(solver)
                .iter()
                .chain(original[2].out_edges(solver).iter())
                .any(|(_, c)| c.len() > 1)
        );
        let body = Type::Tuple(vec![
            cap_type(&original[0]),
            cap_type(original.last().unwrap()),
        ]);
        let scheme = PolyScheme::poly(0, body).generalize(solver);
        let caps = &scheme.polymorphic.capability_scheme;
        assert_eq!(caps.parameters.len(), retained);
        assert!(
            caps.parameters
                .iter()
                .all(|v| v.is_quantified() && v.home().is_none())
        );
        assert_eq!(caps.premises.len(), retained - 1);
        assert!(
            caps.premises
                .iter()
                .all(|p| matches!(p, CapabilityPremise::Flows(_)))
        );
        let at_use = |solver: &mut Solver| {
            let at = crate::ccl::provenance::NodeId::fresh();
            let instance = scheme.instantiate_with_params(
                solver,
                0,
                &scope,
                at.into(),
                &[],
                Default::default(),
            );
            assert!(instance.capability_scheme.emit(solver, at).is_empty());
            cap_variables(&instance.ty)
        };
        let a = at_use(solver);
        let b = at_use(solver);
        a[0].record(
            solver,
            LocatedCapability {
                item: Capability::Causes(Effect::AffectWorld),
                at: None,
            },
        );
        let requirement = Capability::Requires(Requirement::observe_world());
        a[0].record(
            solver,
            LocatedCapability {
                item: requirement.clone(),
                at: None,
            },
        );
        let result: Vec<_> = a[1].resolved(solver).iter().cloned().collect();
        assert!(
            result
                .iter()
                .any(|c| c.item == Capability::Causes(Effect::AffectWorld))
        );
        assert_eq!(
            result.iter().any(|c| c.item == requirement),
            of_causes.is_none()
        );
        assert!(b[1].resolved(solver).is_empty());
        assert!(original.last().unwrap().resolved(solver).is_empty());
    }

    #[rstest::rstest]
    #[case::place_in_scope(true, false, 2)]
    #[case::place_leaves_scope(false, false, 3)]
    #[case::located_flow_in_scope(true, true, 2)]
    #[case::located_flow_leaves_scope(false, true, 3)]
    fn a_capability_flow_bypasses_a_scope_only_if_it_preserves_the_place(
        #[case] place_in_scope: bool,
        #[case] at_call: bool,
        #[case] retained: usize,
    ) {
        use crate::ccl::capabilities::{Capability, Effect, Filter, LocatedCapability};
        use crate::ccl::{Name, provenance::NodeId};
        let solver = &mut Solver::new();
        let place = Name::fresh("place");
        let outer = Telescope::empty();
        let scope = outer.extended(place);
        let through = if place_in_scope {
            scope.extended(Name::fresh("inner"))
        } else {
            Telescope::empty().extended(Name::fresh("sibling"))
        };
        let source = CapabilityVar::fresh(solver, 1, &scope);
        let relay = CapabilityVar::fresh(solver, 1, &through);
        let result = CapabilityVar::fresh(solver, 1, &scope);
        let call = at_call.then(NodeId::fresh);
        relay.flows_from(
            solver,
            &source,
            Filter {
                at: call,
                ..Default::default()
            },
        );
        result.flows_from(solver, &relay, Filter::default());

        let body = Type::Tuple(vec![cap_type(&source), cap_type(&result)]);
        let scheme = PolyScheme::poly(0, body).generalize(solver);
        assert_eq!(
            scheme.polymorphic.capability_scheme.parameters.len(),
            retained
        );
        let at = NodeId::fresh();
        let instance =
            scheme.instantiate_with_params(solver, 0, &outer, at.into(), &[], Default::default());
        assert!(instance.capability_scheme.emit(solver, at).is_empty());
        let vars = cap_variables(&instance.ty);
        let place = vars[0].telescope.iter().next().unwrap().clone();
        for item in [
            Capability::Causes(Effect::Write(place)),
            Capability::Causes(Effect::AffectWorld),
        ] {
            vars[0].record(solver, LocatedCapability { item, at: Some(at) });
        }
        let resolved: Vec<_> = vars[1].resolved(solver).iter().cloned().collect();
        assert_eq!(resolved.len(), if place_in_scope { 2 } else { 1 });
        assert!(resolved.iter().all(|entry| entry.at == call.or(Some(at))));
    }

    #[rstest::rstest]
    #[case::parallel_paths(false, 2)]
    #[case::return_to_source(true, 3)]
    fn projected_capability_flows_keep_each_paths_last_site(
        #[case] cyclic: bool,
        #[case] retained: usize,
    ) {
        use crate::ccl::capabilities::{Effect, Filter, LocatedCapability, Pushed};
        use crate::ccl::provenance::NodeId;
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let source = CapabilityVar::fresh(solver, 1, &scope);
        let left = CapabilityVar::fresh(solver, 1, &scope);
        let right = CapabilityVar::fresh(solver, 1, &scope);
        let result = CapabilityVar::fresh(solver, 1, &scope);
        let last_left = NodeId::fresh();
        let last_right = NodeId::fresh();
        let return_site = NodeId::fresh();
        let located = |at| Filter {
            at: Some(at),
            ..Default::default()
        };
        left.flows_from(solver, &source, located(NodeId::fresh()));
        result.flows_from(solver, &left, located(last_left));
        right.flows_from(solver, &source, located(last_right));
        result.flows_from(solver, &right, Filter::default());
        if cyclic {
            source.flows_from(solver, &left, located(return_site));
        }

        let body = Type::Tuple(vec![cap_type(&source), cap_type(&result)]);
        let scheme = PolyScheme::poly(0, body).generalize(solver);
        assert_eq!(
            scheme.polymorphic.capability_scheme.parameters.len(),
            retained
        );
        let at = NodeId::fresh();
        let instance =
            scheme.instantiate_with_params(solver, 0, &scope, at.into(), &[], Default::default());
        assert!(instance.capability_scheme.emit(solver, at).is_empty());
        let vars = cap_variables(&instance.ty);
        vars[0].record(
            solver,
            LocatedCapability {
                item: Capability::Causes(Effect::AffectWorld),
                at: Some(at),
            },
        );
        let pushed_sites = |var: &CapabilityVar| {
            var.pushed(solver)
                .into_iter()
                .filter_map(|entry| match entry {
                    Pushed::Item(item, _) => item.at,
                    _ => None,
                })
                .collect::<BTreeSet<_>>()
        };
        assert_eq!(pushed_sites(&vars[1]), [last_left, last_right].into());
        assert_eq!(pushed_sites(&vars[0]).contains(&return_site), cyclic);
    }

    #[test]
    fn an_internal_capability_limit_is_reached_from_its_input() {
        use crate::ccl::capabilities::{
            Blame, Capability, CapabilityCheckpoint, Effect, Filter, LocatedCapability, Upper,
            exceeded_uppers,
        };
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let input = CapabilityVar::fresh(solver, 1, &scope);
        let checked = CapabilityVar::fresh(solver, 2, &scope);
        checked.bound_above(
            solver,
            Upper {
                allowed: crate::ccl::capabilities::Capabilities::none(),
                of_causes: true,
                of_requires: false,
                forbidden: Default::default(),
                blame: Blame::Signature(None),
            },
        );
        checked.flows_from(solver, &input, Filter::default());
        // The propagation chain is stored on the deeper target. The input's
        // generator incidence still reaches the internal judgment.
        assert!(input.out_edges(solver).is_empty());
        assert_eq!(input.generating_flows(solver).len(), 1);
        let scheme = PolyScheme::poly(0, Type::Tuple(vec![cap_type(&input)])).generalize(solver);
        assert_eq!(scheme.polymorphic.capability_scheme.parameters.len(), 2);
        let checkpoint = CapabilityCheckpoint::of(solver);
        let at = crate::ccl::provenance::NodeId::fresh();
        let instance =
            scheme.instantiate_with_params(solver, 0, &scope, at.into(), &[], Default::default());
        let input = cap_variables(&instance.ty).remove(0);
        assert!(instance.capability_scheme.emit(solver, at).is_empty());
        input.record(
            solver,
            LocatedCapability {
                item: Capability::Causes(Effect::AffectWorld),
                at: Some(at),
            },
        );
        let errors = exceeded_uppers(solver, checkpoint);
        assert_eq!(errors.len(), 1);
        assert_eq!(
            errors[0].capability.item,
            Capability::Causes(Effect::AffectWorld)
        );
    }

    #[test]
    fn a_parameter_dependent_subset_check_survives_generalization() {
        use crate::ccl::capabilities::{
            Blame, Capabilities, Capability, CapabilityCheckpoint, Effect, Filter,
            LocatedCapability, Upper, exceeded_uppers,
        };
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let actual = CapabilityVar::fresh(solver, 1, &scope);
        let provided = CapabilityVar::fresh(solver, 1, &scope);
        let parameter = CapabilityVar::fresh(solver, 1, &scope);
        let fixed = Capability::Causes(Effect::AffectWorld);
        provided.record(
            solver,
            LocatedCapability {
                item: fixed.clone(),
                at: None,
            },
        );
        provided.flows_from(solver, &parameter, Filter::default());
        parameter.flows_from(
            solver,
            &actual,
            Filter {
                stated: [fixed.clone()].into(),
                ..Default::default()
            },
        );
        actual.bound_above(
            solver,
            Upper {
                allowed: Capabilities::var(Rc::clone(&provided)),
                of_causes: true,
                of_requires: false,
                forbidden: Default::default(),
                blame: Blame::Signature(None),
            },
        );
        // Preserve both positions and their shared parameter when instantiating the type.
        let body = Type::Tuple(vec![
            cap_type(&provided).with_capabilities(Capabilities::split(actual, provided)),
            cap_type(&parameter),
        ]);
        let scheme = PolyScheme::poly(0, body).generalize(solver);
        let checkpoint = CapabilityCheckpoint::of(solver);
        let at_use = |solver: &mut Solver| {
            let at = crate::ccl::provenance::NodeId::fresh();
            let instance = scheme.instantiate_with_params(
                solver,
                0,
                &scope,
                at.into(),
                &[],
                Default::default(),
            );
            assert!(instance.capability_scheme.emit(solver, at).is_empty());
            let Type::Tuple(parts) = instance.ty else {
                panic!()
            };
            let Type::Fun {
                capabilities: ports,
                ..
            } = &parts[0]
            else {
                panic!()
            };
            let Type::Fun {
                capabilities: parameter,
                ..
            } = &parts[1]
            else {
                panic!()
            };
            let (actual, provided) = ports.variable_positions().unwrap();
            let upper = actual.uppers(solver).pop().unwrap();
            assert_eq!(upper.allowed.provided_var().unwrap().uid, provided.uid);
            (
                actual.clone(),
                provided.clone(),
                parameter.provided_var().unwrap().clone(),
            )
        };
        let (actual, provided, parameter) = at_use(solver);
        let (_, other_provided, other_parameter) = at_use(solver);
        let added = Capability::Causes(Effect::RunTransaction);
        actual.record(
            solver,
            LocatedCapability {
                item: added.clone(),
                at: None,
            },
        );
        assert!(provided.resolved(solver).iter().any(|c| c.item == added));
        assert!(parameter.resolved(solver).iter().any(|c| c.item == added));
        assert!(
            !other_provided
                .resolved(solver)
                .iter()
                .any(|c| c.item == added)
        );
        assert!(other_parameter.resolved(solver).is_empty());
        assert!(exceeded_uppers(solver, checkpoint).is_empty());
    }

    #[test]
    fn a_subset_check_is_reached_from_its_allowed_variable() {
        use crate::ccl::capabilities::{
            Blame, Capabilities, Capability, CapabilityCheckpoint, Effect, LocatedCapability,
            Upper, exceeded_uppers,
        };
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let actual = CapabilityVar::fresh(solver, 2, &scope);
        let allowed = CapabilityVar::fresh(solver, 1, &scope);
        actual.bound_above(
            solver,
            Upper {
                allowed: Capabilities::var(Rc::clone(&allowed)),
                of_causes: true,
                of_requires: false,
                forbidden: Default::default(),
                blame: Blame::Signature(None),
            },
        );
        actual.record(
            solver,
            LocatedCapability {
                item: Capability::Causes(Effect::RunTransaction),
                at: None,
            },
        );
        let body = Type::Tuple(vec![cap_type(&allowed)]);
        let scheme = PolyScheme::poly(0, body).generalize(solver);
        assert_eq!(scheme.polymorphic.capability_scheme.parameters.len(), 2);
        let checkpoint = CapabilityCheckpoint::of(solver);
        let at = crate::ccl::provenance::NodeId::fresh();
        let instance =
            scheme.instantiate_with_params(solver, 0, &scope, at.into(), &[], Default::default());
        assert!(instance.capability_scheme.emit(solver, at).is_empty());
        assert_eq!(exceeded_uppers(solver, checkpoint).len(), 1);
        let allowed = cap_variables(&instance.ty).remove(0);
        allowed.record(
            solver,
            LocatedCapability {
                item: Capability::Causes(Effect::RunTransaction),
                at: None,
            },
        );
        assert!(exceeded_uppers(solver, checkpoint).is_empty());
    }

    #[test]
    fn a_catch_is_a_filter_premise_not_a_resolved_effect_set() {
        use crate::ccl::capabilities::{
            Capability, Catch, Effect, Filter, LocatedCapability, Raised,
        };
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let source = CapabilityVar::fresh(solver, 1, &scope);
        let result = CapabilityVar::fresh(solver, 1, &scope);
        let at = crate::ccl::provenance::NodeId::fresh();
        let caught = Type::Base(BaseType::Int);
        source.record(
            solver,
            LocatedCapability {
                item: Capability::Causes(Effect::Raise(Raised::at(at, caught.clone()))),
                at: None,
            },
        );
        result.flows_from(
            solver,
            &source,
            Filter {
                catches: Some(Rc::new(Catch::new(at, vec![caught]))),
                ..Filter::default()
            },
        );
        let scheme = PolyScheme::poly(0, Type::Tuple(vec![cap_type(&source), cap_type(&result)]))
            .generalize(solver);
        let instance =
            scheme.instantiate_with_params(solver, 0, &scope, at.into(), &[], Default::default());
        assert!(instance.capability_scheme.emit(solver, at).is_empty());
        let actual = cap_variables(&instance.ty);
        assert!(actual[1].resolved(solver).is_empty());
        actual[0].record(
            solver,
            LocatedCapability {
                item: Capability::Causes(Effect::Raise(Raised::at(
                    crate::ccl::provenance::NodeId::fresh(),
                    Type::Base(BaseType::String),
                ))),
                at: None,
            },
        );
        let remaining: Vec<_> = actual[1].resolved(solver).iter().cloned().collect();
        assert_eq!(remaining.len(), 1);
        assert!(
            matches!(&remaining.first().unwrap().item,Capability::Causes(Effect::Raise(r)) if r.ty==Type::Base(BaseType::String))
        );
    }

    #[test]
    fn conditional_ordering_views_share_only_their_instantiated_proof() {
        use crate::ccl::capabilities::{Capabilities, Capability, LocatedCapability};
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let input = CapabilityVar::fresh(solver, 1, &scope);
        input.set_open_input(solver, true);
        let a = CapabilityVar::fresh(solver, 1, &scope);
        let b = CapabilityVar::fresh(solver, 1, &scope);
        let at = crate::ccl::provenance::NodeId::fresh();
        let r = Requirement::orderable_if_required_by(
            solver,
            Type::UIntRange(3),
            Capabilities::var(Rc::clone(&input)),
            at,
            at,
            None,
            Vec::new(),
        );
        r.record(solver);
        r.ordering().unwrap().decide(solver, true);
        a.record(
            solver,
            LocatedCapability {
                item: Capability::Requires(r.clone()),
                at: None,
            },
        );
        b.record(
            solver,
            LocatedCapability {
                item: Capability::Requires(
                    r.with_ordering(Type::UIntRange(7), Capabilities::var(input)),
                ),
                at: None,
            },
        );
        let scheme =
            PolyScheme::poly(0, Type::Tuple(vec![cap_type(&a), cap_type(&b)])).generalize(solver);
        assert_eq!(scheme.polymorphic.capability_scheme.orderings.len(), 1);
        let at_use = |solver: &mut Solver| {
            let at = crate::ccl::provenance::NodeId::fresh();
            let instance = scheme.instantiate_with_params(
                solver,
                0,
                &scope,
                at.into(),
                &[],
                Default::default(),
            );
            assert!(instance.capability_scheme.emit(solver, at).is_empty());
            let actual = cap_variables(&instance.ty);
            let views: Vec<_> = actual
                .iter()
                .map(
                    |v| match &v.own(solver).iter().next().expect("one requirement").item {
                        Capability::Requires(r) => Rc::clone(r.ordering().unwrap()),
                        _ => panic!("ordering requirement"),
                    },
                )
                .collect();
            assert_eq!(views[0].id, views[1].id);
            assert_eq!(views[0].positions, Type::UIntRange(3));
            assert_eq!(views[1].positions, Type::UIntRange(7));
            assert_eq!(views[0].decision(solver), None);
            views[0].id
        };
        assert_ne!(at_use(solver), at_use(solver));
        assert_eq!(r.ordering().unwrap().decision(solver), Some(true));
    }

    #[test]
    fn associated_effects_name_the_trait_premise_not_its_selected_evidence() {
        use crate::ccl::capabilities::{Capability, Effect, LocatedCapability};
        use crate::ccl::infer::solver::traits::{
            ProductReading, Supplier, Trait, TraitDecl, TraitObligation,
        };
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let actual = CapabilityVar::fresh(solver, 1, &scope);
        let selected = CapabilityVar::fresh(solver, 1, &scope);
        let second = CapabilityVar::fresh(solver, 1, &scope);
        let join = CapabilityVar::fresh(solver, 1, &scope);
        let at = crate::ccl::provenance::NodeId::fresh();
        let ty = Type::Infer(InferVar::fresh(solver, 1));
        let effect = TypeParam::declared("E");
        let assoc = effect.id;
        let trait_ = Trait::declared(TraitDecl {
            module: Vec::new(),
            name: "HasEffect".into(),
            span: chl_parser::ast::Span::new(chl_parser::FileId::ROOT, 0, 0),
            operands: vec![TypeParam::declared("T")],
            term_params: Vec::new(),
            supplied_by: Supplier::Instances,
            assocs: Vec::new(),
            assoc_bounds: Vec::new(),
            effect_assocs: vec![crate::ccl::capabilities::ClauseParam::whole(effect, true)],
            functions: Vec::new(),
            requires: Vec::new(),
            named: Vec::new(),
            products: ProductReading::None,
            structural_reading: None,
            method: false,
            prelude_shadowed: false,
        });
        let o = TraitObligation::new(
            trait_,
            Vec::new(),
            at,
            crate::ccl::infer_var::Origin::Node(at),
        );
        o.watch(solver, &ty, 0);

        actual.bind_trait_effect(solver, &o, assoc);
        selected.record(
            solver,
            LocatedCapability {
                item: Capability::Causes(Effect::AffectWorld),
                at: None,
            },
        );
        actual.flows_from_trait_evidence(solver, &selected);
        second.bind_trait_effect(solver, &o, assoc);
        join.flows_from(solver, &actual, Default::default());
        join.flows_from(solver, &second, Default::default());
        let scheme = PolyScheme::poly(0, Type::Tuple(vec![cap_type(&join)])).generalize(solver);
        assert_eq!(scheme.polymorphic.requires.len(), 1);
        assert!(scheme.polymorphic.capability_scheme.is_empty());
        let [(member_id, member)] = scheme.polymorphic.requires[0].effect_assoc.as_slice() else {
            panic!("expected one associated effect member");
        };
        assert_eq!(*member_id, assoc);
        let Type::Tuple(parts) = &scheme.polymorphic.body else {
            panic!("expected tuple");
        };
        let Type::Fun { capabilities, .. } = &parts[0] else {
            panic!("expected function");
        };
        let set = capabilities.known_set().unwrap();
        assert_eq!(set.params, BTreeSet::from([member.clone()]));
        assert!(set.causes.is_empty());
        let instance =
            scheme.instantiate_with_params(solver, 0, &scope, at.into(), &[], Default::default());
        assert!(instance.capability_scheme.emit(solver, at).is_empty());
        assert!(
            instance.clause_parameters[&member.param.id]
                .resolved(solver)
                .is_empty()
        );
    }

    #[test]
    fn a_dense_order_uses_only_the_generating_chain() {
        let n = 40;
        let premises = (0..n)
            .flat_map(|a| {
                (a + 1..n)
                    .map(move |b| SubtypeRequirement::new(Type::UIntRange(a), Type::UIntRange(b)))
            })
            .collect();
        let basis = subtype_basis(premises);
        assert_eq!(basis.len(), n as usize - 1);
        assert!(basis.iter().all(|r| matches!((&r.lower,&r.upper),
            (Type::UIntRange(a),Type::UIntRange(b)) if a+1 == *b)));
    }

    #[test]
    fn identity_framed_kind_relations_share_the_subtype_basis() {
        let solver = &mut Solver::new();
        let variables: Vec<_> = (0..20).map(|_| InferVar::fresh(solver, 1)).collect();
        for (i, a) in variables.iter().enumerate() {
            for b in &variables[i + 1..] {
                a.fun_kind().record(
                    solver,
                    crate::ccl::FunKind::Var(Rc::clone(b.fun_kind())),
                    false,
                );
                b.fun_kind().record(
                    solver,
                    crate::ccl::FunKind::Var(Rc::clone(a.fun_kind())),
                    true,
                );
            }
        }
        let n = variables.len();
        let body = Type::Tuple(variables.into_iter().map(Type::Infer).collect());
        let scheme = PolyScheme::poly(0, body).generalize(solver);
        assert_eq!(scheme.polymorphic.function_kinds.parameters.len(), n);
        assert_eq!(scheme.polymorphic.function_kinds.bounds.len(), n - 1);
    }

    #[rstest::rstest]
    #[case::plain(KindPin::Plain, 1)]
    #[case::compute(KindPin::Compute, 1)]
    #[case::open(KindPin::Unpinned, 2)]
    fn a_kind_edge_has_a_frame_only_if_it_can_carry_ranges(
        #[case] pin: KindPin,
        #[case] retained: usize,
    ) {
        use crate::ccl::ty::FunKind;
        let solver = &mut Solver::new();
        let index = Name::fresh("index");
        let uint = Type::Base(BaseType::UInt);
        solver.binder_domains.insert(index.clone(), uint.clone());
        let scope = Telescope::empty().extended(index.clone());
        let owner = FunKindVar::fresh(solver, 1, &scope);
        let other = FunKindVar::fresh(solver, 1, &scope);
        match pin {
            KindPin::Plain => owner.record(solver, FunKind::Data(None), true),
            KindPin::Compute => owner.record(solver, FunKind::Compute, true),
            KindPin::Unpinned => {}
            _ => unreachable!(),
        }
        owner.record(solver, FunKind::Var(Rc::clone(&other)), false);
        let payload = Type::Infer(InferVar::fresh(solver, 1));
        owner.record_under(
            solver,
            FunKind::Var(Rc::clone(&other)),
            false,
            Subst::discharge(
                &index,
                crate::ccl::Expr::lit(crate::ccl::Lit::Int(1)).with_ty(payload),
            ),
        );
        let body = Type::Tuple(
            [owner, other]
                .into_iter()
                .map(|kind| {
                    Type::fun_binding(
                        crate::ccl::FunBinder::None,
                        uint.clone(),
                        uint.clone(),
                        FunKind::Var(kind),
                    )
                })
                .collect(),
        );
        let scheme = PolyScheme::poly(0, body).generalize(solver);
        if pin != KindPin::Unpinned {
            assert!(
                scheme
                    .polymorphic
                    .function_kinds
                    .parameters
                    .iter()
                    .all(|k| k.quantified_pin() == pin)
            );
            assert!(
                scheme
                    .polymorphic
                    .function_kinds
                    .bounds
                    .iter()
                    .all(|b| matches!(&b.other, FunKind::Var(_)))
            );
        }
        let bounds: Vec<_> = scheme
            .polymorphic
            .function_kinds
            .bounds
            .iter()
            .filter(|bound| matches!(bound.other, FunKind::Var(_)))
            .collect();
        assert_eq!(bounds.len(), retained);
        assert_eq!(
            bounds.iter().filter(|bound| !bound.frame.is_id()).count(),
            retained - 1
        );
        assert_eq!(scheme.polymorphic.params.len(), retained - 1);
    }

    #[test]
    fn a_range_free_kind_class_keeps_agreement_across_private_relations() {
        use crate::ccl::ty::FunKind;
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let index = Name::fresh("index");
        let uint = Type::Base(BaseType::UInt);
        solver.binder_domains.insert(index.clone(), uint.clone());
        let inner = scope.clone().extended(index);
        let input = FunKindVar::fresh(solver, 1, &scope);
        let first = FunKindVar::fresh(solver, 1, &inner);
        let second = FunKindVar::fresh(solver, 1, &inner);
        let output = FunKindVar::fresh(solver, 1, &scope);
        input.record(solver, FunKind::Data(None), true);
        input.record(solver, FunKind::Var(Rc::clone(&first)), false);
        second.record(solver, FunKind::Var(first), false);
        output.record(solver, FunKind::Var(second), true);
        let function = |kind| {
            Type::fun_binding(
                crate::ccl::FunBinder::None,
                uint.clone(),
                uint.clone(),
                FunKind::Var(kind),
            )
        };
        let scheme = PolyScheme::poly(0, Type::Tuple(vec![function(input), function(output)]))
            .generalize(solver);
        assert_eq!(scheme.polymorphic.function_kinds.parameters.len(), 2);
        assert_eq!(scheme.polymorphic.function_kinds.bounds.len(), 1);

        let site = crate::ccl::provenance::NodeId::fresh().into();
        let instance =
            scheme.instantiate_with_params(solver, 1, &scope, site, &[], Default::default());
        instance.function_kinds.emit(solver);
        let Type::Tuple(parts) = instance.ty else {
            panic!("the instantiated signature is a tuple");
        };
        let (Some(FunKind::Var(input)), Some(FunKind::Var(output))) =
            (parts[0].fun_kind(), parts[1].fun_kind())
        else {
            panic!("both functions have instantiated kinds");
        };
        assert!(input.same_component(solver, output));
        assert_eq!(input.resolved_in(solver), KindPin::Plain);
        assert_eq!(output.resolved_in(solver), KindPin::Plain);
    }

    #[test]
    fn private_kind_components_need_at_most_one_boundary_kind() {
        use crate::ccl::ty::FunKind;
        let scope = Telescope::empty();
        let kind = |pin, owner| FunKindVar::quantified(1, scope.clone(), pin, Vec::new(), owner);
        let a = kind(KindPin::Unpinned, None);
        let b = kind(KindPin::Unpinned, None);
        let bridge = kind(KindPin::Unpinned, None);
        let leaf = kind(KindPin::Unpinned, None);
        let tip = kind(KindPin::Unpinned, None);
        let pinned = kind(KindPin::Data, None);
        let owner = kind(KindPin::Unpinned, None);
        let view = kind(KindPin::Unpinned, Some(Rc::clone(&owner)));
        let shared = kind(KindPin::Unpinned, Some(Rc::clone(&a)));
        let parameters = vec![
            a.clone(),
            b.clone(),
            bridge.clone(),
            leaf.clone(),
            tip.clone(),
            pinned.clone(),
            owner.clone(),
            view.clone(),
            shared.clone(),
        ];
        let bound = |owner: &Rc<FunKindVar>, other: &Rc<FunKindVar>| FunctionKindBound {
            owner: Rc::clone(owner),
            other: FunKind::Var(Rc::clone(other)),
            lower: true,
            frame: Subst::id(),
            reciprocal_at: None,
        };
        let mut kinds = FunctionKindScheme {
            parameters: parameters.clone(),
            bounds: vec![
                bound(&a, &bridge),
                bound(&b, &bridge),
                bound(&a, &leaf),
                bound(&leaf, &tip),
                bound(&b, &pinned),
                bound(&b, &owner),
                bound(&b, &shared),
            ],
            ..Default::default()
        };
        let mut declarations = parameters.into_iter().map(|k| (k.uid, k)).collect();
        let observed = HashSet::from([a.uid, b.uid, view.uid]);
        let removed =
            discard_unobserved_kind_components(&mut kinds, &mut declarations, &observed, |_| true);
        assert_eq!(removed, HashSet::from([leaf.uid, tip.uid]));
        assert!(declarations.contains_key(&owner.uid));
        assert!(declarations.contains_key(&bridge.uid));
        assert!(declarations.contains_key(&pinned.uid));
        assert!(declarations.contains_key(&shared.uid));
    }

    #[rstest::rstest]
    #[case::lower_bound_before_lowering(true, true)]
    #[case::lower_bound_after_lowering(false, true)]
    #[case::upper_bound_before_lowering(true, false)]
    #[case::upper_bound_after_lowering(false, false)]
    fn an_empty_kind_in_a_scheme_transports_ranges_when_its_consumer_is_lowered(
        #[case] arrives_before: bool,
        #[case] lower: bool,
    ) {
        use crate::ccl::ty::{FunKind, TypeKind, Witness};

        let scope = Telescope::empty();
        let solver = &mut Solver::new();
        let producer = FunKindVar::fresh(solver, 2, &scope);
        let consumer = FunKindVar::fresh(solver, 2, &scope);
        let proxy = FunKindVar::proxy(solver, 2, &consumer);
        producer.record(solver, FunKind::Var(Rc::clone(&proxy)), !lower);
        consumer.record(solver, FunKind::Var(proxy), true);
        let function = |kind| {
            Type::fun_binding(
                crate::ccl::FunBinder::None,
                Type::Base(BaseType::UInt),
                Type::Base(BaseType::UInt),
                FunKind::Var(kind),
            )
        };
        let body = Type::Tuple(vec![function(producer), function(consumer)]);
        let scheme = PolyScheme::poly(0, body).generalize(solver);

        let solver = &mut Solver::new();
        let instance = scheme.instantiate_with_params(
            solver,
            2,
            &scope,
            crate::ccl::provenance::NodeId::fresh().into(),
            &[],
            Default::default(),
        );
        instance.function_kinds.emit(solver);
        let Type::Tuple(parts) = instance.ty else {
            panic!("expected both instantiated functions");
        };
        let (Some(FunKind::Var(producer)), Some(FunKind::Var(consumer))) =
            (parts[0].fun_kind(), parts[1].fun_kind())
        else {
            panic!("expected both instantiated fun kinds");
        };
        let expected = TypeKind::Enumerated(vec![Type::UIntRange(3)]);
        let supply_range = |solver: &mut Solver| {
            let sum = FunKind::Data(Some(Rc::new(vec![Witness::mint(expected.clone())])));
            producer.record(solver, sum, lower);
        };
        if arrives_before {
            supply_range(solver);
        }
        super::super::constrain::lower_levels(solver, &parts[1], 1);
        assert_eq!(producer.level(solver), 2);
        assert_eq!(consumer.level(solver), 1);
        if !arrives_before {
            supply_range(solver);
        }
        let check_range = |solver: &mut Solver| {
            assert_eq!(consumer.resolved_in(solver), KindPin::Sum(1));
            assert_eq!(
                super::super::kind_range::fold(
                    solver,
                    consumer,
                    0,
                    &Subst::id(),
                    |_, range, _| range.clone(),
                    |_, _, _, _| panic!("the producer supplies the only witness range"),
                ),
                Some(expected.clone()),
            );
        };
        check_range(solver);

        super::super::constrain::lower_levels(solver, &parts[0], 1);
        super::super::constrain::lower_levels(solver, &parts[1], 0);
        check_range(solver);
    }

    #[test]
    fn a_kind_path_in_the_other_direction_cannot_deliver_a_lower_range() {
        use crate::ccl::ty::{FunKind, TypeKind, Witness};

        let scope = Telescope::empty();
        let solver = &mut Solver::new();
        let middle = FunKindVar::fresh(solver, 2, &scope);
        let producer = FunKindVar::fresh(solver, 2, &scope);
        let consumer = FunKindVar::proxy(solver, 2, &producer);
        // The lower edges already reach the consumer for agreement and level lowering.
        middle.record(solver, FunKind::Var(Rc::clone(&consumer)), true);
        producer.record(solver, FunKind::Var(Rc::clone(&middle)), true);
        producer.record(solver, FunKind::Var(Rc::clone(&consumer)), false);
        let body = Type::Tuple(
            [producer, middle, consumer]
                .into_iter()
                .map(|kind| {
                    Type::fun_binding(
                        crate::ccl::FunBinder::None,
                        Type::Base(BaseType::UInt),
                        Type::Base(BaseType::UInt),
                        FunKind::Var(kind),
                    )
                })
                .collect(),
        );
        let scheme = PolyScheme::poly(0, body).generalize(solver);

        let solver = &mut Solver::new();
        let instance = scheme.instantiate_with_params(
            solver,
            2,
            &scope,
            crate::ccl::provenance::NodeId::fresh().into(),
            &[],
            Default::default(),
        );
        instance.function_kinds.emit(solver);
        let Type::Tuple(parts) = instance.ty else {
            panic!("expected the three instantiated functions");
        };
        let (Some(FunKind::Var(producer)), Some(FunKind::Var(consumer))) =
            (parts[0].fun_kind(), parts[2].fun_kind())
        else {
            panic!("expected instantiated function kinds");
        };
        super::super::constrain::lower_levels(solver, &parts[2], 1);
        assert_eq!(producer.level(solver), 2);
        assert_eq!(consumer.level(solver), 1);
        let expected = TypeKind::Enumerated(vec![Type::UIntRange(3)]);
        let sum = FunKind::Data(Some(Rc::new(vec![Witness::mint(expected.clone())])));
        producer.record(solver, sum, true);
        assert_eq!(consumer.resolved_in(solver), KindPin::Sum(1));
        assert_eq!(
            super::super::kind_range::fold(
                solver,
                consumer,
                0,
                &Subst::id(),
                |_, range, _| range.clone(),
                |_, _, _, _| panic!("the producer supplies one range"),
            ),
            Some(expected),
        );
    }

    #[test]
    fn reciprocal_kind_bounds_replay_in_original_order() {
        use crate::ccl::ty::FunKind;
        let scope = Telescope::empty();
        let kind = || FunKindVar::quantified(1, scope.clone(), KindPin::Unpinned, Vec::new(), None);
        let (a, b, c) = (kind(), kind(), kind());
        let bound =
            |owner: &Rc<FunKindVar>, other: &Rc<FunKindVar>, lower, frame| FunctionKindBound {
                owner: Rc::clone(owner),
                other: FunKind::Var(Rc::clone(other)),
                lower,
                frame,
                reciprocal_at: None,
            };
        let framed = Subst::rename(Name::fresh("index"), Name::fresh("other_index"));
        let original = vec![
            bound(&a, &b, false, Subst::id()),
            bound(&c, &b, true, Subst::id()),
            bound(&a, &c, false, framed.clone()),
            bound(&b, &a, true, Subst::id()),
            bound(&b, &c, false, Subst::id()),
            bound(&c, &a, true, framed),
        ];
        let mut kinds = FunctionKindScheme {
            parameters: vec![a, b, c],
            bounds: original.clone(),
            ..Default::default()
        };
        kinds.compact_reciprocal_bounds();
        assert_eq!(kinds.bounds.len(), 4);
        kinds.expand_reciprocal_bounds();
        assert_eq!(kinds.bounds, original);
    }

    #[test]
    fn a_subtype_kind_bound_keeps_its_replay_position() {
        use crate::ccl::ty::FunKind;
        let scope = Telescope::empty();
        let kind = || FunKindVar::quantified(1, scope.clone(), KindPin::Unpinned, Vec::new(), None);
        let (a, b, c) = (kind(), kind(), kind());
        let (first, second) = (TypeParam::declared("A"), TypeParam::declared("B"));
        let bound = |owner: &Rc<FunKindVar>, other: &Rc<FunKindVar>, lower| FunctionKindBound {
            owner: Rc::clone(owner),
            other: FunKind::Var(Rc::clone(other)),
            lower,
            frame: Subst::id(),
            reciprocal_at: None,
        };
        let original = vec![
            bound(&a, &b, false),
            bound(&c, &b, true),
            bound(&b, &a, true),
            bound(&b, &c, false),
        ];
        let mut poly = PolyScheme::mono(Type::Base(BaseType::Int))
            .polymorphic
            .as_ref()
            .clone();
        poly.subtypes.push(SubtypeRequirement::new(
            Type::Param(Rc::clone(&first)),
            Type::Param(Rc::clone(&second)),
        ));
        let kinds = &mut poly.function_kinds;
        kinds.parameters = vec![Rc::clone(&a), Rc::clone(&b), c];
        kinds.bindings = [(first.id, a), (second.id, b)]
            .into_iter()
            .map(|(parameter, kind)| TypeParameterBinding {
                parameter,
                kind,
                indices: Vec::new(),
                witness_scopes: Vec::new(),
            })
            .collect();
        kinds.bounds = original.clone();
        poly.compact_kind_bounds();
        assert_eq!(poly.function_kinds.bounds.len(), 1);
        assert_eq!(poly.function_kinds.subtype_bounds.len(), 2);
        assert_eq!(
            poly.kind_bounds()
                .map(std::borrow::Cow::into_owned)
                .collect::<Vec<_>>(),
            original
        );

        let mut mapped = poly.map_types(|ty| match ty {
            Type::Param(p) if p.id == first.id => Type::Base(BaseType::Int),
            _ => ty.clone(),
        });
        assert!(mapped.function_kinds.subtype_bounds.is_empty());
        mapped.function_kinds.expand_reciprocal_bounds();
        assert_eq!(mapped.function_kinds.bounds, original);
    }

    #[test]
    fn kind_premise_identity_includes_typed_frames_and_witness_ranges() {
        use crate::ccl::expr::Duplicate;
        use crate::ccl::ty::{FunKind, KindPin, TypeKind, Witness, cmp_type_for_term};
        let k = FunKindVar::quantified(1, Telescope::empty(), KindPin::Unpinned, Vec::new(), None);
        let witness = Witness::mint(TypeKind::Enumerated(vec![Type::UIntRange(3)]));
        let x = Name::fresh("x");
        let expr = crate::ccl::Expr::var(Name::fresh("y"));
        let candidate = FunctionKindBound {
            owner: Rc::clone(&k),
            other: FunKind::Data(Some(Rc::new(vec![witness.clone()]))),
            lower: true,
            frame: Subst::discharge(&x, expr.clone_preserving_ids().with_ty(Type::UIntRange(3))),
            reciprocal_at: None,
        };
        let mut scheme =
            Rc::unwrap_or_clone(PolyScheme::poly(0, Type::Base(BaseType::UInt)).polymorphic);
        scheme.function_kinds.parameters.push(Rc::clone(&k));
        scheme.function_kinds.bounds.push(candidate.clone());
        let original = Type::Poly(Rc::new(scheme.clone()));
        scheme.function_kinds.bounds[0].frame =
            Subst::discharge(&x, expr.with_ty(Type::UIntRange(7)));
        let new_frame = Type::Poly(Rc::new(scheme.clone()));
        assert_ne!(original, new_frame);
        assert!(!cmp_type_for_term(&original, &new_frame).is_eq());
        scheme.function_kinds.bounds[0] = candidate;
        scheme.function_kinds.bounds[0].other = FunKind::Data(Some(Rc::new(vec![
            witness.map_types(|_| Type::UIntRange(7)),
        ])));
        let new_range = Type::Poly(Rc::new(scheme));
        assert_ne!(original, new_range);
        assert!(!cmp_type_for_term(&original, &new_range).is_eq());
    }

    use crate::ccl::capabilities::Effect;

    #[rstest::rstest]
    #[case::round_trip(false, false)]
    #[case::internal_bound(true, false)]
    #[case::scoped_place(false, true)]
    fn independent_callback_clauses_round_trip_with_their_shared_result(
        #[case] internal_bound: bool,
        #[case] scoped_place: bool,
    ) {
        use crate::ccl::capabilities::{
            Blame, Capabilities, Capability, CapabilityRef, Filter, Upper,
        };

        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let result = CapabilityVar::fresh(solver, 1, &scope);
        let int = Type::Base(BaseType::Int);
        let mut input_scope = scope.clone();
        if scoped_place {
            let place = Name::fresh("place");
            let history = Type::history_keyed(
                solver,
                Name::fresh("position"),
                int.clone(),
                int.clone(),
                crate::ccl::ty::HistoryKind::Overwrite,
            );
            solver.binder_domains.insert(place.clone(), history);
            input_scope = input_scope.extended(place);
        }
        let callbacks: Vec<_> = (0..2)
            .map(|_| {
                let accepted = CapabilityVar::fresh(solver, 1, &input_scope);
                accepted.set_open_input(solver, true);
                accepted.bound_above(
                    solver,
                    Upper {
                        allowed: Capabilities::none(),
                        of_causes: false,
                        of_requires: true,
                        forbidden: Default::default(),
                        blame: Blame::Signature(None),
                    },
                );
                let provided = CapabilityVar::fresh(solver, 1, &input_scope);
                provided.flows_from(
                    solver,
                    &accepted,
                    Filter {
                        of_causes: Some(true),
                        ..Default::default()
                    },
                );
                provided.define_direction(solver, false);
                result.flows_from(solver, &provided, Filter::default());
                Type::fun(int.clone(), int.clone())
                    .with_capabilities(Capabilities::split(accepted, provided))
            })
            .collect();
        if internal_bound {
            let checked = CapabilityVar::fresh(solver, 1, &scope);
            checked.flows_from(solver, &result, Filter::default());
            checked.bound_above(
                solver,
                Upper {
                    allowed: Capabilities::none(),
                    of_causes: true,
                    of_requires: false,
                    forbidden: Default::default(),
                    blame: Blame::Signature(None),
                },
            );
        }
        let body = Type::fun_binding(
            crate::ccl::FunBinder::Parameters(vec![None; callbacks.len()]),
            Type::Tuple(callbacks),
            int,
            crate::ccl::ty::FunKind::Compute,
        )
        .with_capabilities(Capabilities::var(result));
        let inferred = PolyScheme::poly(0, body).generalize(solver).polymorphic;
        if scoped_place {
            assert!(inferred.params.is_empty());
            assert!(!inferred.capability_scheme.is_empty());
            return;
        }
        if internal_bound {
            assert!(inferred.params.is_empty());
            assert!(inferred.capability_scheme.premises.iter().any(|p| matches!(
                p, CapabilityPremise::Within { upper, .. } if upper.of_causes
            )));
            return;
        }
        assert!(inferred.capability_scheme.is_empty());

        let written = crate::ccl::chl_print::chl_type(&Type::Poly(Rc::clone(&inferred)));
        assert_eq!(
            written,
            "forall (E <: Effect, E1 <: Effect) ((Int => Int causes E), \
             (Int => Int causes E1)) => Int causes E, E1"
        );
        let Type::Poly(parsed) = crate::ccl::lower::test_helpers::lower_type(&written) else {
            panic!("expected a polymorphic annotation");
        };
        assert_eq!(inferred.params.len(), 2);
        assert_eq!(parsed.params.len(), inferred.params.len());
        let renames: HashMap<_, _> = parsed
            .params
            .iter()
            .zip(&inferred.params)
            .map(|(parsed, inferred)| (parsed.param.id, Rc::clone(&inferred.param)))
            .collect();
        fn rebind(ty: &mut Type, renames: &HashMap<TypeParamId, Rc<TypeParam>>) {
            if let Type::Fun { capabilities, .. } = ty {
                let clause = capabilities.clause().unwrap();
                *capabilities =
                    Capabilities::from_clause(crate::ccl::capabilities::CapabilityClause {
                        set: clause.set.map_items(|item| match item {
                            CapabilityRef::Param(p) => {
                                Capability::Param(crate::ccl::capabilities::ClauseParam {
                                    param: Rc::clone(&renames[&p.param.id]),
                                    ..p.clone()
                                })
                            }
                            item => item.owned(),
                        }),
                        ..clause.clone()
                    });
            }
            ty.walk_children_mut(|child| rebind(child, renames));
        }
        let mut parsed = parsed.as_ref().clone();
        for p in &mut parsed.params {
            p.param = Rc::clone(&renames[&p.param.id]);
        }
        rebind(&mut parsed.body, &renames);
        assert_eq!(&parsed, inferred.as_ref());
    }

    #[rstest::rstest]
    #[case::collection(false, None)]
    #[case::compute(true, None)]
    #[case::effect(true, Some(Effect::AffectWorld))]
    fn inferred_type_round_trips_through_a_written_annotation(
        #[case] computes: bool,
        #[case] effect: Option<Effect>,
    ) {
        use crate::ccl::capabilities::{Capabilities, CapabilitySet};

        fn rebind(ty: &mut Type, from: TypeParamId, to: &Rc<TypeParam>) {
            match ty {
                Type::Param(p) if p.id == from => *p = Rc::clone(to),
                _ => ty.walk_children_mut(|child| rebind(child, from, to)),
            }
        }

        let solver = &mut Solver::new();
        let element = Type::Infer(InferVar::fresh(solver, 1));
        let function = if computes {
            Type::fun(element.clone(), element).with_capabilities(Capabilities::known(
                CapabilitySet {
                    causes: effect.into_iter().collect(),
                    ..Default::default()
                },
            ))
        } else {
            Type::full_map_of(solver, element.clone(), element)
        };
        let scheme = PolyScheme::poly(0, function).generalize(solver);
        let inferred = scheme.polymorphic;
        assert!(inferred.function_kinds.is_empty());
        let [original] = inferred.params.as_slice() else {
            panic!("the function has one type parameter");
        };

        let written = crate::ccl::chl_print::chl_type(&Type::Poly(Rc::clone(&inferred)));
        let Type::Poly(parsed) = crate::ccl::lower::test_helpers::lower_type(&written) else {
            panic!("the function prints as a polymorphic annotation");
        };
        let [parameter] = parsed.params.as_slice() else {
            panic!("the annotation declares one type parameter");
        };
        let mut parsed = parsed.map_types(|ty| {
            let mut ty = ty.clone();
            rebind(&mut ty, parameter.param.id, &original.param);
            ty
        });
        parsed.params[0].param = Rc::clone(&original.param);
        assert!(crate::ccl::ty::alpha_eq(&parsed.body, &inferred.body));
        parsed.body = inferred.body.clone();
        assert_eq!(&parsed, inferred.as_ref());
    }

    #[test]
    fn two_parameters_that_share_a_kind_keep_that_kind() {
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let kind = FunKindVar::fresh(solver, 1, &scope);
        let left = Type::Infer(InferVar::fresh_over(solver, 1, &scope, Rc::clone(&kind)));
        let right = Type::Infer(InferVar::fresh_over(solver, 1, &scope, kind));
        let scheme = PolyScheme::poly(0, Type::fun(left, right)).generalize(solver);
        let kinds = &scheme.polymorphic.function_kinds;
        let [declaration] = kinds.parameters.as_slice() else {
            panic!("the shared kind has one declaration");
        };
        assert_eq!(kinds.bindings.len(), 2);
        assert!(
            kinds
                .bindings
                .iter()
                .all(|b| Rc::ptr_eq(&b.kind, declaration))
        );
    }

    #[test]
    fn a_type_parameters_kind_is_a_fresh_declared_parameter() {
        use crate::ccl::ty::{FunKind, KindPin};
        let solver = &mut Solver::new();
        let original = InferVar::fresh(solver, 1);
        original.fun_kind().stamp_data(solver);
        let scheme = PolyScheme::poly(0, Type::Infer(Rc::clone(&original))).generalize(solver);
        let [formal] = scheme.polymorphic.function_kinds.parameters.as_slice() else {
            panic!("one kind parameter")
        };
        assert!(formal.home().is_none());
        assert_ne!(formal.uid, original.fun_kind().uid);
        assert_eq!(formal.quantified_pin(), KindPin::Data);
        let at_use = |solver: &mut Solver| {
            let instance = scheme.instantiate_with_params(
                solver,
                0,
                &Telescope::empty(),
                crate::ccl::provenance::NodeId::fresh().into(),
                &[],
                Default::default(),
            );
            instance.function_kinds.emit(solver);
            let Type::Infer(v) = instance.ty else {
                panic!("type parameter")
            };
            Rc::clone(v.fun_kind())
        };
        let a = at_use(solver);
        let b = at_use(solver);
        assert_ne!(a.uid, b.uid);
        assert_eq!(a.resolved_in(solver), KindPin::Data);
        a.record(solver, FunKind::Data(None), true);
        assert_eq!(a.resolved_in(solver), KindPin::Plain);
        assert_eq!(b.resolved_in(solver), KindPin::Data);
        assert_eq!(original.fun_kind().resolved_in(solver), KindPin::Data);
    }

    #[test]
    fn a_generalized_type_parameter_declares_its_witness_scope() {
        use crate::ccl::infer_var::WitnessScope;
        let solver = &mut Solver::new();
        let var = InferVar::fresh(solver, 1);
        let k = FunKindVar::fresh(solver, 1, &Telescope::empty());
        let original = k.binder_id_at(solver, 0);
        var.place_under(solver, WitnessScope::Kind(Rc::clone(&k)));
        let scheme = PolyScheme::poly(0, Type::Infer(var)).generalize(solver);
        let at_use = |solver: &mut Solver| {
            let instance = scheme.instantiate_with_params(
                solver,
                0,
                &Telescope::empty(),
                crate::ccl::provenance::NodeId::fresh().into(),
                &[],
                Default::default(),
            );
            let Type::Infer(v) = instance.ty else {
                panic!("parameter");
            };
            let [WitnessScope::Kind(scope)] = v.witness_scopes(solver) else {
                panic!("one witness scope");
            };
            let scope = Rc::clone(scope);
            let name = scope.binder_id_at(solver, 0);
            assert!(v.may_name_witness(solver, &name));
            assert!(!v.may_name_witness(solver, &original));
            name
        };
        assert_ne!(at_use(solver), at_use(solver));
    }

    #[test]
    fn a_scheme_shares_the_witness_scope_of_a_captured_proxy() {
        use crate::ccl::infer_var::WitnessScope;
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let owner = FunKindVar::fresh(solver, 1, &scope);
        let first = owner.binder_id_at(solver, 0);
        let proxy = FunKindVar::proxy(solver, 0, &owner);
        let captured = InferVar::fresh(solver, 0);
        captured.place_under(solver, WitnessScope::Kind(proxy));
        let local = InferVar::fresh(solver, 1);
        local.place_under(solver, WitnessScope::Kind(Rc::clone(&owner)));
        let body = Type::Tuple(vec![Type::Infer(local), Type::Infer(captured)]);
        let scheme = PolyScheme::poly(0, body).generalize(solver);
        let second = owner.binder_id_at(solver, 1);

        let at_use = |solver: &mut Solver| {
            let instance = scheme.instantiate_with_params(
                solver,
                0,
                &scope,
                crate::ccl::provenance::NodeId::fresh().into(),
                &[],
                Default::default(),
            );
            let Type::Tuple(parts) = instance.ty else {
                panic!("a pair of types");
            };
            let Type::Infer(local) = &parts[0] else {
                panic!("an instantiated type parameter");
            };
            let [WitnessScope::Kind(kind)] = local.witness_scopes(solver) else {
                panic!("one witness scope");
            };
            let kind = Rc::clone(kind);
            assert_eq!(kind.binder_id_at(solver, 0), first);
            assert_eq!(kind.binder_id_at(solver, 1), second);
            kind
        };
        assert_ne!(at_use(solver).uid, at_use(solver).uid);
    }

    #[test]
    fn a_membership_becomes_a_premise_not_a_copied_bound() {
        let solver = &mut Solver::new();
        let var = InferVar::fresh(solver, 1);
        let kind = crate::ccl::ty::TypeKind::UIntRanges;
        var.bounds_mut(solver).type_kinds.push(kind.clone());
        let scheme = PolyScheme::poly(0, Type::Infer(var)).generalize(solver);
        assert_eq!(scheme.polymorphic.memberships.len(), 1);
        let instance = scheme.instantiate_with_params(
            solver,
            0,
            &Telescope::empty(),
            crate::ccl::provenance::NodeId::fresh().into(),
            &[],
            Default::default(),
        );
        let [membership] = instance.memberships.as_slice() else {
            panic!("one membership")
        };
        let Type::Infer(v) = &instance.ty else {
            panic!("inference variable")
        };
        assert!(v.bounds(solver).type_kinds.is_empty());
        super::super::constrain::constrain_membership(
            solver,
            &membership.ty,
            &membership.kind,
            &mut ConstrainCache::new(),
            &super::super::constrain::SkipSmtScope,
        )
        .unwrap();
        assert_eq!(v.bounds(solver).type_kinds, [kind]);
    }

    #[test]
    fn a_scoped_subtype_premise_declares_one_scope_for_both_endpoints() {
        let solver = &mut Solver::new();
        let k = Name::fresh("index");
        let domain = Type::UIntRange(3);
        let scope = Telescope::empty().extended(k.clone());
        solver.binder_domains.insert(k.clone(), domain.clone());
        let v = Type::Infer(InferVar::fresh_in(solver, 1, &scope));
        let int = Type::Base(BaseType::Int);
        constrain_subtype(solver, &int, &v, &mut ConstrainCache::new()).unwrap();
        let family = Type::family(solver, vec![(k.clone(), domain.clone())], v);
        let scheme = PolyScheme::poly(0, family).generalize(solver);
        let [param] = scheme.polymorphic.params.as_slice() else {
            panic!("one family parameter")
        };
        assert_eq!(
            param.kind.family_domains(),
            Some(std::slice::from_ref(&domain))
        );
        let [premise] = scheme.polymorphic.subtypes.as_slice() else {
            panic!("one premise")
        };
        let comparison = premise.context.as_ref().expect("pointwise relation");
        assert_eq!(comparison.binders, [(k, domain)]);
        assert!(comparison.lower.is_id() && comparison.upper.is_id());
        assert!(matches!(premise.lower, Type::Base(BaseType::Int)));
        assert!(matches!(premise.upper, Type::FamilyApp(_)));
    }

    #[test]
    fn subtype_premises_replay_distinct_witness_discharges() {
        use crate::ccl::infer::solver::constrain::{SkipSmtScope, constrain_subtype_premise};
        use crate::ccl::ty::{TypeKind, Witness};

        let solver = &mut Solver::new();
        let v = InferVar::fresh(solver, 1);
        let candidates = [Type::UIntRange(3), Type::UIntRange(7)];
        let witness = *Witness::mint(TypeKind::Enumerated(candidates.to_vec())).id();
        for candidate in &candidates {
            v.bounds_mut(solver).lower_mut().push(Bound {
                origin: None,
                self_subst: Subst::id(),
                ty: Type::WitnessRef(witness),
                ty_subst: Subst::discharge_witness(&witness, candidate),
                rendered: Default::default(),
            });
        }

        let scheme = PolyScheme::poly(0, Type::Infer(v)).generalize(solver);
        assert_eq!(scheme.polymorphic.subtypes.len(), 2);
        let instance = scheme.instantiate_with_params(
            solver,
            0,
            &Telescope::empty(),
            crate::ccl::provenance::NodeId::fresh().into(),
            &[],
            Default::default(),
        );
        for premise in &instance.bounds {
            constrain_subtype_premise(solver, premise, &mut ConstrainCache::new(), &SkipSmtScope)
                .unwrap();
        }
        let Type::Infer(actual) = &instance.ty else {
            panic!("the caller gets an inference variable");
        };
        let bounds = actual.bounds(solver);
        for candidate in &candidates {
            assert!(bounds.lower().iter().any(|bound| &bound.ty == candidate));
        }
    }

    #[test]
    fn mutual_subtyping_identifies_observable_parameters() {
        let solver = &mut Solver::new();
        let a = InferVar::fresh(solver, 1);
        let b = InferVar::fresh(solver, 1);
        edge(solver, &a, &b);
        edge(solver, &b, &a);
        let ty = Type::fun(Type::Infer(a), Type::Infer(b));
        let scheme = PolyScheme::poly(0, ty).generalize(solver);
        assert_eq!(scheme.polymorphic.params.len(), 1);
        assert!(scheme.polymorphic.subtypes.is_empty());
        let Type::Fun {
            domain, codomain, ..
        } = &scheme.polymorphic.body
        else {
            panic!("function")
        };
        assert_eq!(domain, codomain);
    }

    #[test]
    fn mutual_subtyping_identifies_parameters_generalized_at_one_boundary() {
        let solver = &mut Solver::new();
        let inner = InferVar::fresh(solver, 2);
        let outer = InferVar::fresh(solver, 1);
        // Cross-level edges live on the deeper variable.
        let bounds = inner.bounds_mut(solver);
        bounds
            .lower_mut()
            .push(Bound::conc(Type::Infer(Rc::clone(&outer))));
        bounds
            .upper_mut()
            .push(Bound::conc(Type::Infer(Rc::clone(&outer))));
        let ty = Type::fun(
            Type::Infer(Rc::clone(&outer)),
            Type::Infer(Rc::clone(&inner)),
        );
        let reduction = Reduction::of(solver, 0, [&ty]);
        assert_eq!(reduction.representative(&inner).uid, outer.uid);
        assert!(Reduction::of(solver, 1, [&ty]).is_empty());

        let poly = PolyScheme::poly(0, ty).generalize(solver).polymorphic;
        assert_eq!(poly.params.len(), 1);
        assert!(poly.subtypes.is_empty());
        let Type::Fun {
            domain, codomain, ..
        } = &poly.body
        else {
            panic!("expected a function")
        };
        assert_eq!(domain, codomain);
    }

    #[test]
    fn equal_trait_premises_share_their_proof_reference() {
        use crate::ccl::expr::CallObligation;
        use crate::ccl::infer::solver::traits::{InstanceTable, StdTrait, TraitObligation};
        use crate::ccl::{BinOpKind, CompareKind, Expr, Refinement};
        let solver = &mut Solver::new();
        let v = Type::Infer(InferVar::fresh(solver, 1));
        let trait_ = InstanceTable::std().std_trait(StdTrait::Equatable);
        let bool_ty = Type::Base(BaseType::Bool);
        let mut make = |name: &str| {
            let mut call = Expr::binop(
                Expr::var(Name::raw(name)).with_ty(v.clone()),
                BinOpKind::Compare(CompareKind::Equals),
                Expr::var(Name::raw("y")).with_ty(v.clone()),
            )
            .with_ty(bool_ty.clone());
            let node = call.node_id();
            let obligation = TraitObligation::new(
                trait_.clone(),
                Vec::new(),
                node,
                crate::ccl::infer_var::Origin::Node(node),
            );
            obligation.watch(solver, &v, 0);
            obligation.watch(solver, &v, 1);
            *call.node.call_obligation_mut().unwrap() = CallObligation::placed(obligation);
            Type::refined_one(bool_ty.clone(), Refinement::born(HeldTerm::new(call)))
        };
        let body = Type::Tuple(vec![make("a"), make("b")]);
        let scheme = PolyScheme::poly(0, body).generalize(solver);
        assert_eq!(scheme.polymorphic.requires.len(), 1);
        let Type::Tuple(parts) = &scheme.polymorphic.body else {
            panic!("tuple")
        };
        for part in parts {
            let [refinement] = part.refinements() else {
                panic!("predicate")
            };
            assert!(matches!(
                refinement.predicate.node.call_obligation(),
                Some(CallObligation::Premise(0))
            ));
        }
    }

    #[rstest::rstest]
    #[case::shared_kind(true)]
    #[case::related_kinds(false)]
    fn an_internal_chain_is_eliminated_before_instantiation(#[case] shared_kind: bool) {
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let kind = FunKindVar::fresh(solver, 1, &scope);
        let vars: Vec<_> = (0..40)
            .map(|_| {
                if shared_kind {
                    InferVar::fresh_over(solver, 1, &scope, Rc::clone(&kind))
                } else {
                    InferVar::fresh(solver, 1)
                }
            })
            .collect();
        for pair in vars.windows(2) {
            edge(solver, &pair[0], &pair[1]);
        }
        let a = &vars[0];
        let b = vars.last().unwrap();
        let ty = Type::fun(Type::Infer(Rc::clone(a)), Type::Infer(Rc::clone(b)));
        let reduction = Reduction::of(solver, 0, [&ty]);
        assert_eq!(reduction.representatives.len(), vars.len() - 2);
        assert!(reduction.bounds.values().all(|b| b.lower().len() <= 1
            && b.upper().len() <= 1
            && b.incoming_variables().len() <= 1));
        let scheme = PolyScheme::poly(0, ty).generalize(solver);
        let parameter_count = if shared_kind { 1 } else { 2 };
        assert_eq!(scheme.polymorphic.params.len(), parameter_count);
        assert_eq!(
            scheme.polymorphic.subtypes.len(),
            if shared_kind { 0 } else { 1 }
        );
        assert_eq!(
            scheme.polymorphic.function_kinds.parameters.len(),
            if shared_kind { 0 } else { 2 }
        );
        let kinds = &scheme.polymorphic.function_kinds;
        assert!(kinds.bounds.is_empty());
        assert_eq!(kinds.subtype_bounds.len(), if shared_kind { 0 } else { 2 });
        let at_use = |solver: &mut Solver| {
            let instance = scheme.instantiate_with_params(
                solver,
                0,
                &scope,
                crate::ccl::provenance::NodeId::fresh().into(),
                &[],
                Default::default(),
            );
            for relation in &instance.bounds {
                constrain_subtype(
                    solver,
                    &relation.lower,
                    &relation.upper,
                    &mut ConstrainCache::new(),
                )
                .unwrap();
            }
            instance.ty
        };
        let before = solver.infer_vars().len();
        let Type::Fun {
            domain, codomain, ..
        } = at_use(solver)
        else {
            panic!("function")
        };
        assert_eq!(solver.infer_vars().len() - before, parameter_count);
        let int = Type::Base(BaseType::Int);
        let text = Type::Base(BaseType::String);
        let constrain = |solver: &mut Solver, lhs, rhs| {
            constrain_subtype(solver, lhs, rhs, &mut ConstrainCache::new())
        };
        constrain(solver, &int, &domain).unwrap();
        constrain(solver, &codomain, &int).unwrap();
        assert!(constrain(solver, &codomain, &text).is_err());
        let Type::Fun {
            domain, codomain, ..
        } = at_use(solver)
        else {
            panic!("another function")
        };
        constrain(solver, &text, &domain).unwrap();
        constrain(solver, &codomain, &text).unwrap();
    }

    #[test]
    fn observations_keep_variables_and_scoped_edges_keep_their_substitutions() {
        let solver = &mut Solver::new();
        let from = Name::fresh("from");
        let to = Name::fresh("to");
        let scope = Telescope::empty().extended(from.clone());
        let a = InferVar::fresh_in(solver, 1, &scope);
        let b = InferVar::fresh_in(solver, 1, &scope);
        let c = InferVar::fresh_in(solver, 1, &Telescope::empty().extended(to.clone()));
        edge(solver, &a, &b);
        let observed = Type::Tuple(
            [&a, &b, &c]
                .into_iter()
                .map(|v| Type::Infer(Rc::clone(v)))
                .collect(),
        );
        assert!(Reduction::of(solver, 0, [&observed]).is_empty());
        // The plain lower witnesses b. Its scoped upper is a relation on that
        // witness, not an observation of b outside its incident subtype bounds.
        let scoped = Bound::edge(
            solver,
            Subst::rename(&from, &to),
            Type::Infer(Rc::clone(&c)),
            Subst::id(),
        );
        b.bounds_mut(solver).upper_mut().push(scoped);
        let roots = Type::Tuple(vec![Type::Infer(Rc::clone(&a)), Type::Infer(Rc::clone(&c))]);
        let reduction = Reduction::of(solver, 0, [&roots]);
        assert_eq!(reduction.representative(&b).uid, a.uid);
        assert!(reduction.bounds(&a).unwrap().upper().iter().any(|b| {
            b.variable().is_some_and(|v| v.uid == c.uid) && b.self_subst.renamed(&from) == Some(&to)
        }));
    }
    #[test]
    fn an_internal_variable_can_take_a_witness_in_an_outer_scope() {
        let solver = &mut Solver::new();
        let outer = Telescope::empty();
        let inner = outer.extended(Name::fresh("local"));
        let kind = FunKindVar::fresh(solver, 1, &outer);
        let a = InferVar::fresh_over(solver, 1, &outer, Rc::clone(&kind));
        let b = InferVar::fresh_over(solver, 1, &inner, Rc::clone(&kind));
        let c = InferVar::fresh_over(solver, 1, &outer, kind);
        let lower = Bound::conc(Type::Infer(Rc::clone(&a)));
        b.bounds_mut(solver).lower_mut().push(lower);
        let upper = Bound::conc(Type::Infer(Rc::clone(&c)));
        b.bounds_mut(solver).upper_mut().push(upper);
        let output = Bound::conc(Type::Infer(Rc::clone(&b)));
        c.bounds_mut(solver).lower_mut().push(output);
        let roots = Type::fun(Type::Infer(Rc::clone(&a)), Type::Infer(Rc::clone(&c)));
        let reduction = Reduction::of(solver, 0, [&roots]);
        assert_eq!(reduction.representative(&b).uid, a.uid);
        assert!(
            reduction
                .bounds(&c)
                .unwrap()
                .lower()
                .iter()
                .any(|bound| { bound.variable().is_some_and(|v| v.uid == a.uid) })
        );
    }

    #[test]
    fn a_family_index_type_can_observe_a_suspension() {
        use crate::ccl::{Expr, Lit};

        let solver = &mut Solver::new();
        let outside = Telescope::empty();
        let local = Name::fresh("local");
        let index = Name::fresh("index");
        let kind = FunKindVar::fresh(solver, 1, &outside);
        let source = InferVar::fresh_over(solver, 1, &outside, Rc::clone(&kind));
        let internal = InferVar::fresh_over(solver, 1, &outside.extended(local.clone()), kind);
        let family = InferVar::fresh_in(solver, 1, &outside.extended(index.clone()));
        edge(solver, &source, &internal);

        let int = Type::Base(BaseType::Int);
        let discharge = Subst::discharge(&local, Expr::lit(Lit::Int(0)).with_ty(int.clone()));
        let suspended = discharge.apply_type_in(solver, &Type::Infer(Rc::clone(&internal)));
        assert_eq!(internal.suspensions(solver).len(), 1);

        let roots = Type::Tuple(vec![Type::Infer(source), Type::Infer(family)]);
        solver.binder_domains.insert(index.clone(), int);
        assert!(Reduction::of(solver, 0, [&roots]).contains(&internal));

        solver.binder_domains.insert(index, suspended);
        assert!(!Reduction::of(solver, 0, [&roots]).contains(&internal));
    }

    #[rstest::rstest]
    #[case::unused(false, false)]
    #[case::read_by_a_refinement(true, false)]
    #[case::read_by_an_index_domain(false, true)]
    fn a_transparent_let_indexes_a_family_only_when_read(
        #[case] read_by_refinement: bool,
        #[case] read_by_index: bool,
    ) {
        use crate::ccl::{Expr, Lit, Refinement};

        let solver = &mut Solver::new();
        let local = Name::fresh("local");
        let scope = Telescope::empty();
        let inside = scope.extended(local.clone());
        let family = InferVar::fresh_in(solver, 1, &inside);
        let result = InferVar::fresh_in(solver, 1, &scope);
        let boolean = Type::Base(BaseType::Bool);
        solver.binder_domains.insert(local.clone(), boolean.clone());
        let initializer = Expr::var(Name::fresh("initialize"))
            .with_ty(Type::fun(boolean.clone(), boolean.clone()));
        let value = HeldTerm::new(
            Expr::apply(
                Expr::lit(Lit::Bool(true)).with_ty(boolean.clone()),
                initializer,
            )
            .with_ty(boolean.clone()),
        );
        let exit = Subst::let_exit(&local, value);
        assert!(exit.has_lets());
        let bound = Bound::with_subst(solver, Type::Infer(Rc::clone(&family)), exit);
        result.bounds_mut(solver).lower_mut().push(bound);
        let mut roots = vec![Type::Infer(family), Type::Infer(result)];
        let predicate = HeldTerm::new(Expr::var(local.clone()).with_ty(boolean.clone()));
        let refined = Type::refined_one(boolean, Refinement::born(predicate));
        if read_by_refinement {
            roots.push(refined.clone());
        }
        if read_by_index {
            let index = Name::fresh("index");
            solver.binder_domains.insert(index.clone(), refined);
            let through_index = InferVar::fresh_in(solver, 1, &inside.extended(index));
            roots.push(Type::Infer(through_index));
        }
        let scheme = PolyScheme::poly(0, Type::Tuple(roots)).generalize(solver);
        let indexed = scheme
            .polymorphic
            .function_kinds
            .bindings
            .iter()
            .any(|binding| binding.indices.contains(&local));
        assert_eq!(indexed, read_by_refinement || read_by_index);
    }

    #[test]
    fn a_family_at_an_argument_can_witness_an_internal_variable() {
        use crate::ccl::{Expr, Lit};

        let solver = &mut Solver::new();
        let outside = Telescope::empty();
        let x = Name::fresh("x");
        let inside = outside.extended(x.clone());
        let kind = FunKindVar::fresh(solver, 1, &outside);
        let family = InferVar::fresh_over(solver, 1, &inside, kind.clone());
        let private = InferVar::fresh_over(solver, 1, &outside, kind.clone());
        let result = InferVar::fresh_over(solver, 1, &outside, kind);
        let int = Type::Base(BaseType::Int);
        solver.binder_domains.insert(x.clone(), int.clone());
        let argument = Subst::discharge(&x, Expr::lit(Lit::Int(7)).with_ty(int.clone()));
        let lower = Bound::with_subst(solver, Type::Infer(family.clone()), argument.clone());
        private.bounds_mut(solver).lower_mut().push(lower);
        result
            .bounds_mut(solver)
            .lower_mut()
            .push(Bound::conc(Type::Infer(private.clone())));
        let roots = Type::Tuple(vec![
            Type::pi_in(solver, x, int, Type::Infer(family.clone())),
            Type::Infer(result.clone()),
        ]);
        let reduction = Reduction::of(solver, 0, [&roots]);
        let witness = &reduction.representatives[&private.uid];
        assert_eq!(witness.variable.uid, family.uid);
        assert_eq!(witness.into, argument);
        let bounds = reduction.bounds(&result).unwrap();
        assert!(bounds.lower().iter().any(|bound| {
            bound.variable().is_some_and(|v| v.uid == family.uid) && bound.ty_subst == argument
        }));
        let poly = PolyScheme::poly(0, roots).generalize(solver).polymorphic;
        assert_eq!(poly.params.len(), 2);
        assert_eq!(poly.subtypes.len(), 1);
    }

    #[rstest::rstest]
    #[case::same_argument(7, true)]
    #[case::different_argument(8, false)]
    fn an_instantiated_bound_can_prove_an_internal_variables_witness(
        #[case] other_key: i64,
        #[case] eliminates: bool,
    ) {
        use crate::ccl::{Expr, Lit};

        let solver = &mut Solver::new();
        let key = Name::fresh("key");
        let outside = Telescope::empty();
        let inside = outside.extended(key.clone());
        let int = Type::Base(BaseType::Int);
        solver.binder_domains.insert(key.clone(), int.clone());
        let kind = FunKindVar::fresh(solver, 1, &outside);
        let family = InferVar::fresh_over(solver, 1, &inside, Rc::clone(&kind));
        let below = InferVar::fresh_over(solver, 1, &inside, Rc::clone(&kind));
        let witness = InferVar::fresh_over(solver, 1, &outside, Rc::clone(&kind));
        let relay = InferVar::fresh_over(solver, 1, &outside, Rc::clone(&kind));
        let output = InferVar::fresh_over(solver, 1, &outside, kind);
        let argument = |n| Subst::discharge(&key, Expr::lit(Lit::Int(n)).with_ty(int.clone()));

        below
            .bounds_mut(solver)
            .upper_mut()
            .push(Bound::conc(Type::Infer(Rc::clone(&family))));
        let instance =
            Bound::with_subst(solver, Type::Infer(Rc::clone(&family)), argument(other_key));
        witness.bounds_mut(solver).lower_mut().push(instance);
        let lower = Bound::with_subst(solver, Type::Infer(Rc::clone(&below)), argument(7));
        relay
            .bounds_mut(solver)
            .lower_mut()
            .extend([lower, Bound::conc(Type::Infer(Rc::clone(&witness)))]);
        output
            .bounds_mut(solver)
            .lower_mut()
            .push(Bound::conc(Type::Infer(Rc::clone(&relay))));
        let functions = Type::Tuple(vec![Type::Infer(below), Type::Infer(family)]);
        let roots = Type::Tuple(vec![
            Type::pi_in(solver, key, int, functions),
            Type::Infer(Rc::clone(&witness)),
            Type::Infer(output),
        ]);
        let reduction = Reduction::of(solver, 0, [&roots]);
        assert_eq!(
            reduction.representative(&relay).uid == witness.uid,
            eliminates
        );
    }

    #[test]
    fn a_structural_bound_can_follow_a_variable_witness_through_a_key() {
        use crate::ccl::{Expr, Lit};

        let solver = &mut Solver::new();
        let key = Name::fresh("key");
        let outside = Telescope::empty();
        let inside = outside.extended(key.clone());
        let int = Type::Base(BaseType::Int);
        solver.binder_domains.insert(key.clone(), int.clone());
        let kind = FunKindVar::fresh(solver, 1, &outside);
        let family = InferVar::fresh_over(solver, 1, &inside, Rc::clone(&kind));
        let lookup = InferVar::fresh_over(solver, 1, &inside, Rc::clone(&kind));
        let witness = InferVar::fresh_over(solver, 1, &outside, Rc::clone(&kind));
        let relay = InferVar::fresh_over(solver, 1, &outside, Rc::clone(&kind));
        let output = InferVar::fresh_over(solver, 1, &outside, kind);

        family
            .bounds_mut(solver)
            .lower_mut()
            .push(Bound::conc(int.clone()));
        lookup
            .bounds_mut(solver)
            .lower_mut()
            .push(Bound::conc(Type::Infer(Rc::clone(&family))));
        let at = Subst::discharge(&key, Expr::lit(Lit::Int(7)).with_ty(int.clone()));
        let lookup_at_key = Bound::with_subst(solver, Type::Infer(Rc::clone(&lookup)), at.clone());
        witness.bounds_mut(solver).lower_mut().push(lookup_at_key);
        let family_at_key = Bound::with_subst(solver, Type::Infer(Rc::clone(&family)), at);
        relay.bounds_mut(solver).lower_mut().extend([
            family_at_key,
            Bound::conc(Type::Infer(Rc::clone(&witness))),
            Bound::conc(int.clone()),
        ]);
        output
            .bounds_mut(solver)
            .lower_mut()
            .push(Bound::conc(Type::Infer(Rc::clone(&relay))));
        let roots = Type::Tuple(vec![
            Type::pi_in(
                solver,
                key,
                int,
                Type::Tuple(vec![Type::Infer(family), Type::Infer(lookup)]),
            ),
            Type::Infer(Rc::clone(&witness)),
            Type::Infer(output),
        ]);

        let reduction = Reduction::of(solver, 0, [&roots]);
        assert_eq!(reduction.representative(&relay).uid, witness.uid);

        relay
            .bounds_mut(solver)
            .lower_mut()
            .push(Bound::conc(Type::Base(BaseType::String)));
        let reduction = Reduction::of(solver, 0, [&roots]);
        assert_ne!(reduction.representative(&relay).uid, witness.uid);
    }

    #[test]
    fn a_renamed_family_equality_keeps_the_other_subtype_premises() {
        let solver = &mut Solver::new();
        let x = Name::fresh("x");
        let y = Name::fresh("y");
        let z = Name::fresh("z");
        let int = Type::Base(BaseType::Int);
        solver.binder_domains.insert(x.clone(), int.clone());
        solver.binder_domains.insert(y.clone(), int.clone());
        let family = InferVar::fresh_in(solver, 1, &Telescope::empty().extended(x.clone()));
        let rename = Subst::rename(&x, &y);
        let family_ty = Type::Infer(Rc::clone(&family));
        let view = rename.apply_type_in(solver, &family_ty);
        let Type::Infer(alias) = &view else {
            panic!("a renamed inference variable must record its bounds");
        };
        let result = InferVar::fresh(solver, 1);
        let result_ty = Type::Infer(Rc::clone(&result));
        alias
            .bounds_mut(solver)
            .upper_mut()
            .push(Bound::conc(result_ty.clone()));
        // Another reading of the alias is cached. It still uses the original family.
        let _ = Subst::rename(&y, &z).apply_type_in(solver, &view);
        assert!(!alias.suspensions(solver).is_empty());

        let ty = Type::Tuple(vec![
            Type::pi_in(solver, x, int.clone(), family_ty),
            Type::pi_in(solver, y.clone(), int, view.clone()),
            result_ty,
        ]);
        let reduction = Reduction::of(solver, 0, [&ty]);
        assert_eq!(reduction.representative(alias).uid, family.uid);
        let [upper] = reduction.bounds(&family).unwrap().upper().as_slice() else {
            panic!("the upper bound survives the equality");
        };
        assert_eq!(upper.variable().unwrap().uid, result.uid);
        assert_eq!(upper.self_subst, rename);

        let poly = PolyScheme::poly(0, ty).generalize(solver).polymorphic;
        assert_eq!(poly.params.len(), 2);
        assert_eq!(poly.subtypes.len(), 1);
        let Type::Tuple(types) = &poly.body else {
            panic!("expected the two functions and their common upper bound")
        };
        let Some(Type::FamilyApp(first)) = types[0].codomain() else {
            panic!("the first codomain applies the family");
        };
        let Some(Type::FamilyApp(second)) = types[1].codomain() else {
            panic!("the second codomain applies the family");
        };
        assert_eq!(first.param.id, second.param.id);
    }

    #[rstest::rstest]
    #[case(1)]
    #[case(2)]
    fn a_cycle_of_renamed_families_has_one_parameter_per_kind(#[case] kind_count: usize) {
        let solver = &mut Solver::new();
        let int = Type::Base(BaseType::Int);
        let scope = Telescope::empty();
        let kinds: Vec<_> = (0..kind_count)
            .map(|_| FunKindVar::fresh(solver, 1, &scope))
            .collect();
        let indices = [Name::fresh("x"), Name::fresh("y"), Name::fresh("z")];
        let families = std::array::from_fn::<_, 3, _>(|i| {
            let name = &indices[i];
            solver.binder_domains.insert(name.clone(), int.clone());
            InferVar::fresh_over(
                solver,
                1,
                &scope.clone().extended(name.clone()),
                Rc::clone(&kinds[i % kind_count]),
            )
        });
        for (lower, upper) in [(0, 1), (1, 2), (2, 0)] {
            let bound = Bound::with_subst(
                solver,
                Type::Infer(families[lower].clone()),
                Subst::rename(&indices[lower], &indices[upper]),
            );
            families[upper].bounds_mut(solver).lower_mut().push(bound);
        }
        let roots = Type::Tuple(
            indices
                .into_iter()
                .zip(families)
                .map(|(name, family)| Type::pi_in(solver, name, int.clone(), Type::Infer(family)))
                .collect(),
        );
        let poly = PolyScheme::poly(0, roots).generalize(solver).polymorphic;
        let Type::Tuple(functions) = &poly.body else {
            panic!("expected three functions");
        };
        let parameters: Vec<_> = functions
            .iter()
            .map(|function| match function.codomain() {
                Some(Type::FamilyApp(family)) => family.param.id,
                _ => panic!("expected a family application"),
            })
            .collect();
        assert_eq!(parameters[0], parameters[2]);
        assert_eq!(parameters[0] == parameters[1], kind_count == 1);
        assert_eq!(poly.params.len(), kind_count);
        assert_eq!(poly.function_kinds.bindings.len(), kind_count);
        assert_eq!(poly.subtypes.len(), if kind_count == 1 { 0 } else { 2 });
    }

    #[rstest::rstest]
    #[case::scalar(Type::UIntRange(3), false)]
    #[case::scalar_with_kind(Type::UIntRange(3), true)]
    #[case::product_with_kind(Type::Tuple(vec![Type::Base(BaseType::Int), Type::Base(BaseType::Bool)]), true)]
    fn a_family_fixed_by_a_closed_type_keeps_only_independent_kind_constraints(
        #[case] target: Type,
        #[case] reads_kind: bool,
    ) {
        use crate::ccl::ty::FunKind;
        let solver = &mut Solver::new();
        let index = Name::fresh("index");
        let domain = Type::Base(BaseType::Int);
        solver.binder_domains.insert(index.clone(), domain.clone());
        let scope = Telescope::empty();
        let kind = FunKindVar::fresh(solver, 1, &scope);
        let family =
            InferVar::fresh_over(solver, 1, &scope.extended(index.clone()), Rc::clone(&kind));
        family
            .bounds_mut(solver)
            .lower_mut()
            .push(Bound::conc(target.clone()));
        family
            .bounds_mut(solver)
            .upper_mut()
            .push(Bound::conc(target.clone()));
        let mut types = vec![Type::pi_in(
            solver,
            index,
            domain.clone(),
            Type::Infer(family),
        )];
        if reads_kind {
            types.push(Type::fun_binding(
                crate::ccl::FunBinder::None,
                domain.clone(),
                domain,
                FunKind::Var(kind),
            ));
        }
        let poly = PolyScheme::poly(0, Type::Tuple(types))
            .generalize(solver)
            .polymorphic;
        assert!(poly.params.is_empty());
        assert!(poly.subtypes.is_empty());
        let Type::Tuple(functions) = &poly.body else {
            panic!("expected the functions");
        };
        assert_eq!(functions[0].codomain(), Some(target));
        assert!(poly.function_kinds.bindings.is_empty());
        assert_eq!(
            poly.function_kinds.parameters.len(),
            usize::from(reads_kind)
        );
    }

    #[test]
    fn a_family_can_take_a_closed_type_under_an_unused_witness_scope() {
        use crate::ccl::infer_var::WitnessScope;
        use crate::ccl::ty::{FunKind, TypeKind, Witness};

        let solver = &mut Solver::new();
        let witness = Witness::mint(TypeKind::Enumerated(vec![Type::UIntRange(3)]));
        let family = InferVar::fresh(solver, 1);
        family.place_under(solver, WitnessScope::Binders(vec![*witness.id()]));
        let element = Type::Base(BaseType::Int);
        family
            .bounds_mut(solver)
            .lower_mut()
            .push(Bound::conc(element.clone()));
        family
            .bounds_mut(solver)
            .upper_mut()
            .push(Bound::conc(element.clone()));
        let collection = |ty| {
            Type::fun_binding(
                crate::ccl::FunBinder::None,
                Type::WitnessRef(*witness.id()),
                ty,
                FunKind::Data(Some(vec![witness.clone()].into())),
            )
        };
        let poly = PolyScheme::poly(0, Type::Tuple(vec![collection(Type::Infer(family))]))
            .generalize(solver)
            .polymorphic;
        assert!(poly.params.is_empty());
        assert!(poly.subtypes.is_empty());
        assert_eq!(poly.body, Type::Tuple(vec![collection(element)]));
    }

    #[test]
    fn a_family_has_one_index_for_a_reentered_binder() {
        let solver = &mut Solver::new();
        let index = Name::fresh("index");
        let domain = Type::UIntRange(3);
        solver.binder_domains.insert(index.clone(), domain.clone());
        let telescope = Telescope::empty().extended(index.clone()).extended(index);
        let family = Type::Infer(InferVar::fresh_in(solver, 1, &telescope));
        let scheme = PolyScheme::poly(0, Type::Tuple(vec![family])).generalize(solver);
        let poly = &scheme.polymorphic;
        let [parameter] = &poly.params[..] else {
            panic!("expected one type family");
        };
        assert_eq!(
            parameter.kind.family_domains(),
            Some(std::slice::from_ref(&domain))
        );
        let Type::Tuple(parts) = &poly.body else {
            panic!("expected the tuple signature");
        };
        let [Type::FamilyApp(app)] = &parts[..] else {
            panic!("expected one family application");
        };
        assert_eq!(app.args.len(), 1);
        assert_eq!(app.param, parameter.param);
    }

    #[test]
    fn a_cycle_through_a_closed_type_eliminates_both_families() {
        let solver = &mut Solver::new();
        let index = Name::fresh("index");
        let domain = Type::Base(BaseType::Int);
        solver.binder_domains.insert(index.clone(), domain.clone());
        let scope = Telescope::empty().extended(index.clone());
        let first = InferVar::fresh_in(solver, 1, &scope);
        let second = InferVar::fresh_in(solver, 1, &scope);
        let target = Type::UIntRange(3);
        first
            .bounds_mut(solver)
            .lower_mut()
            .push(Bound::conc(target.clone()));
        second
            .bounds_mut(solver)
            .lower_mut()
            .push(Bound::conc(Type::Infer(first.clone())));
        second
            .bounds_mut(solver)
            .upper_mut()
            .push(Bound::conc(target.clone()));
        let body = Type::Tuple(vec![Type::pi_in(
            solver,
            index,
            domain,
            Type::Tuple(vec![Type::Infer(first), Type::Infer(second)]),
        )]);
        let scheme = PolyScheme::poly(0, body).generalize(solver);
        let poly = &scheme.polymorphic;
        assert!(poly.params.is_empty());
        assert!(poly.subtypes.is_empty());
        assert!(poly.function_kinds.is_empty());
        let instance = scheme.instantiate_with_params(
            solver,
            0,
            &Telescope::empty(),
            crate::ccl::provenance::NodeId::fresh().into(),
            &[],
            Default::default(),
        );
        let Type::Tuple(functions) = &instance.ty else {
            panic!("expected the enclosing tuple");
        };
        assert_eq!(
            functions[0].codomain(),
            Some(Type::Tuple(vec![target.clone(), target]))
        );
    }

    #[test]
    fn a_renamed_family_equality_checks_its_index_dependencies() {
        let solver = &mut Solver::new();
        let x = Name::fresh("x");
        let y = Name::fresh("y");
        solver
            .binder_domains
            .insert(x.clone(), Type::Base(BaseType::Int));
        solver
            .binder_domains
            .insert(y.clone(), Type::Base(BaseType::String));
        let family = Type::Infer(InferVar::fresh_in(
            solver,
            1,
            &Telescope::empty().extended(x.clone()),
        ));
        let view = Subst::rename(&x, &y).apply_type_in(solver, &family);
        assert!(Reduction::of(solver, 0, [&family, &view]).is_empty());

        solver.binder_domains.insert(x, view.clone());
        solver.binder_domains.insert(y, view.clone());
        assert!(Reduction::of(solver, 0, [&family, &view]).is_empty());
    }

    #[test]
    fn a_renamed_family_equality_reads_both_domain_bounds_throughout_the_scope() {
        use crate::ccl::{Expr, Lit};

        let solver = &mut Solver::new();
        let n = Name::fresh("n");
        let x = Name::fresh("x");
        let y = Name::fresh("y");
        let int = Type::Base(BaseType::Int);
        let scope = Telescope::empty().extended(n.clone());
        let domain = InferVar::fresh_in(solver, 1, &scope);
        let domain_ty = Type::Infer(Rc::clone(&domain));
        solver.binder_domains.insert(n.clone(), Type::UIntRange(7));
        solver.binder_domains.insert(x.clone(), int.clone());
        solver.binder_domains.insert(y.clone(), domain_ty.clone());

        let family = Type::Infer(InferVar::fresh_in(solver, 1, &scope.extended(x.clone())));
        let view = Subst::rename(&x, &y).apply_type_in(solver, &family);
        let Type::Infer(alias) = &view else {
            panic!("expected a renamed inference variable");
        };
        let roots = Type::Tuple(vec![
            Type::pi_in(solver, x, int.clone(), family),
            Type::pi_in(solver, y, domain_ty, view.clone()),
        ]);

        domain
            .bounds_mut(solver)
            .lower_mut()
            .push(Bound::conc(int.clone()));
        assert!(!Reduction::of(solver, 0, [&roots]).contains(alias));

        let at_zero = Bound::edge(
            solver,
            Subst::discharge(&n, Expr::lit(Lit::Int(0)).with_ty(Type::UIntRange(1))),
            int.clone(),
            Subst::id(),
        );
        domain.bounds_mut(solver).upper_mut().push(at_zero);
        assert!(!Reduction::of(solver, 0, [&roots]).contains(alias));

        let m = Name::fresh("m");
        solver.binder_domains.insert(m.clone(), Type::UIntRange(1));
        let renamed = Bound::edge(solver, Subst::rename(&n, &m), int.clone(), Subst::id());
        domain.bounds_mut(solver).upper_mut().push(renamed);
        assert!(!Reduction::of(solver, 0, [&roots]).contains(alias));

        domain.bounds_mut(solver).upper_mut().push(Bound::conc(int));
        assert!(Reduction::of(solver, 0, [&roots]).contains(alias));
        let poly = PolyScheme::poly(0, roots)
            .defined_in(&scope)
            .generalize(solver)
            .polymorphic;
        let Type::Tuple(functions) = &poly.body else {
            panic!("expected the two functions");
        };
        let (Some(Type::FamilyApp(first)), Some(Type::FamilyApp(second))) =
            (functions[0].codomain(), functions[1].codomain())
        else {
            panic!("expected family applications");
        };
        assert_eq!(first.param.id, second.param.id);
    }

    #[test]
    fn an_internal_variable_can_take_its_renamed_neighbor_as_witness() {
        let solver = &mut Solver::new();
        let x = Name::fresh("x");
        let y = Name::fresh("y");
        let sx = Telescope::empty().extended(x.clone());
        let sy = Telescope::empty().extended(y.clone());
        let a = InferVar::fresh_in(solver, 1, &sx);
        let b = InferVar::fresh_in(solver, 1, &sy);
        let c = InferVar::fresh_in(solver, 1, &sy);
        let forward = Subst::rename(&x, &y);
        let backward = Subst::rename(&y, &x);
        let lower = Bound::edge(
            solver,
            Subst::id(),
            Type::Infer(Rc::clone(&a)),
            forward.clone(),
        );
        b.bounds_mut(solver).lower_mut().push(lower);
        a.fun_kind().record_under(
            solver,
            crate::ccl::FunKind::Var(Rc::clone(b.fun_kind())),
            false,
            backward,
        );
        b.fun_kind().record_under(
            solver,
            crate::ccl::FunKind::Var(Rc::clone(a.fun_kind())),
            true,
            forward.clone(),
        );
        edge(solver, &b, &c);
        let roots = Type::Tuple(vec![Type::Infer(Rc::clone(&a)), Type::Infer(Rc::clone(&c))]);
        let reduction = Reduction::of(solver, 0, [&roots]);
        assert_eq!(reduction.representative(&b).uid, a.uid);
        assert_eq!(reduction.representatives[&b.uid].into, forward);
        assert!(reduction.bounds(&a).unwrap().upper().iter().any(|b| {
            b.variable().is_some_and(|v| v.uid == c.uid)
                && b.self_subst == forward
                && b.ty_subst.is_id()
        }));
        assert!(reduction.bounds(&c).unwrap().lower().iter().any(|b| {
            b.variable().is_some_and(|v| v.uid == a.uid)
                && b.ty_subst == forward
                && b.self_subst.is_id()
        }));
    }
    #[rstest::rstest]
    #[case::direct(true, false)]
    #[case::transitive(true, true)]
    #[case::incomparable(false, false)]
    fn only_an_extremal_bound_can_witness_an_internal_variable(
        #[case] comparable: bool,
        #[case] transitive: bool,
    ) {
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let kind = FunKindVar::fresh(solver, 1, &scope);
        let vars: Vec<_> = (0..5)
            .map(|_| InferVar::fresh_over(solver, 1, &scope, Rc::clone(&kind)))
            .collect();
        let [a, b, x, c, d] = vars.as_slice() else {
            unreachable!()
        };
        let middle = transitive.then(|| InferVar::fresh_over(solver, 1, &scope, kind));
        if let Some(middle) = &middle {
            edge(solver, a, middle);
            edge(solver, middle, b);
        } else if comparable {
            edge(solver, a, b);
        }
        edge(solver, a, x);
        edge(solver, b, x);
        edge(solver, x, c);
        edge(solver, x, d);
        let roots = Type::Tuple(
            [a, b, c, d]
                .into_iter()
                .chain(middle.iter())
                .map(|v| Type::Infer(Rc::clone(v)))
                .collect(),
        );
        let reduction = Reduction::of(solver, 0, [&roots]);
        if comparable {
            assert_eq!(reduction.representative(x).uid, b.uid);
        } else {
            assert!(!reduction.contains(x));
        }
    }
}
