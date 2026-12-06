import CclFormal.WellTypedTermsAreSafe

/-!
# The theory of evaluation

`Theory.evaluation` reads every predicate as `Predicate.evalIn` evaluates it. A point is a value
for the element and a literal for each reference a predicate makes outside itself, a free name or
an enclosing function's binder, and an atom holds at a point where it evaluates to `true`. Every
reference has a value at every point, as every name has one in the solver's queries. A primitive
base holds the literals of its type. A point's integer is its element's where the element is an
`Int`, so `0..𝑛` holds the `Int`s from 0 below `𝑛`.

The theory reads the term calculus's values (`Theory.evaluation.valueReading`), so refinement
soundness holds in it (`refinement_soundness_in_evaluation`). The differential oracle checks the
solver's answers against it (`Main.lean`): a point in the base that holds the held refinements and
fails the demand refutes a `true` answer (`refutes_entails`, `refutes_entailsAt`), and
`searchRefutation` looks for one among a few points built from the predicates' own literals, at a
leaf base. A search that finds none proves nothing.
-/

namespace CclFormal

/-! ## Evaluation reads an element-only predicate alone -/

/-- An element-only predicate makes no reference outside itself, so every environment evaluates it
alike. -/
theorem Predicate.evalIn_elemOnly {env env' : Env} {v : Term} :
    (q : Predicate) → q.elemOnly = true → Predicate.evalIn env v q = Predicate.evalIn env' v q
  | .unop _ a, hq => by
      have ha : a.elemOnly = true := by simpa [Predicate.elemOnly] using hq
      simp only [Predicate.evalIn, Predicate.evalIn_elemOnly (env := env) (env' := env') a ha]
  | .binop _ a b, hq => by
      have hab : a.elemOnly = true ∧ b.elemOnly = true := by
        simpa [Predicate.elemOnly] using hq
      simp only [Predicate.evalIn, Predicate.evalIn_elemOnly (env := env) (env' := env') a hab.1,
        Predicate.evalIn_elemOnly (env := env) (env' := env') b hab.2]
  | .var _, hq | .piBound _, hq | .lam _, hq | .boundVar _, hq | .cast _ _, hq => by
      simp [Predicate.elemOnly] at hq
  | .elem, _ | .litInt _, _ | .litBool _, _ | .litStr _, _ | .litUnit, _ | .proj _ _, _
  | .app _ _, _ => by
      simp [Predicate.evalIn]

/-! ## The theory -/

/-- Whether a value is one of a primitive base's: a literal of its type. -/
def Term.inPrim : Term → BaseTy → Bool
  | .lit (.int _), .int => true
  | .lit (.bool _), .bool => true
  | .lit (.str _), .string => true
  | .lit .unit, .unit => true
  | _, _ => false

/-- Whether a value is in `0..𝑛`: an `Int` from `0` up to below `𝑛`. -/
def Term.inRange : Term → Nat → Bool
  | .lit (.int k), n => decide (0 ≤ k ∧ k < n)
  | _, _ => false

/-- An element of `Int` is an integer literal. -/
theorem Term.int_of_inPrim {t : Term} (h : t.inPrim .int = true) : ∃ k, t = .lit (.int k) := by
  cases t with
  | lit l =>
      cases l with
      | int k => exact ⟨k, rfl⟩
      | _ => simp [Term.inPrim] at h
  | _ => simp [Term.inPrim] at h

/-- A point of the theory of evaluation: a value, and a literal for every outside reference. -/
abbrev EvalPoint := Term × (Predicate → Lit)

/-- Evaluate a predicate at a point. -/
abbrev evalAt (p : EvalPoint) (q : Predicate) : Option Lit :=
  Predicate.evalIn (fun r => some (p.2 r)) p.1 q

/-- The theory of evaluation: a point is a value and a literal for every outside reference, and an
atom holds where it evaluates to `true`. A point's integer is its value's, where the value is an
integer literal. -/
def Theory.evaluation : Theory where
  Point := EvalPoint
  atom p q := evalAt p q == some (.bool true)
  prim p b := p.1.inPrim b = true
  num p := p.1.intValue.getD 0
  atom_boundAt p a b hp h := by
    obtain ⟨t, env⟩ := p
    obtain ⟨k, rfl⟩ := Term.int_of_inPrim hp
    change a.boundAt k = some b at h
    change (Predicate.evalIn (fun r => some (env r)) (.lit (.int k)) a == some (.bool true)) = b
    rw [Predicate.evalIn_of_boundAt a h]
    cases b <;> rfl
  num_onto m := ⟨(.lit (.int m), fun _ => .unit), rfl, rfl⟩

/-- The theory of evaluation reads every value: the value itself, with any literal for the outside
references, which no element-only predicate reads. -/
def Theory.evaluation.valueReading : Theory.evaluation.ValueReading where
  pt v := (v, fun _ => .unit)
  atom_eval v _ q hq := by
    show (Predicate.evalIn (fun _ => some Lit.unit) v q == some (Lit.bool true)) =
      (Predicate.evalIn (fun _ => none) v q == some (Lit.bool true))
    rw [Predicate.evalIn_elemOnly (env' := fun _ => none) q hq]
  lit_base l := by cases l <;> exact rfl

/-- **Refinement soundness in the theory of evaluation**: a closed term typed at a refinement under
`Subtyping Theory.evaluation` evaluates only to values satisfying it. -/
theorem refinement_soundness_in_evaluation {e v : Term} {T : Ty} {refinements : List Predicate}
    (h : HasTy Theory.evaluation [] e (.refined T refinements)) (hs : Term.Steps e v)
    (hv : v.IsVal) : Term.refinementsHold refinements v = true :=
  refinement_soundness Theory.evaluation.valueReading h hs hv

/-- In the theory of evaluation a predicate holds at a point exactly when it evaluates to `true`
there, `and` and `or` included. -/
theorem Theory.evaluation.holds_atom (p : EvalPoint) (q : Predicate) :
    q.holds (Theory.evaluation.atom p) = (evalAt p q == some (.bool true)) :=
  Predicate.holds_evalIn_on (fun _ => true) (fun _ _ _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) q rfl

/-! ## Refuting an answer -/

/-- `Theory.inBase` in the theory of evaluation, decided. -/
def Term.inBase (t : Term) : Ty → Bool
  | .base b => t.inPrim b
  | .uintRange n => t.inRange n
  | _ => true

theorem Term.inRange_iff (p : Theory.evaluation.Point) (n : Nat) :
    p.1.inRange n = true ↔ Theory.evaluation.below p n := by
  obtain ⟨t, env⟩ := p
  cases t with
  | lit l =>
      cases l with
      | int k =>
          simp only [Term.inRange, decide_eq_true_eq]
          exact ⟨fun h => ⟨rfl, h.1, h.2⟩, fun h => ⟨h.2.1, h.2.2⟩⟩
      | _ => simp [Term.inRange, Theory.below, Theory.evaluation, Term.inPrim]
  | _ => simp [Term.inRange, Theory.below, Theory.evaluation, Term.inPrim]

theorem Term.inBase_iff (p : Theory.evaluation.Point) (b : Ty) :
    p.1.inBase b = true ↔ Theory.evaluation.inBase p b := by
  cases b with
  | uintRange n => exact Term.inRange_iff p n
  | _ => first | exact Iff.rfl | simp [Term.inBase, Theory.inBase]

/-- Two literals of one type. -/
def Lit.sameType : Lit → Lit → Bool
  | .int _, .int _ | .bool _, .bool _ | .str _, .str _ | .unit, .unit => true
  | _, _ => false

/-- Whether every `eq` and `ne` a predicate evaluates at `p` compares two literals of one type. The
solver gives every name one type, so it reasons about no point that gives a name a literal of
another type and compares it there. -/
def Predicate.typedAt (p : EvalPoint) : Predicate → Bool
  | .unop _ a => a.typedAt p
  | .binop op a b =>
      a.typedAt p && b.typedAt p &&
        (!(op == "eq" || op == "ne") ||
          match evalAt p a, evalAt p b with
          | some x, some y => x.sameType y
          | _, _ => true)
  | _ => true

/-- Whether the point `p` refutes the answer that `H` entails `D` at `b`, and for a range demand
also puts the values in `r`. `p` is in `b`, `H` evaluates to `true` at it, and `p` is outside `r` or
some predicate of `D` evaluates to `false`. Each `eq` and `ne` the two sets evaluate compares
literals of one type (`Predicate.typedAt`).

A predicate that does not evaluate at `p` refutes nothing: evaluation interprets a fragment of the
predicates, and the solver reasons about the rest. -/
def refutes (p : EvalPoint) (b : Ty) (r : Option Ty) (H D : List Predicate) : Bool :=
  p.1.inBase b && Predicate.allHold (Theory.evaluation.atom p) H &&
    (H ++ D).all (·.typedAt p) &&
    (!(r.all p.1.inBase) || D.any fun q => evalAt p q == some (.bool false))

/-- A predicate that evaluates to `false` at a point does not hold there. -/
theorem not_allHold_of_false {p : EvalPoint} {D : List Predicate}
    (h : (D.any fun q => evalAt p q == some (.bool false)) = true) :
    Predicate.allHold (Theory.evaluation.atom p) D = false := by
  obtain ⟨q, hq, hf⟩ := List.any_eq_true.mp h
  apply Bool.eq_false_iff.mpr
  intro hall
  have hh := (Predicate.allHold_iff _ _).mp hall q hq
  rw [Theory.evaluation.holds_atom, beq_iff_eq.mp hf] at hh
  exact absurd hh (by decide)

theorem refutes_entails {p : EvalPoint} {b : Ty} {H D : List Predicate}
    (h : refutes p b none H D = true) : ¬ Theory.evaluation.Entails b H D := by
  simp only [refutes, Option.all_none, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  intro hent
  have hD := hent p ((Term.inBase_iff p b).mp h.1.1.1) h.1.1.2
  rw [not_allHold_of_false h.2] at hD
  exact Bool.false_ne_true hD

theorem refutes_entailsAt {p : EvalPoint} {b r : Ty} {H D : List Predicate}
    (h : refutes p b (some r) H D = true) : ¬ Theory.evaluation.EntailsAt b r H D := by
  simp only [refutes, Option.all_some, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  intro hent
  obtain ⟨hr, hD⟩ := hent p ((Term.inBase_iff p b).mp h.1.1.1) h.1.1.2
  rcases h.2 with hout | hfalse
  · rw [(Term.inBase_iff p r).mpr hr] at hout
    exact Bool.noConfusion hout
  · rw [not_allHold_of_false hfalse] at hD
    exact Bool.false_ne_true hD

/-! ## Searching for a refutation -/

/-- The literals a predicate's evaluated positions spell. -/
def Predicate.evaluatedLits : Predicate → List Lit
  | .litInt n => [.int n]
  | .litBool b => [.bool b]
  | .litStr s => [.str s]
  | .litUnit => [.unit]
  | .unop _ a => a.evaluatedLits
  | .binop _ a b => a.evaluatedLits ++ b.evaluatedLits
  | _ => []

/-- The outside references a predicate's evaluated positions make: what a point has to give a
value for. -/
def Predicate.evaluatedRefs : Predicate → List Predicate
  | .var x => [.var x]
  | .piBound k => [.piBound k]
  | .unop _ a => a.evaluatedRefs
  | .binop _ a b => a.evaluatedRefs ++ b.evaluatedRefs
  | _ => []

/-- A candidate point: the element, and a literal for each outside reference it names; one it does
not name reads as unit. -/
abbrev Candidate := Term × List (Predicate × Lit)

def Candidate.point (c : Candidate) : EvalPoint :=
  (c.1, fun r => (c.2.lookup r).getD .unit)

/-- The literals a search tries: a few small `Int`s, each `Int` the predicates spell and its two
neighbours, the edges of the ranges involved, both `Bool`s, the empty `String`, unit, and every
other literal the predicates spell. -/
def candidateLits (b : Ty) (r : Option Ty) (ps : List Predicate) : List Lit :=
  let lits := ps.flatMap (·.evaluatedLits)
  let edges : List Int := (b :: r.toList).flatMap fun
    | .uintRange n => [(n : Int) - 1, (n : Int)]
    | _ => []
  let spelled : List Int := lits.filterMap fun
    | .int n => some n
    | _ => none
  let ints : List Int := [-1, 0, 1, 2] ++ edges ++ spelled.flatMap (fun n => [n - 1, n, n + 1])
  let others := lits.filter fun
    | .int _ => false
    | _ => true
  ((ints.map Lit.int) ++ [Lit.bool true, Lit.bool false, Lit.str "", Lit.unit] ++ others).eraseDups

/-- Every way of giving `refs` values from `pool`, at most `budget` of them. -/
def assignments (pool : List Lit) (budget : Nat) :
    List Predicate → List (List (Predicate × Lit))
  | [] => [[]]
  | r :: rs => (pool.flatMap fun l => (assignments pool budget rs).map ((r, l) :: ·)).take budget

/-- The candidates a search tries for the answer that `H` entails `D` at `b` (and puts the values
in `r`): every element from the literals the search tries, and one value that is no literal, under
at most 4096 ways of giving the outside references values. -/
def refutationCandidates (b : Ty) (r : Option Ty) (H D : List Predicate) : List Candidate :=
  let ps := H ++ D
  let pool := candidateLits b r ps
  let refs := (ps.flatMap (·.evaluatedRefs)).eraseDups
  let elems := pool.map Term.lit ++ [.tuple []]
  (assignments pool 4096 refs).flatMap fun env => elems.map fun e => (e, env)

/-- A candidate that refutes the answer that `H` entails `D` at `b` (and puts the values in `r`),
if the search finds one.

The search runs only at a leaf, whose values are literals, so that `Term.inBase` keeps exactly its
values among the candidates. Every other base holds every point in the model's theories, while the
solver reads a product's structure, so a candidate outside a product's values refutes nothing it
proves. -/
def searchRefutation (b : Ty) (r : Option Ty) (H D : List Predicate) : Option Candidate :=
  if b.isLeaf then (refutationCandidates b r H D).find? fun c => refutes c.point b r H D
  else none

theorem searchRefutation_refutes {b : Ty} {r : Option Ty} {H D : List Predicate} {c : Candidate}
    (h : searchRefutation b r H D = some c) : refutes c.point b r H D = true := by
  unfold searchRefutation at h
  split at h
  · exact List.find?_some (p := fun c : Candidate => refutes c.point b r H D) h
  · exact absurd h (by simp)

/- The search refutes a wrong answer and finds nothing against a right one. -/
#guard (searchRefutation (.base .int) none [.binop "gt" .elem (.litInt 1)]
  [.binop "gt" .elem (.litInt 2)]).isSome
#guard (searchRefutation (.base .int) none [.binop "gt" .elem (.litInt 2)]
  [.binop "gt" .elem (.litInt 1)]).isNone
#guard (searchRefutation (.base .int) (some (.uintRange 3)) [.binop "lt" .elem (.litInt 4)]
  []).isSome
#guard (searchRefutation (.base .int) none [.binop "eq" .elem (.var "x")]
  [.binop "eq" (.var "x") .elem]).isNone
/- A point giving a name a literal of another type than its comparisons read refutes nothing, and
neither does a predicate that does not evaluate. -/
#guard (searchRefutation (.base .int) none []
  [.binop "or" (.binop "eq" (.var "x") (.litBool true))
    (.binop "eq" (.var "x") (.litBool false))]).isNone
#guard (searchRefutation (.base .int) none []
  [.binop "eq" (.app .elem .elem) (.app .elem .elem)]).isNone
/- Nor does a candidate at a product, whose values are no literals. -/
#guard (searchRefutation (.tuple []) none [] [.binop "eq" .elem (.var "y")]).isNone

end CclFormal
