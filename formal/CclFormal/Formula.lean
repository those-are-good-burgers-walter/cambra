import CclFormal.Ty

/-!
# A refinement set read as a formula

A refinement set is the conjunction of its predicates, and a predicate built with `and` and `or` is
the conjunction or disjunction of its operands. Every other predicate is an atom: this module
interprets nothing else. `Predicate.holds` evaluates a predicate under an assignment of truth values
to atoms, and `PropEntails` is entailment over every assignment, which `propEntails` decides through
disjunctive normal form (`propEntails_iff`).

The positive merge joins refinement sets with `or` (`Merge.lean`, "The refinement slot"), and the
refinement slots of two compact positions are equivalent when their formulas are
(`refinementsEquiv`). A theory (`Theory.lean`) interprets the atoms; propositional entailment holds
in every theory.

`entailsStructurally` mirrors `compact.rs :: entails_structurally`, the check `constrain_refined`
runs before asking the solver. It reads a held set as a disjunction of conjunctions
(`JoinDisjunct::of_set`) and accepts a demand when each held disjunct contains a disjunct of the
demand. It is sound for propositional entailment (`PropEntails_of_entailsStructurally`) and not
complete: an `or` inside a conjunct is an opaque term to it.
-/

namespace CclFormal

/-! ## Truth under an assignment -/

/-- Truth of `p` when each atom `a` has the truth value `v a`. `and` and `or` are interpreted; every
other predicate is an atom. -/
def Predicate.holds (v : Predicate → Bool) : Predicate → Bool
  | .binop op a b =>
      if op = "and" then a.holds v && b.holds v
      else if op = "or" then a.holds v || b.holds v
      else v (.binop op a b)
  | p => v p

/-- Every predicate of a set holds: the set read as a conjunction. -/
def Predicate.allHold (v : Predicate → Bool) (ps : List Predicate) : Bool :=
  ps.all (Predicate.holds v)

theorem Predicate.allHold_nil (v : Predicate → Bool) : Predicate.allHold v [] = true := rfl

theorem Predicate.allHold_append (v : Predicate → Bool) (ps qs : List Predicate) :
    Predicate.allHold v (ps ++ qs) = (Predicate.allHold v ps && Predicate.allHold v qs) := by
  simp [Predicate.allHold, List.all_append]

theorem Predicate.allHold_iff (v : Predicate → Bool) (ps : List Predicate) :
    Predicate.allHold v ps = true ↔ ∀ p ∈ ps, p.holds v = true := by
  simp [Predicate.allHold, List.all_eq_true]

/-- Under the assignment making every atom true, every predicate holds: a formula built from `and`
and `or` alone is never unsatisfiable. -/
theorem Predicate.holds_true : (p : Predicate) → p.holds (fun _ => true) = true
  | .binop op a b => by
      unfold Predicate.holds
      have ha := Predicate.holds_true a
      have hb := Predicate.holds_true b
      split <;> (try split) <;> simp_all
  | .elem | .var _ | .piBound _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .unop _ _
  | .proj _ _ | .app _ _ | .lam _ | .boundVar _ | .cast _ _ => rfl

/-- Under the assignment making every atom false, no predicate holds. -/
theorem Predicate.holds_false : (p : Predicate) → p.holds (fun _ => false) = false
  | .binop op a b => by
      unfold Predicate.holds
      have ha := Predicate.holds_false a
      have hb := Predicate.holds_false b
      split <;> (try split) <;> simp_all
  | .elem | .var _ | .piBound _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .unop _ _
  | .proj _ _ | .app _ _ | .lam _ | .boundVar _ | .cast _ _ => rfl

theorem Predicate.allHold_true (ps : List Predicate) :
    Predicate.allHold (fun _ => true) ps = true := by
  simp [Predicate.allHold, List.all_eq_true, Predicate.holds_true]

/-- A set holds under the all-false assignment exactly when it is empty. -/
theorem Predicate.allHold_false (ps : List Predicate) :
    Predicate.allHold (fun _ => false) ps = true ↔ ps = [] := by
  cases ps with
  | nil => simp [Predicate.allHold]
  | cons p ps => simp [Predicate.allHold, Predicate.holds_false]

/-! ## Propositional entailment -/

/-- `H` entails `D` whatever truth its atoms take. -/
def PropEntails (H D : List Predicate) : Prop :=
  ∀ v, Predicate.allHold v H = true → Predicate.allHold v D = true

theorem PropEntails.refl (H : List Predicate) : PropEntails H H := fun _ h => h

theorem PropEntails.trans {H M D : List Predicate} (h1 : PropEntails H M) (h2 : PropEntails M D) :
    PropEntails H D := fun v h => h2 v (h1 v h)

/-- A set entails each of its subsets. -/
theorem PropEntails.of_subset {H D : List Predicate} (h : ∀ p ∈ D, p ∈ H) : PropEntails H D := by
  intro v hv
  rw [Predicate.allHold_iff] at hv ⊢
  exact fun p hp => hv p (h p hp)

/-- The pairwise concatenations of two lists of conjunctions: their conjunction, in disjunctive
normal form. -/
def conjProd (xs ys : List (List Predicate)) : List (List Predicate) :=
  xs.flatMap fun x => ys.map fun y => x ++ y

theorem any_conjProd (v : Predicate → Bool) (xs ys : List (List Predicate)) :
    (conjProd xs ys).any (fun c => c.all v) = (xs.any (fun c => c.all v) && ys.any (fun c => c.all v))
      := by
  apply Bool.eq_iff_iff.mpr
  simp only [conjProd, List.any_flatMap, List.any_map, Bool.and_eq_true, List.any_eq_true,
    Function.comp, List.all_append]
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    exact ⟨⟨x, hx, hxy.1⟩, ⟨y, hy, hxy.2⟩⟩
  · rintro ⟨⟨x, hx, hxv⟩, ⟨y, hy, hyv⟩⟩
    exact ⟨x, hx, y, hy, by simp [hxv, hyv]⟩

theorem mem_conjProd {xs ys : List (List Predicate)} {c : List Predicate} :
    c ∈ conjProd xs ys ↔ ∃ x ∈ xs, ∃ y ∈ ys, c = x ++ y := by
  simp only [conjProd, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, hx, y, hy, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, hx, y, hy, rfl⟩

/-- A predicate's disjunctive normal form: a list of disjuncts, each a list of atoms. -/
def Predicate.dnf : Predicate → List (List Predicate)
  | .binop op a b =>
      if op = "and" then conjProd a.dnf b.dnf
      else if op = "or" then a.dnf ++ b.dnf
      else [[.binop op a b]]
  | p => [[p]]

/-- A set's disjunctive normal form: the conjunction of its predicates'. -/
def dnfAll : List Predicate → List (List Predicate)
  | [] => [[]]
  | p :: ps => conjProd p.dnf (dnfAll ps)

theorem Predicate.holds_eq_dnf (v : Predicate → Bool) :
    (p : Predicate) → p.holds v = p.dnf.any (fun c => c.all v)
  | .binop op a b => by
      have ha := Predicate.holds_eq_dnf v a
      have hb := Predicate.holds_eq_dnf v b
      by_cases hand : op = "and"
      · subst hand
        simp [Predicate.holds, Predicate.dnf, any_conjProd, ha, hb]
      · by_cases hor : op = "or"
        · subst hor
          simp only [Predicate.holds, Predicate.dnf, if_neg (show ¬ ("or" = "and") by decide),
            ite_true, List.any_append, ha, hb]
        · simp [Predicate.holds, Predicate.dnf, hand, hor]
  | .elem | .var _ | .piBound _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .unop _ _
  | .proj _ _ | .app _ _ | .lam _ | .boundVar _ | .cast _ _ => by
      simp [Predicate.holds, Predicate.dnf]

theorem Predicate.allHold_eq_dnfAll (v : Predicate → Bool) :
    (ps : List Predicate) → Predicate.allHold v ps = (dnfAll ps).any (fun c => c.all v)
  | [] => by simp [Predicate.allHold, dnfAll]
  | p :: ps => by
      have ih := Predicate.allHold_eq_dnfAll v ps
      simp only [Predicate.allHold, List.all_cons] at ih ⊢
      rw [dnfAll, any_conjProd, ← Predicate.holds_eq_dnf, ih]

/-- Decide `PropEntails`: each disjunct of `H`'s normal form contains a disjunct of `D`'s. -/
def propEntails (H D : List Predicate) : Bool :=
  (dnfAll H).all fun h => (dnfAll D).any fun d => d.all fun a => h.contains a

theorem propEntails_iff {H D : List Predicate} : propEntails H D = true ↔ PropEntails H D := by
  constructor
  · intro h v hv
    rw [Predicate.allHold_eq_dnfAll] at hv ⊢
    obtain ⟨c, hc, hcv⟩ := List.any_eq_true.mp hv
    obtain ⟨d, hd, hdc⟩ := List.any_eq_true.mp (List.all_eq_true.mp h c hc)
    refine List.any_eq_true.mpr ⟨d, hd, List.all_eq_true.mpr fun a ha => ?_⟩
    have hac := List.contains_iff_mem.mp (List.all_eq_true.mp hdc a ha)
    exact List.all_eq_true.mp hcv a hac
  · intro h
    refine List.all_eq_true.mpr fun c hc => ?_
    -- The assignment making exactly `c`'s atoms true satisfies `H`, so it satisfies `D`.
    have hv : Predicate.allHold (fun a => c.contains a) H = true := by
      rw [Predicate.allHold_eq_dnfAll]
      exact List.any_eq_true.mpr ⟨c, hc, List.all_eq_true.mpr fun a ha => List.contains_iff_mem.mpr ha⟩
    have hD := h _ hv
    rw [Predicate.allHold_eq_dnfAll] at hD
    exact hD

instance (H D : List Predicate) : Decidable (PropEntails H D) :=
  decidable_of_iff _ propEntails_iff

/-- Two sets with the same truth under every assignment. -/
def propEquiv (H D : List Predicate) : Bool := propEntails H D && propEntails D H

theorem propEquiv_iff {H D : List Predicate} :
    propEquiv H D = true ↔ ∀ v, Predicate.allHold v H = Predicate.allHold v D := by
  rw [propEquiv, Bool.and_eq_true, propEntails_iff, propEntails_iff]
  constructor
  · rintro ⟨h1, h2⟩ v
    cases hH : Predicate.allHold v H <;> cases hD : Predicate.allHold v D
    · rfl
    · exact absurd (h2 v hD) (by simp [hH])
    · exact absurd (h1 v hH) (by simp [hD])
    · rfl
  · intro h
    exact ⟨fun v hv => (h v) ▸ hv, fun v hv => (h v).symm ▸ hv⟩

/-- Two equivalent sets are both empty or both not: a non-empty set fails under the all-false
assignment, which the empty set survives. -/
theorem propEquiv_nil_iff {H D : List Predicate} (h : propEquiv H D = true) : H = [] ↔ D = [] := by
  have hv := propEquiv_iff.mp h (fun _ => false)
  rw [← Predicate.allHold_false H, ← Predicate.allHold_false D, hv]

/-! ## `and` and `or` as the joins spell them -/

/-- The conjunction of a non-empty list, `and`-folded to the right. -/
def andAll : List Predicate → Predicate
  | [] => .litBool true
  | [p] => p
  | p :: ps => .binop "and" p (andAll ps)

theorem holds_andAll (v : Predicate → Bool) :
    (ps : List Predicate) → ps ≠ [] → (andAll ps).holds v = Predicate.allHold v ps
  | [], h => absurd rfl h
  | [p], _ => by simp [andAll, Predicate.allHold]
  | p :: q :: ps, _ => by
      have ih := holds_andAll v (q :: ps) (by simp)
      simp only [andAll] at ih ⊢
      rw [Predicate.holds, if_pos rfl, ih]
      simp [Predicate.allHold]

/-- The join of two refinement sets: a value of either side satisfies it. A side holding nothing
is the whole join, since it is satisfied by every value. -/
def joinSets (H D : List Predicate) : List Predicate :=
  if H = [] ∨ D = [] then [] else [.binop "or" (andAll H) (andAll D)]

theorem allHold_joinSets (v : Predicate → Bool) (H D : List Predicate) :
    Predicate.allHold v (joinSets H D) = (Predicate.allHold v H || Predicate.allHold v D) := by
  unfold joinSets
  by_cases h : H = [] ∨ D = []
  · rw [if_pos h]
    rcases h with rfl | rfl <;> simp [Predicate.allHold]
  · rw [if_neg h]
    have hH : H ≠ [] := fun hc => h (.inl hc)
    have hD : D ≠ [] := fun hc => h (.inr hc)
    simp only [Predicate.allHold, List.all_cons, List.all_nil, Bool.and_true]
    rw [Predicate.holds, if_neg (by decide), if_pos rfl]
    rw [holds_andAll v H hH, holds_andAll v D hD]
    rfl

theorem joinSets_eq_nil {H D : List Predicate} : joinSets H D = [] ↔ H = [] ∨ D = [] := by
  unfold joinSets
  by_cases h : H = [] ∨ D = []
  · simp [h]
  · simp only [h, if_false, iff_false]
    exact List.cons_ne_nil _ _

/-! ## The solver's structural check -/

/-- `ccl_utils :: logic_operands`: the operands of nested `op`s, left to right, and the term itself
where it is no `op`. -/
def Predicate.operands (op : String) : Predicate → List Predicate
  | .binop o a b => if o = op then a.operands op ++ b.operands op else [.binop o a b]
  | p => [p]

theorem Predicate.holds_and_operands (v : Predicate → Bool) :
    (p : Predicate) → p.holds v = (p.operands "and").all (Predicate.holds v)
  | .binop o a b => by
      have ha := Predicate.holds_and_operands v a
      have hb := Predicate.holds_and_operands v b
      by_cases ho : o = "and"
      · subst ho
        simp [Predicate.operands, Predicate.holds, List.all_append, ha, hb]
      · simp [Predicate.operands, ho]
  | .elem | .var _ | .piBound _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .unop _ _
  | .proj _ _ | .app _ _ | .lam _ | .boundVar _ | .cast _ _ => by
      simp [Predicate.operands]

theorem Predicate.holds_or_operands (v : Predicate → Bool) :
    (p : Predicate) → p.holds v = (p.operands "or").any (Predicate.holds v)
  | .binop o a b => by
      have ha := Predicate.holds_or_operands v a
      have hb := Predicate.holds_or_operands v b
      by_cases ho : o = "or"
      · subst ho
        simp [Predicate.operands, Predicate.holds, List.any_append, ha, hb]
      · simp [Predicate.operands, ho]
  | .elem | .var _ | .piBound _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .unop _ _
  | .proj _ _ | .app _ _ | .lam _ | .boundVar _ | .cast _ _ => by
      simp [Predicate.operands]

/-- `JoinDisjunct::of_set`: a set read as a disjunction of conjunctions, each conjunction the list
of its conjuncts. A set holding one `or` is that `or`'s operands; any other set is one disjunct,
the conjunction of its members. -/
def ofSet (H : List Predicate) : List (List Predicate) :=
  match H with
  | [only] =>
      if 1 < (only.operands "or").length then (only.operands "or").map (·.operands "and")
      else [only.operands "and"]
  | _ => [H.flatMap (·.operands "and")]

theorem allHold_eq_ofSet (v : Predicate → Bool) (H : List Predicate) :
    Predicate.allHold v H = (ofSet H).any fun c => c.all (Predicate.holds v) := by
  unfold ofSet
  split
  · rename_i only
    split
    · simp only [Predicate.allHold, List.all_cons, List.all_nil, Bool.and_true, List.any_map]
      rw [Predicate.holds_or_operands]
      congr 1
      funext c
      simp only [Function.comp_apply]
      exact Predicate.holds_and_operands v c
    · simp [Predicate.allHold, ← Predicate.holds_and_operands]
  · simp only [Predicate.allHold, List.any_cons, List.any_nil, Bool.or_false, List.all_flatMap]
    congr 1
    funext p
    rw [Predicate.holds_and_operands]

/-- `compact.rs :: entails_structurally`: each disjunct of `H` contains every conjunct of some
disjunct of `r`. -/
def entailsStructurally (H : List Predicate) (r : Predicate) : Bool :=
  (ofSet H).all fun h => (ofSet [r]).any fun e => e.all fun c => h.contains c

theorem PropEntails_of_entailsStructurally {H : List Predicate} {r : Predicate}
    (h : entailsStructurally H r = true) : PropEntails H [r] := by
  intro v hv
  rw [allHold_eq_ofSet] at hv ⊢
  obtain ⟨c, hc, hcv⟩ := List.any_eq_true.mp hv
  obtain ⟨e, he, hec⟩ := List.any_eq_true.mp (List.all_eq_true.mp h c hc)
  refine List.any_eq_true.mpr ⟨e, he, List.all_eq_true.mpr fun a ha => ?_⟩
  exact List.all_eq_true.mp hcv a (List.contains_iff_mem.mp (List.all_eq_true.mp hec a ha))

/-- The refinements `rrefs` demands that `lrefs` supplies neither as a member nor by
`entailsStructurally`: the deficit of `constrain_refined`, which asks the solver only when it is
not empty. Refinements are closed, so no transport precedes the comparison. -/
def deficit (lrefs rrefs : List Predicate) : List Predicate :=
  rrefs.filter (fun r => !(lrefs.contains r || entailsStructurally lrefs r))

/-- Identical refinement sets have no deficit. -/
theorem deficit_self (S : List Predicate) : deficit S S = [] := by
  unfold deficit
  apply List.filter_eq_nil_iff.mpr
  intro r hm
  simp [hm]

/-- An empty deficit is propositional entailment: each demand is a member of the held set or
follows from it structurally. -/
theorem PropEntails_of_deficit_eq_nil {l r : List Predicate} (h : deficit l r = []) :
    PropEntails l r := by
  intro v hv
  rw [Predicate.allHold_iff] at hv ⊢
  intro p hp
  have hp' := List.filter_eq_nil_iff.mp h p hp
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true] at hp'
  rcases hp' with hm | hs
  · exact hv p (List.contains_iff_mem.mp hm)
  · have := PropEntails_of_entailsStructurally hs v ((Predicate.allHold_iff v l).mpr hv)
    simpa [Predicate.allHold] using this


/-! ## The range bound, read at an element

`compact.rs :: range_bound` keeps a widened range's refinements to the range's values with two
atoms, `__elem >= 0` and `__elem < 𝑛`. An atom comparing an `Int` element with an integer literal
by `lt` or `ge` has a fixed reading: `Predicate.boundAt m` gives its truth when the element is `m`.
`lt` and `ge` are the names `Predicate.eval` (`Term.lean`) evaluates, and the differential oracle
spells `CompareKind::Less` and `CompareKind::GreaterOrEq` by them.
`Predicate.readAt v m` reads those atoms at `m` and every other atom by `v`. Entailment under every
such reading is `BoundEntails`, so `__elem < 3` entails `__elem < 5`. `boundEntails` decides it:
the atoms of two sets compare the element with finitely many thresholds, and `candidates` lists an
element for each way an integer can fall among them.
-/

/-- The atom `__elem >= 0`, as `range_bound` spells it. -/
def geZero : Predicate := .binop "ge" .elem (.litInt 0)

/-- The atom `__elem < 𝑛`, as `range_bound` spells it. -/
def ltBound (n : Int) : Predicate := .binop "lt" .elem (.litInt n)

/-- `range_bound`: the refinements that keep an `Int` in `0..𝑛`. -/
def rangeBound (n : Nat) : List Predicate := [geZero, ltBound n]

/-- The truth of an atom comparing the element with an integer literal, when the element is `m`.
`none` for every other predicate. -/
def Predicate.boundAt (m : Int) : Predicate → Option Bool
  | .binop op .elem (.litInt n) =>
      if op = "lt" then some (decide (m < n))
      else if op = "ge" then some (decide (n ≤ m))
      else none
  | _ => none

/-- The literal an atom compares the element with, where `boundAt` reads it. -/
def Predicate.threshold : Predicate → Option Int
  | .binop op .elem (.litInt n) =>
      if op = "lt" ∨ op = "ge" then some n else none
  | _ => none

/-- The assignment that reads the bound atoms at the element `m` and every other atom by `v`. -/
def Predicate.readAt (v : Predicate → Bool) (m : Int) (a : Predicate) : Bool :=
  (a.boundAt m).getD (v a)

theorem Predicate.boundAt_geZero (m : Int) : geZero.boundAt m = some (decide (0 ≤ m)) := rfl

theorem Predicate.boundAt_ltBound (m n : Int) : (ltBound n).boundAt m = some (decide (m < n)) :=
  rfl

/-- Where the element is `m`, `rangeBound n` holds exactly when `0 ≤ m < n`. -/
theorem allHold_rangeBound (v : Predicate → Bool) (m : Int) (n : Nat) :
    Predicate.allHold (Predicate.readAt v m) (rangeBound n) = (decide (0 ≤ m) && decide (m < n))
    := by
  -- The operator names are compared by `decide`: `simp`'s string-literal simproc reaches for
  -- `Classical.choice`, which the merge laws stay free of (`Axioms.lean`).
  have hge : Predicate.holds (Predicate.readAt v m) geZero = decide (0 ≤ m) := by
    dsimp only [Predicate.holds, Predicate.readAt, Predicate.boundAt, geZero]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
    rfl
  have hlt : Predicate.holds (Predicate.readAt v m) (ltBound n) = decide (m < n) := by
    dsimp only [Predicate.holds, Predicate.readAt, Predicate.boundAt, ltBound]
    rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
    rfl
  simp only [rangeBound, Predicate.allHold, List.all_cons, List.all_nil, Bool.and_true, hge, hlt]

/-- Two elements on the same side of an atom's threshold read it alike. -/
theorem Predicate.boundAt_congr {m c : Int} (a : Predicate)
    (h : ∀ t, a.threshold = some t → (m < t ↔ c < t)) : a.boundAt m = a.boundAt c := by
  match a with
  | .binop op .elem (.litInt n) =>
      have hn : op = "lt" ∨ op = "ge" → (m < n ↔ c < n) := fun ho => h n (by
        dsimp only [Predicate.threshold]
        rw [if_pos ho])
      dsimp only [Predicate.boundAt]
      by_cases hl : op = "lt"
      · rw [if_pos hl, if_pos hl, decide_eq_decide.mpr (hn (.inl hl))]
      · rw [if_neg hl, if_neg hl]
        by_cases hg : op = "ge"
        · have hmn := hn (.inr hg)
          rw [if_pos hg, if_pos hg, decide_eq_decide.mpr
            ⟨fun h => Int.not_lt.mp fun h' => Int.not_lt.mpr h (hmn.mpr h'),
              fun h => Int.not_lt.mp fun h' => Int.not_lt.mpr h (hmn.mp h')⟩]
        · rw [if_neg hg, if_neg hg]
  | .binop _ .elem (.elem) | .binop _ .elem (.var _) | .binop _ .elem (.piBound _)
  | .binop _ .elem (.litBool _) | .binop _ .elem (.litStr _) | .binop _ .elem .litUnit
  | .binop _ .elem (.unop _ _) | .binop _ .elem (.binop _ _ _) | .binop _ .elem (.proj _ _)
  | .binop _ .elem (.app _ _) | .binop _ .elem (.lam _) | .binop _ .elem (.boundVar _)
  | .binop _ .elem (.cast _ _) => rfl
  | .binop _ (.var _) _ | .binop _ (.piBound _) _ | .binop _ (.litInt _) _
  | .binop _ (.litBool _) _ | .binop _ (.litStr _) _ | .binop _ .litUnit _
  | .binop _ (.unop _ _) _ | .binop _ (.binop _ _ _) _ | .binop _ (.proj _ _) _
  | .binop _ (.app _ _) _ | .binop _ (.lam _) _ | .binop _ (.boundVar _) _
  | .binop _ (.cast _ _) _ => rfl
  | .elem | .var _ | .piBound _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .unop _ _
  | .proj _ _ | .app _ _ | .lam _ | .boundVar _ | .cast _ _ => rfl

/-- `H` entails `D` whatever truth the atoms that are not bound atoms take, at every element. -/
def BoundEntails (H D : List Predicate) : Prop :=
  ∀ v m, Predicate.allHold (Predicate.readAt v m) H = true →
    Predicate.allHold (Predicate.readAt v m) D = true

theorem BoundEntails.of_prop {H D : List Predicate} (h : PropEntails H D) : BoundEntails H D :=
  fun v m => h (Predicate.readAt v m)

theorem BoundEntails.refl (H : List Predicate) : BoundEntails H H := fun _ _ h => h

theorem BoundEntails.trans {H M D : List Predicate} (h1 : BoundEntails H M)
    (h2 : BoundEntails M D) : BoundEntails H D := fun v m h => h2 v m (h1 v m h)

/-- An element for each way an integer can fall among the thresholds `ts`: each threshold, and
the integer just below it. -/
def candidates : List Int → List Int
  | [] => [0]
  | t :: ts => t :: (t - 1) :: candidates ts

/-- Every integer falls among the thresholds as one of the candidates does. -/
theorem exists_candidate (m : Int) :
    (ts : List Int) → ∃ c ∈ candidates ts, ∀ t ∈ ts, (m < t ↔ c < t)
  | [] => ⟨0, List.mem_singleton_self 0, fun _ ht => absurd ht List.not_mem_nil⟩
  | t' :: ts => by
      -- `omega` meets no `↔` here: on one it reaches for `Classical.choice` (`Axioms.lean`).
      obtain ⟨c, hc, hct⟩ := exists_candidate m ts
      by_cases hsame : (m < t' ↔ c < t')
      · refine ⟨c, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc), ?_⟩
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hsame
        · exact hct t ht
      · by_cases hm : m < t'
        · -- `c` is at or above `t'`: every threshold of `ts` above `c` is above `t' - 1`, and every
          -- one at or below `m` is below `t'`, so `t' - 1` sits where `m` does.
          have hct' : t' ≤ c := Int.not_lt.mp fun h => hsame ⟨fun _ => h, fun _ => hm⟩
          clear hsame
          refine ⟨t' - 1, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
          intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact ⟨fun _ => by omega, fun _ => hm⟩
          · refine ⟨fun hmt => ?_, fun htt => ?_⟩
            · have hcl := (hct t ht).mp hmt
              omega
            · by_cases hle : t' ≤ t
              · omega
              · omega
        · -- `c` is below `t'`, and `m` is not: `t'` sits where `m` does.
          have hct' : c < t' := by
            by_cases h : c < t'
            · exact h
            · exact absurd ⟨fun h' => absurd h' hm, fun h' => absurd h' h⟩ hsame
          clear hsame
          refine ⟨t', List.mem_cons_self .., ?_⟩
          intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact ⟨fun h => absurd h hm, fun h => absurd h (Int.lt_irrefl _)⟩
          · refine ⟨fun hmt => ?_, fun htt => (hct t ht).mpr (by omega)⟩
            have := Int.not_lt.mp hm
            omega

/-- The thresholds the atoms of `H` and `D` compare the element with. -/
def thresholds (H D : List Predicate) : List Int :=
  ((dnfAll H).flatten ++ (dnfAll D).flatten).filterMap Predicate.threshold

/-- Two elements that read every atom of a set's normal form alike read the set alike. -/
theorem allHold_readAt_congr (v : Predicate → Bool) {m c : Int} (H : List Predicate)
    (h : ∀ a ∈ (dnfAll H).flatten, a.boundAt m = a.boundAt c) :
    Predicate.allHold (Predicate.readAt v m) H = Predicate.allHold (Predicate.readAt v c) H := by
  rw [Predicate.allHold_eq_dnfAll, Predicate.allHold_eq_dnfAll]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨conj, hconj, hall⟩
    refine ⟨conj, hconj, fun a ha => ?_⟩
    have := hall a ha
    simpa [Predicate.readAt, h a (List.mem_flatten.mpr ⟨conj, hconj, ha⟩)] using this
  · rintro ⟨conj, hconj, hall⟩
    refine ⟨conj, hconj, fun a ha => ?_⟩
    have := hall a ha
    simpa [Predicate.readAt, h a (List.mem_flatten.mpr ⟨conj, hconj, ha⟩)] using this

/-- Entailment at the element `c`: each disjunct of `H` whose bound atoms hold at `c` contains the
other atoms of a disjunct of `D` whose bound atoms hold at `c`. -/
def entailsAt (c : Int) (H D : List Predicate) : Bool :=
  (dnfAll H).all fun h =>
    !(h.all fun a => (a.boundAt c).getD true) ||
      (dnfAll D).any fun d => d.all fun a => (a.boundAt c).getD (h.contains a)

theorem entailsAt_iff {c : Int} {H D : List Predicate} :
    entailsAt c H D = true ↔ ∀ v, Predicate.allHold (Predicate.readAt v c) H = true →
      Predicate.allHold (Predicate.readAt v c) D = true := by
  constructor
  · intro h v hv
    rw [Predicate.allHold_eq_dnfAll] at hv ⊢
    obtain ⟨conj, hconj, hcv⟩ := List.any_eq_true.mp hv
    have hb : (conj.all fun a => (a.boundAt c).getD true) = true := by
      refine List.all_eq_true.mpr fun a ha => ?_
      have := List.all_eq_true.mp hcv a ha
      simp only [Predicate.readAt] at this
      cases hba : a.boundAt c with
      | none => rfl
      | some b => simpa [hba] using this
    have hd := List.all_eq_true.mp h conj hconj
    simp only [hb, Bool.not_true, Bool.false_or] at hd
    obtain ⟨d, hd, hdc⟩ := List.any_eq_true.mp hd
    refine List.any_eq_true.mpr ⟨d, hd, List.all_eq_true.mpr fun a ha => ?_⟩
    have had := List.all_eq_true.mp hdc a ha
    simp only [Predicate.readAt]
    cases hba : a.boundAt c with
    | none =>
        simp only [hba, Option.getD_none] at had ⊢
        have hmem := List.contains_iff_mem.mp had
        have := List.all_eq_true.mp hcv a hmem
        simpa [Predicate.readAt, hba] using this
    | some b => simpa [hba] using had
  · intro h
    refine List.all_eq_true.mpr fun conj hconj => ?_
    cases hb : (conj.all fun a => (a.boundAt c).getD true)
    · rfl
    · simp only [Bool.not_true, Bool.false_or]
      -- The reading making exactly `conj`'s atoms true satisfies `H`, so it satisfies `D`.
      have hv : Predicate.allHold (Predicate.readAt (fun a => conj.contains a) c) H = true := by
        rw [Predicate.allHold_eq_dnfAll]
        refine List.any_eq_true.mpr ⟨conj, hconj, List.all_eq_true.mpr fun a ha => ?_⟩
        have := List.all_eq_true.mp hb a ha
        simp only [Predicate.readAt]
        cases hba : a.boundAt c with
        | none => simpa using List.contains_iff_mem.mpr ha
        | some b => simpa [hba] using this
      have hD := h _ hv
      rw [Predicate.allHold_eq_dnfAll] at hD
      obtain ⟨d, hd, hdv⟩ := List.any_eq_true.mp hD
      refine List.any_eq_true.mpr ⟨d, hd, List.all_eq_true.mpr fun a ha => ?_⟩
      have := List.all_eq_true.mp hdv a ha
      simpa [Predicate.readAt] using this

/-- Decide `BoundEntails`: entailment at each candidate element of the two sets' thresholds. -/
def boundEntails (H D : List Predicate) : Bool :=
  (candidates (thresholds H D)).all fun c => entailsAt c H D

theorem boundEntails_iff {H D : List Predicate} : boundEntails H D = true ↔ BoundEntails H D := by
  constructor
  · intro h v m hH
    obtain ⟨c, hc, hct⟩ := exists_candidate m (thresholds H D)
    have hagree : ∀ X, (∀ a ∈ (dnfAll X).flatten, a ∈ (dnfAll H).flatten ++ (dnfAll D).flatten) →
        ∀ a ∈ (dnfAll X).flatten, a.boundAt m = a.boundAt c := by
      intro X hX a ha
      refine Predicate.boundAt_congr a fun t ht => hct t ?_
      exact List.mem_filterMap.mpr ⟨a, hX a ha, ht⟩
    have hHc := allHold_readAt_congr v H
      (hagree H fun a ha => List.mem_append_left _ ha)
    have hDc := allHold_readAt_congr v D
      (hagree D fun a ha => List.mem_append_right _ ha)
    rw [hDc]
    rw [hHc] at hH
    exact entailsAt_iff.mp (List.all_eq_true.mp h c hc) v hH
  · intro h
    exact List.all_eq_true.mpr fun c _ => entailsAt_iff.mpr fun v => h v c

instance (H D : List Predicate) : Decidable (BoundEntails H D) :=
  decidable_of_iff _ boundEntails_iff

/-- Two sets with the same truth at every element under every assignment. -/
def boundEquiv (H D : List Predicate) : Bool := boundEntails H D && boundEntails D H

theorem boundEquiv_iff {H D : List Predicate} :
    boundEquiv H D = true ↔
      ∀ v m, Predicate.allHold (Predicate.readAt v m) H =
        Predicate.allHold (Predicate.readAt v m) D := by
  rw [boundEquiv, Bool.and_eq_true, boundEntails_iff, boundEntails_iff]
  constructor
  · rintro ⟨h1, h2⟩ v m
    cases hH : Predicate.allHold (Predicate.readAt v m) H <;>
      cases hD : Predicate.allHold (Predicate.readAt v m) D
    · rfl
    · exact absurd (h2 v m hD) (by simp [hH])
    · exact absurd (h1 v m hH) (by simp [hD])
    · rfl
  · intro h
    exact ⟨fun v m hv => (h v m) ▸ hv, fun v m hv => (h v m).symm ▸ hv⟩

end CclFormal
