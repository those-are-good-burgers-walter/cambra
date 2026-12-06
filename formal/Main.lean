import CclFormal

/-!
# The differential oracle

Reads JSONL from stdin — one case object per line, tagged by `"op"` — and answers one verdict line
per case, or `error: …` when a line does not decode. An empty line (or EOF) terminates.

- `"sub"`: `true` / `false`, the model's `subtypeCheck` on a concrete type pair.
- `"merge"`: `ok`, or `mismatch: <CompactTy>` carrying the model's own merged bound.
- `"mergeKind"`: the same, for a Σ binder's kind.
- `"admits"`: `ok`, or `mismatch: <Bool>` carrying the model's own verdict.
- `"coalesce"`: `ok`, or `mismatch: <outcome>` carrying the model's own.

A `"sub"` or `"admits"` case carries the entailment questions the Rust's run asked the SMT
solver, with its answers (`"asked"`), and the model's checker asks its theory through them
(`recordedAsk`). A verdict that turns on a question the solver was not asked answers
`error: unasked: …`.

Every case's answers join one table for the whole run (`RunTable`), since one solver gave them all.
Before its verdict, a case's answers are checked against what every theory's answers share
(`RunTable.check`):

- `error: refused-entailment: …`: the solver refused an entailment the free theory proves, which
  every theory entails (`Theory.entails_of_freeAsk`).
- `error: incoherent: …`: the solver proved one question and refused another that asks at most as
  much (`Asked.within`): its base the first's or a range within it, its held set at least as
  strong and its demanded set at most as strong (`Theory.Entails.mono`, `Theory.EntailsAt.mono`).
- `error: refuted: …`: a point of the theory of evaluation refutes an entailment the solver proved
  at a leaf base (`searchRefutation`, `refutes_entails`, `refutes_entailsAt`).

The Rust half lives in `tests/differential_oracle.rs`, which generates the cases, computes the
solver's answer, and diffs it against this oracle.
-/

open CclFormal

/-- One entailment question the Rust's run put to the SMT solver, and its answer
(`EntailmentAsked`): whether `held` entails `demanded` at every value of `base`, and for a range
demand also puts each in `target`. -/
structure Asked where
  base : Ty
  target : Option Ty
  held : List Predicate
  demanded : List Predicate
  proven : Bool
deriving BEq

/-- `{"base":<Ty>,"target":<Ty>|null,"held":[<Predicate>],"demanded":[<Predicate>],
"proven":<Bool>}`. -/
def Asked.fromJson? (j : Lean.Json) : Except String Asked := do
  let target ← match j.getObjValD "target" with
    | .null => pure none
    | t => some <$> Ty.fromJson? t
  let preds (key : String) : Except String (List Predicate) := do
    (← (← j.getObjVal? key).getArr?).toList.mapM Predicate.fromJson?
  pure {
    base := ← Ty.fromJson? (← j.getObjVal? "base")
    target
    held := ← preds "held"
    demanded := ← preds "demanded"
    proven := ← Lean.fromJson? (← j.getObjVal? "proven") }

def Asked.toJson (e : Asked) : Lean.Json :=
  let preds (ps : List Predicate) := Lean.Json.arr (ps.map Predicate.toJson).toArray
  Lean.Json.mkObj [("base", Ty.toJson e.base),
    ("target", match e.target with | some t => Ty.toJson t | none => .null),
    ("held", preds e.held), ("demanded", preds e.demanded), ("proven", Lean.toJson e.proven)]

/-- A case's `"asked"` table. -/
def askedTable (j : Lean.Json) : Except String (List Asked) := do
  (← (← j.getObjVal? "asked").getArr?).toList.mapM Asked.fromJson?

/-- Two refinement lists holding the same predicates. -/
def sameSet (a b : List Predicate) : Bool :=
  a.all (b.contains ·) && b.all (a.contains ·)

/-- The theory the two runs share: a question the Rust asked takes the solver's answer, read by
its base and its two sets as sets, and any other question takes `unasked`. -/
def recordedAsk (table : List Asked) (unasked : Bool) : Ask := fun b r H D =>
  match table.find? (fun e => e.base == b && e.target == r && sameSet e.held H &&
      sameSet e.demanded D) with
  | some e => e.proven
  | none => unasked

/-- A verdict under the recorded answers. A question the Rust did not ask has no answer to take,
so the verdict is computed with each answer for it, and `none` where it turns on that answer: the
model has asked its theory something the solver was never asked. -/
def underRecorded {α : Type} [BEq α] (table : List Asked) (verdict : Ask → α) : Option α :=
  let refused := verdict (recordedAsk table false)
  if refused == verdict (recordedAsk table true) then some refused else none

/-- The answer for a verdict that turns on a question the solver was not asked. -/
def unasked : String :=
  "error: unasked: the verdict turns on an entailment question the solver was not asked"

/-! ## The run's table -/

/-- Whether the question `q` asks at most what `p` asks: the same range demand, `q`'s base within
`p`'s, its held set at least as strong and its demanded set at most as strong. Every theory that
entails `p` entails `q` (`Theory.Entails.mono`, `Theory.EntailsAt.mono`).

The bases are one base or two leaves that nest (`rangeWithin`). The model's theories read every
base but a leaf as every point (`baseWithin`), but the solver reads a product's structure, and
two products hold different values. -/
def Asked.within (q p : Asked) : Bool :=
  q.target == p.target && (q.base == p.base || rangeWithin q.base p.base) &&
    propEntails q.held p.held && propEntails p.demanded q.demanded

/-- A candidate point, written for a failure message. -/
def Candidate.describe (c : Candidate) : String :=
  let refs := c.2.map fun (r, l) => s!"{(Predicate.toJson r).compress} := {repr l}"
  s!"__elem := {repr c.1}" ++ String.join (refs.map (", " ++ ·))

/-- The solver's answers a run has recorded, each once. -/
structure RunTable where
  proven : Array Asked := #[]
  refused : Array Asked := #[]

/-- Record one answer, or the first fact every theory's answers share that it breaks. -/
def RunTable.add (t : RunTable) (e : Asked) : Except String RunTable := do
  if (if e.proven then t.proven else t.refused).contains e then
    return t
  let shown := e.toJson.compress
  if e.proven then
    if let some c := searchRefutation e.base e.target e.held e.demanded then
      throw s!"refuted: the solver proved {shown}, and it fails at {Candidate.describe c}"
    if let some q := t.refused.find? (·.within e) then
      throw s!"incoherent: the solver proved {shown} and refused {q.toJson.compress}, which asks \
        at most as much"
    return { t with proven := t.proven.push e }
  else
    if e.target.isNone && freeAsk e.base none e.held e.demanded then
      throw s!"refused-entailment: the solver refused {shown}, which holds in every theory"
    if let some p := t.proven.find? e.within then
      throw s!"incoherent: the solver refused {shown} and proved {p.toJson.compress}, which asks \
        at least as much"
    return { t with refused := t.refused.push e }

/-- Record a case's answers in order (`RunTable.add`). -/
def RunTable.check (t : RunTable) (table : List Asked) : Except String RunTable :=
  table.foldlM RunTable.add t

/-- Check a case's `"asked"` table into the run's, then answer the case from its own table. A
broken fact answers `error: <fact>: …` in place of the verdict. -/
def withTable (t : RunTable) (j : Lean.Json) (answer : List Asked → Except String String) :
    Except String (String × RunTable) := do
  let table ← askedTable j
  match t.check table with
  | .error broken => pure (s!"error: {broken}", t)
  | .ok t' => pure (← answer table, t')

/-! ## The verdicts -/

/-- `{"op":"sub","lhs":<Ty>,"rhs":<Ty>,"asked":[<Asked>]}` — the concrete subtype verdict, the
model asking its theory exactly where the Rust asked its solver. -/
def subVerdict (j : Lean.Json) (table : List Asked) : Except String String := do
  let lhs ← Ty.fromJson? (← j.getObjVal? "lhs")
  let rhs ← Ty.fromJson? (← j.getObjVal? "rhs")
  pure ((toString <$> underRecorded table (subtypeCheck · lhs rhs)).getD unasked)

/-- Whether two positions' refinement slots agree at every position, as `refinementsEquiv` compares
them. `equiv` leaves the slot uncompared where an atom of the `Int` chain meets other content
(`chainBesideOther`), because coalesce refuses that position whatever the slot holds; the Rust's merge
computes the slot there all the same, so the oracle compares it. The positions are paired as `equiv`
pairs them, which the oracle checks beside this. -/
partial def slotsAgree : CompactTy → CompactTy → Bool
  | t@(.mk _ r1 v1 f1 c1 _), .mk _ r2 v2 f2 c2 _ =>
    let keyed : Option (List (FieldKey × CompactTy)) → Option (List (FieldKey × CompactTy)) → Bool
      | some m1, some m2 => m1.all fun (k, v) =>
          match m2.lookup k with
          | some w => slotsAgree v w
          | none => true
      | _, _ => true
    refinementsEquiv t.chainRank.isSome c1 c2 && keyed r1 r2 && keyed v1 v2 &&
      match f1, f2 with
      | some (_, d1, cod1), some (_, d2, cod2) => slotsAgree d1 d2 && slotsAgree cod1 cod2
      | _, _ => true

/-- `{"op":"merge","pol":<Bool>,"lhs":<CompactTy>,"rhs":<CompactTy>,"got":<CompactTy>}` —
whether the
Rust's merged bound is the model's, judged by `equiv`, the equality every theorem in
`CclFormal/Merge.lean` is stated up to, and by `slotsAgree` at the positions `equiv` leaves a slot
uncompared. A mismatch answers with the model's own
result so the diff is in the failure message rather than in a second run. -/
def mergeVerdict (j : Lean.Json) : Except String String := do
  let pol ← Lean.fromJson? (← j.getObjVal? "pol")
  let lhs ← CompactTy.fromJson? (← j.getObjVal? "lhs")
  let rhs ← CompactTy.fromJson? (← j.getObjVal? "rhs")
  let got ← CompactTy.fromJson? (← j.getObjVal? "got")
  let want := CompactTy.merge pol lhs rhs
  pure (if CompactTy.equiv want got && slotsAgree want got then "ok"
        else s!"mismatch: {(CompactTy.toJson want).compress}")

/-- `{"op":"mergeKind","pol":<Bool>,"lhs":<CompactTypeKind>,"rhs":<CompactTypeKind>,
"got":<CompactTypeKind>}` — whether the Rust's merged kind is the model's, judged by
`equivTypeKind`, the equality every law in `CclFormal/TypeKindMerge.lean` is stated up to.

This is the operation nothing else compares. The polar merge oracle cannot reach it: the
model's `CompactTy` has no Σ binder slot, so `cty_json` refuses a bound carrying binders and
every case that would exercise a kind is filtered out before the wire. -/
def mergeKindVerdict (j : Lean.Json) : Except String String := do
  let pol ← Lean.fromJson? (← j.getObjVal? "pol")
  let lhs ← CompactTypeKind.fromJson? (← j.getObjVal? "lhs")
  let rhs ← CompactTypeKind.fromJson? (← j.getObjVal? "rhs")
  let got ← CompactTypeKind.fromJson? (← j.getObjVal? "got")
  let want := CompactTypeKind.mergeTypeKind pol lhs rhs
  pure (if CompactTypeKind.equivTypeKind want got then "ok"
        else s!"mismatch: {(CompactTypeKind.toJson want).compress}")

/-- `{"op":"admits","kind":<TypeKind>,"ty":<Ty>,"got":<Bool>,"asked":[<Asked>]}` — whether the
solver's membership verdict at materialization is the model's. `admitsCheck_iff_admits` proves the model's
verdict is `Admits`, so a disagreement here is a program refused or an error missed. -/
def admitsVerdict (j : Lean.Json) (table : List Asked) : Except String String := do
  let kind ← TypeKind.fromJson? (← j.getObjVal? "kind")
  let ty ← Ty.fromJson? (← j.getObjVal? "ty")
  let got : Bool ← Lean.fromJson? (← j.getObjVal? "got")
  pure <| match underRecorded table (admitsCheck · kind ty) with
    | some want => if want == got then "ok" else s!"mismatch: {want}"
    | none => unasked

/-- `{"op":"coalesce","pol":<Bool>,"ct":<CompactTy>,"got":<outcome>}` — whether the
solver's materialization of a bound is the model's. The outcome is `{"k":"ok","ty":<Ty>}`,
`{"k":"unresolved"}` for a position that materialized to a fresh inference variable, or
`{"k":"err","kind":<CoalesceError>}`. A mismatch
answers with the model's own outcome. -/
def coalesceVerdict (j : Lean.Json) : Except String String := do
  let pol ← Lean.fromJson? (← j.getObjVal? "pol")
  let ct ← CompactTy.fromJson? (← j.getObjVal? "ct")
  let g ← j.getObjVal? "got"
  let got : CompactTy.CoalesceOutcome ← match ← (← g.getObjVal? "k").getStr? with
    | "ok" => .ok <$> Ty.fromJson? (← g.getObjVal? "ty")
    | "unresolved" => pure .unresolved
    | "err" => .err <$> (← g.getObjVal? "kind").getStr?
    | k => throw s!"unknown coalesce outcome: {k}"
  let want := CompactTy.coalesce pol ct
  if CompactTy.coalesceAgrees want got then
    pure "ok"
  else
    pure <| "mismatch: " ++
      (match want with
       | .ok none => "unresolved"
       | .ok (some t) => (Ty.toJson t).compress
       | .error e => s!"error {repr e}")

def verdict (t : RunTable) (line : String) : String × RunTable :=
  match Lean.Json.parse line with
  | .error e => (s!"error: parse: {e}", t)
  | .ok j =>
      let checked : Except String (String × RunTable) := do
        match ← (← j.getObjVal? "op").getStr? with
        | "sub" => withTable t j (subVerdict j)
        | "merge" => (·, t) <$> mergeVerdict j
        | "mergeKind" => (·, t) <$> mergeKindVerdict j
        | "admits" => withTable t j (admitsVerdict j)
        | "coalesce" => (·, t) <$> coalesceVerdict j
        | op => throw s!"unknown op: {op}"
      match checked with
      | .error e => (s!"error: decode: {e}", t)
      | .ok answer => answer

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut table : RunTable := {}
  while true do
    let raw ← stdin.getLine
    let line := raw.trimAscii.toString
    if line.isEmpty then
      break
    let (answer, table') := verdict table line
    table := table'
    stdout.putStrLn answer
    stdout.flush
