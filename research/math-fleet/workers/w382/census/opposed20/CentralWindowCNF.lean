import OpposedCapacityCNF

namespace Erdos142Interval90.CentralWindowCNF
open FourTermInterval FourTermInterval.Capped Std.Sat

/-- The selected suffix of the left half and the selected prefix of the right
half lie together in a single interval with a known capacity. -/
theorem preceding_bound {cs : List Nat} (known : CapsValid cs)
    {width leftMinimum : Nat} {s : Nat → Bool} (free : Free s (2*width))
    (left : leftMinimum ≤ count s 0 width) (start finish k : Nat)
    (front : start ≤ width) (back : finish ≤ width) (right : k ≤ count s width finish) :
    leftMinimum + k - bound cs (width-start+finish) ≤ count s 0 start := by
  have join : start + (width-start) = width := by omega
  have capacity := bound_sound known free start (width-start+finish) (by omega)
  have leftParts := count_append s 0 start (width-start)
  rw [Nat.zero_add, join] at leftParts
  have crossParts := count_append s start (width-start) finish
  rw [join] at crossParts
  omega

private def mixedRow (back front : CatalogueCNF.Row) : Option (CNF.Clause OpposedCNF.Atom) := do
  let r ← CatalogueCNF.normalize back
  let l ← CatalogueCNF.normalize front
  pure (OpposedCNF.embed true r ++ OpposedCNF.embed false l)

private theorem append_eval {α : Type} (a b : CNF.Clause α) (v : α → Bool) :
    (a ++ b).eval v = (a.eval v || b.eval v) := by
  induction a with
  | nil => simp [CNF.Clause.eval_nil]
  | cons literal rest ih =>
    simp only [List.cons_append, CNF.Clause.eval_cons, ih, Bool.or_assoc]

private theorem mixed_sound {width : Nat} {s : Nat → Bool} {back front : CatalogueCNF.Row}
    {row : CNF.Clause OpposedCNF.Atom} (same : mixedRow back front = some row)
    (live : CatalogueCNF.holds (fun i => s (width+i)) back = true ∨
      CatalogueCNF.holds (fun i => s (0+i)) front = true) :
    row.eval (OpposedCNF.value width s) = true := by
  cases br : CatalogueCNF.normalize back with
  | none => simp [mixedRow, br] at same
  | some r =>
    cases fr : CatalogueCNF.normalize front with
    | none => simp [mixedRow, br, fr] at same
    | some l =>
      have eq : OpposedCNF.embed true r ++ OpposedCNF.embed false l = row := by
        simpa [mixedRow, br, fr] using same
      rw [← eq, append_eval, OpposedCNF.embed_eval, OpposedCNF.embed_eval]
      change (r.eval (CatalogueCNF.atomValue (fun i => s (width+i))) ||
        l.eval (CatalogueCNF.atomValue (fun i => s (0+i)))) = true
      cases live with
      | inl h => simp [CatalogueCNF.normalize_sound br h]
      | inr h => simp [CatalogueCNF.normalize_sound fr h]

inductive Origin where
  | previous (o : OpposedCapacityCNF.Origin)
  | crossing (start finish k : Nat)
deriving Repr, DecidableEq

def legal (width : Nat) : Origin → Prop
  | .previous o => OpposedCapacityCNF.legal width o
  | .crossing a e _ => a ≤ width ∧ e ≤ width

def clause (cs : List Nat) (width leftMinimum rightMinimum : Nat) :
    Origin → Option (CNF.Clause OpposedCNF.Atom)
  | .previous o => OpposedCapacityCNF.clause cs width leftMinimum rightMinimum o
  | .crossing start finish k =>
    mixedRow [(CatalogueCNF.cutoff finish k,false)]
      [(CatalogueCNF.cutoff start (leftMinimum+k-bound cs (width-start+finish)),true)]

theorem clause_sound {capacities : List Nat} (known : CapsValid capacities)
    {width leftMinimum rightMinimum : Nat} {s : Nat → Bool}
    (free : Free s (2 * width)) (left : leftMinimum ≤ count s 0 width)
    (right : rightMinimum ≤ count s width width) (origin : Origin)
    (valid : legal width origin) {row : CNF.Clause OpposedCNF.Atom}
    (same : clause capacities width leftMinimum rightMinimum origin = some row) :
    row.eval (OpposedCNF.value width s) = true := by
  cases origin with
  | previous o => exact OpposedCapacityCNF.clause_sound known free left right o valid same
  | crossing start finish k =>
    apply mixed_sound same
    by_cases enough : k ≤ count s width finish
    · right
      have before := preceding_bound known free left start finish k valid.1 valid.2 enough
      simpa [CatalogueCNF.holds, CatalogueCNF.cutoff_value, CatalogueCNF.prefix_count,
        count_translate] using before
    · left
      simp [CatalogueCNF.holds, CatalogueCNF.cutoff_value, CatalogueCNF.prefix_count,
        count_translate, enough]

theorem incompatible_of_unsat {capacities : List Nat} (known : CapsValid capacities)
    {width leftMinimum rightMinimum : Nat} {formula : CNF Nat}
    (tags : Nat → OpposedCNF.Atom)
    (origins : ∀ row ∈ formula.clauses, ∃ origin original,
      legal width origin ∧
      clause capacities width leftMinimum rightMinimum origin = some original ∧
      original.Perm (row.map (fun literal => (tags literal.1, literal.2))))
    (unsat : formula.Unsat) {s : Nat → Bool} (free : Free s (2 * width))
    (left : leftMinimum ≤ count s 0 width) (right : rightMinimum ≤ count s width width) :
    False := by
  have satisfied : formula.eval (fun variable => OpposedCNF.value width s (tags variable)) =
      true := by
    apply Array.all_eq_true.mpr
    intro index inside
    let row := formula.clauses[index]
    obtain ⟨origin, original, valid, same, permutation⟩ := origins row (Array.getElem_mem inside)
    rw [OpposedCNF.decode_eval, ← OpposedCNF.eval_permutation permutation]
    exact clause_sound known free left right origin valid same
  have impossible := unsat (fun variable => OpposedCNF.value width s (tags variable))
  simp [satisfied] at impossible

#print axioms preceding_bound
#print axioms clause_sound
#print axioms incompatible_of_unsat
end Erdos142Interval90.CentralWindowCNF
