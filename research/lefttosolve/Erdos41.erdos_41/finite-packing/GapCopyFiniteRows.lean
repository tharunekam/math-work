module
prelude
public import GapCoverCore
public import Init.Data.List.Nat.Range

@[expose] public section
namespace Erdos41.GapCopyFiniteRows
open PositiveGapWord

def Explains (P : Nat → Prop) (L : Nat) (shifts : List Int) (errors : List Edge) : Prop :=
  (∀s∈shifts,s≠0) ∧ ∀a,P a → ∀b,P b → 1≤b → b<a → a≤L →
    (a,b)∈errors ∨ ∃s∈shifts,Occurs P ((a:Int)-b+s)

/-- A single explanation controls every finite subrow, in arbitrary input order. -/
theorem bound (P : Nat → Prop) (hP : ListTripleBridge.Unique P)
    (L h : Nat) (shifts : List Int) (errors : List Edge)
    (k : shifts.length≤h) (q : errors.length≤h^2) (cover : Explains P L shifts errors)
    (row : List Nat) (nd : row.Nodup) (valid : ∀x∈row,P x ∧ 1≤x ∧ x≤L) :
    row.length≤4*h+1 := by
  classical
  let xs := (List.range (L+1)).filter fun x => decide (1≤x ∧ P x)
  have inc : xs.Pairwise (·<·) := List.pairwise_lt_range.sublist List.filter_sublist
  have mem (x : Nat) : x∈xs ↔ P x ∧ 1≤x ∧ x≤L := by
    simp only [xs,List.mem_filter,List.mem_range,decide_eq_true_eq]
    omega
  have sub : row⊆xs := fun x hx => (mem x).mpr (valid x hx)
  apply Nat.le_trans (nd.length_le_of_subset sub)
  apply GapCoverCore.rank k q
  apply GapDictionaryBudget.bound hP xs inc (fun x hx => ((mem x).mp hx).1) shifts cover.1 errors
  intro e he
  obtain ⟨a,b,lt⟩ := (GapCoverCore.pair_mem xs inc e).mp he
  have u := (mem e.1).mp a
  have v := (mem e.2).mp b
  exact cover.2 e.1 u.1 e.2 v.1 v.2.1 lt u.2.2

end Erdos41.GapCopyFiniteRows
#print axioms Erdos41.GapCopyFiniteRows.bound
