module

prelude
public import SortedTripleMask

@[expose] public section

namespace Erdos41.Optimal14Depth19Upper

/-- A nineteen-entry extension of the normalized depth-fourteen optimal row. -/
def row : List Nat := [0,1,4,26,38,83,126,300,393,546,769,1007,1297,1566,3313,3722,5090,5665,7016]

private theorem checked : (SortedTripleMask.run 0
    ((SortedTripleMask.triples row).map List.sum)).isSome=true := by decide +kernel

theorem row_b3 : PrefixTransplant.B3 (fun x => x ∈ row) :=
  SortedTripleMask.b3_of_pass row checked

theorem increasing : row.Pairwise (· < ·) ∧ row.length=19 := by decide

/-- Every one-based position satisfies the deadline, with the exact ratio
5090/4913 attained at one-based position 17. -/
theorem cubic_deadlines : row.zipIdx.all (fun p =>
    decide (4913*p.1 ≤ 5090*(p.2+1)^3))=true ∧
    row[16]?=some 5090 ∧ 4913*5090=5090*(17:Nat)^3 := by decide

/-- The B₃ witness obeys the pointwise rational bound at every one-based
rank and attains it at rank 17. -/
theorem attained : PrefixTransplant.B3 (fun x => x ∈ row) ∧ row.length=19 ∧
    (∀ i : Fin 19, 4913*(row[i.val]?.getD 0) ≤ 5090*(i.val+1)^3) ∧
    4913*(row[16]?.getD 0)=5090*(17:Nat)^3 := by
  exact ⟨row_b3,increasing.2,by decide,by decide⟩

end Erdos41.Optimal14Depth19Upper
#print axioms Erdos41.Optimal14Depth19Upper.attained
#print axioms Erdos41.Optimal14Depth19Upper.row_b3
#print axioms Erdos41.Optimal14Depth19Upper.cubic_deadlines
