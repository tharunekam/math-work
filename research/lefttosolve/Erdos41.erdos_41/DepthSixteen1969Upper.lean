module

prelude
public import SortedTripleMask

@[expose] public section
namespace Erdos41.DepthSixteen1969Upper

def row : List Nat := [0,1,8,31,51,146,223,366,383,645,871,1190,1437,1969,2263,2926]

private theorem checked : (SortedTripleMask.run 0
    ((SortedTripleMask.triples row).map List.sum)).isSome = true := by decide +kernel

theorem row_b3 : PrefixTransplant.B3 (fun x => x ∈ row) :=
  SortedTripleMask.b3_of_pass row checked

theorem increasing : row.Pairwise (· < ·) ∧ row.length = 16 := by decide

theorem cubic_deadlines : row.zipIdx.all (fun p =>
    decide (2744*p.1 ≤ 1969*(p.2+1)^3)) = true ∧
    row[13]? = some 1969 ∧ 2744*1969 = 1969*(14:Nat)^3 := by decide

end Erdos41.DepthSixteen1969Upper

#print axioms Erdos41.DepthSixteen1969Upper.row_b3
#print axioms Erdos41.DepthSixteen1969Upper.increasing
#print axioms Erdos41.DepthSixteen1969Upper.cubic_deadlines
