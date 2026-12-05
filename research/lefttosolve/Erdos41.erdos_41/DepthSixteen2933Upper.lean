module

prelude
public import SortedTripleMask

@[expose] public section
namespace Erdos41.DepthSixteen2933Upper

def row : List Nat := [0,1,8,31,52,87,128,337,356,512,922,1231,1550,1901,2322,2933]

private theorem checked : (SortedTripleMask.run 0
    ((SortedTripleMask.triples row).map List.sum)).isSome = true := by decide +kernel

theorem row_b3 : PrefixTransplant.B3 (fun x => x ∈ row) :=
  SortedTripleMask.b3_of_pass row checked

theorem increasing : row.Pairwise (· < ·) ∧ row.length = 16 := by decide

theorem cubic_deadlines : row.zipIdx.all (fun p =>
    decide (4096*p.1 ≤ 2933*(p.2+1)^3)) = true ∧
    row[15]? = some 2933 ∧ 4096*2933 = 2933*(16:Nat)^3 := by decide

end Erdos41.DepthSixteen2933Upper

#print axioms Erdos41.DepthSixteen2933Upper.row_b3
#print axioms Erdos41.DepthSixteen2933Upper.increasing
#print axioms Erdos41.DepthSixteen2933Upper.cubic_deadlines
