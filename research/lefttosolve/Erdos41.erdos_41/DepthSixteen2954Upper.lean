module

prelude
public import SortedTripleMask

@[expose] public section
namespace Erdos41.DepthSixteen2954Upper

def row : List Nat := [0,3,4,26,38,66,137,295,348,660,810,1019,1561,1956,2410,2954]

private theorem checked : (SortedTripleMask.run 0
    ((SortedTripleMask.triples row).map List.sum)).isSome = true := by decide +kernel

theorem row_b3 : PrefixTransplant.B3 (fun x => x ∈ row) :=
  SortedTripleMask.b3_of_pass row checked

theorem increasing : row.Pairwise (· < ·) ∧ row.length = 16 := by decide

theorem cubic_deadlines : row.zipIdx.all (fun p =>
    decide (2048*p.1 ≤ 1477*(p.2+1)^3)) = true ∧
    row[15]? = some 2954 ∧ 2048*2954 = 1477*(16:Nat)^3 := by decide

end Erdos41.DepthSixteen2954Upper

#print axioms Erdos41.DepthSixteen2954Upper.row_b3
#print axioms Erdos41.DepthSixteen2954Upper.increasing
#print axioms Erdos41.DepthSixteen2954Upper.cubic_deadlines
