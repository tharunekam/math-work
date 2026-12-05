module

prelude
public import SortedTripleMask

@[expose] public section
namespace Erdos41.DepthSixteen395Upper

def row : List Nat := [0,3,18,26,43,107,160,263,386,602,874,1185,1495,1854,2292,2714]

private theorem checked : (SortedTripleMask.run 0
    ((SortedTripleMask.triples row).map List.sum)).isSome = true := by decide +kernel

theorem row_b3 : PrefixTransplant.B3 (fun x => x ∈ row) :=
  SortedTripleMask.b3_of_pass row checked

theorem increasing : row.Pairwise (· < ·) ∧ row.length = 16 := by decide

theorem cubic_deadlines : row.zipIdx.all (fun p =>
    decide (576*p.1 ≤ 395*(p.2+1)^3)) = true ∧
    row[11]? = some 1185 ∧ 576*1185 = 395*(12:Nat)^3 := by decide

end Erdos41.DepthSixteen395Upper

#print axioms Erdos41.DepthSixteen395Upper.row_b3
#print axioms Erdos41.DepthSixteen395Upper.increasing
#print axioms Erdos41.DepthSixteen395Upper.cubic_deadlines
