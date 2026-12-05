module

prelude
public import SortedTripleMask

@[expose] public section
namespace Erdos41.DepthSixteenUpper

def row : List Nat := [0,4,5,23,44,55,169,261,505,639,893,1334,1660,2074,2393,3175]

private theorem checked : (SortedTripleMask.run 0
    ((SortedTripleMask.triples row).map List.sum)).isSome = true := by decide +kernel

theorem row_b3 : PrefixTransplant.B3 (fun x => x ∈ row) :=
  SortedTripleMask.b3_of_pass row checked

theorem increasing : row.Pairwise (· < ·) ∧ row.length = 16 := by decide

theorem cubic_deadlines : row.zipIdx.all (fun p =>
    decide (4096*p.1 ≤ 3175*(p.2+1)^3)) = true ∧
    row[15]? = some 3175 ∧ 4096*3175 = 3175*(16:Nat)^3 := by decide

end Erdos41.DepthSixteenUpper

#print axioms Erdos41.DepthSixteenUpper.row_b3
#print axioms Erdos41.DepthSixteenUpper.increasing
#print axioms Erdos41.DepthSixteenUpper.cubic_deadlines
