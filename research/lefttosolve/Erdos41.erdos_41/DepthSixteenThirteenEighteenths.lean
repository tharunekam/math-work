module

prelude
public import SortedTripleMask

@[expose] public section
namespace Erdos41.DepthSixteenThirteenEighteenths

def row : List Nat := [0,4,5,21,44,156,243,343,397,608,728,1198,1465,1892,2423,2945]

private theorem checked : (SortedTripleMask.run 0
    ((SortedTripleMask.triples row).map List.sum)).isSome = true := by decide +kernel

theorem row_b3 : PrefixTransplant.B3 (fun x => x ∈ row) :=
  SortedTripleMask.b3_of_pass row checked

theorem increasing : row.Pairwise (· < ·) ∧ row.length = 16 := by decide

theorem cubic_deadlines : row.zipIdx.all (fun p =>
    decide (18*p.1 ≤ 13*(p.2+1)^3)) = true ∧
    row[5]? = some 156 ∧ 18*156 = 13*(6:Nat)^3 := by decide

end Erdos41.DepthSixteenThirteenEighteenths

#print axioms Erdos41.DepthSixteenThirteenEighteenths.row_b3
#print axioms Erdos41.DepthSixteenThirteenEighteenths.increasing
#print axioms Erdos41.DepthSixteenThirteenEighteenths.cubic_deadlines
