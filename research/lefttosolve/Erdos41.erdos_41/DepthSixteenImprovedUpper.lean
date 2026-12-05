module

prelude
public import SortedTripleMask

@[expose] public section
namespace Erdos41.DepthSixteenImprovedUpper

def row : List Nat := [0,4,7,22,68,81,179,291,438,555,962,1210,1600,1799,2482,3004]

private theorem checked : (SortedTripleMask.run 0
    ((SortedTripleMask.triples row).map List.sum)).isSome = true := by decide +kernel

theorem row_b3 : PrefixTransplant.B3 (fun x => x ∈ row) :=
  SortedTripleMask.b3_of_pass row checked

theorem increasing : row.Pairwise (· < ·) ∧ row.length = 16 := by decide

theorem cubic_deadlines : row.zipIdx.all (fun p =>
    decide (3375*p.1 ≤ 2482*(p.2+1)^3)) = true ∧
    row[14]? = some 2482 ∧ 3375*2482 = 2482*(15:Nat)^3 := by decide

end Erdos41.DepthSixteenImprovedUpper

#print axioms Erdos41.DepthSixteenImprovedUpper.row_b3
#print axioms Erdos41.DepthSixteenImprovedUpper.increasing
#print axioms Erdos41.DepthSixteenImprovedUpper.cubic_deadlines
