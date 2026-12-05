module

prelude
public import SortedTripleMask

@[expose] public section
namespace Erdos41.DepthSixteenRank14Upper

def row : List Nat := [0,3,7,22,68,104,113,289,523,558,852,1208,1577,2004,2350,2907]

private theorem checked : (SortedTripleMask.run 0
    ((SortedTripleMask.triples row).map List.sum)).isSome = true := by decide +kernel

theorem row_b3 : PrefixTransplant.B3 (fun x => x ∈ row) :=
  SortedTripleMask.b3_of_pass row checked

theorem increasing : row.Pairwise (· < ·) ∧ row.length = 16 := by decide

theorem cubic_deadlines : row.zipIdx.all (fun p =>
    decide (686*p.1 ≤ 501*(p.2+1)^3)) = true ∧
    row[13]? = some 2004 ∧ 686*2004 = 501*(14:Nat)^3 := by decide

end Erdos41.DepthSixteenRank14Upper

#print axioms Erdos41.DepthSixteenRank14Upper.row_b3
#print axioms Erdos41.DepthSixteenRank14Upper.increasing
#print axioms Erdos41.DepthSixteenRank14Upper.cubic_deadlines
