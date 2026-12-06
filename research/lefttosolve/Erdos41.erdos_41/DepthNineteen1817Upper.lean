module
prelude
public import SortedTripleMask

@[expose] public section
namespace Erdos41.DepthNineteen1817Upper

def row : List Nat := [0,3,18,26,43,107,161,266,495,838,1188,1470,1994,2546,3022,3583,4445,5451,6124]

theorem row_b3 : PrefixTransplant.B3 (fun x => x∈row) :=
  SortedTripleMask.b3_of_pass row (by decide +kernel)

theorem increasing : row.Pairwise (· < ·) ∧ row.length=19 := by decide

theorem price : row.zipIdx.all (fun z =>
    decide (1944*z.1 ≤ 1817*(z.2+1)^3)) = true ∧
    row[17]? = some 5451 ∧ 1944*5451 = 1817*(18:Nat)^3 := by decide

end Erdos41.DepthNineteen1817Upper
#print axioms Erdos41.DepthNineteen1817Upper.row_b3
#print axioms Erdos41.DepthNineteen1817Upper.price
