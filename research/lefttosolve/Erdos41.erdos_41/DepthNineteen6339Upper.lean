module
prelude
public import SortedTripleMask

@[expose] public section
namespace Erdos41.DepthNineteen6339Upper

def row : List Nat := [0,3,8,26,43,107,161,267,502,541,1112,1398,2029,2418,2932,3718,4472,5160,6339]

theorem row_b3 : PrefixTransplant.B3 (fun x => x∈row) :=
  SortedTripleMask.b3_of_pass row (by decide +kernel)

theorem increasing : row.Pairwise (· < ·) ∧ row.length=19 := by decide

theorem price : row.zipIdx.all (fun z =>
    decide (6859*z.1 ≤ 6339*(z.2+1)^3)) = true ∧
    row[18]? = some 6339 ∧ 6859*6339 = 6339*(19:Nat)^3 := by decide

end Erdos41.DepthNineteen6339Upper
#print axioms Erdos41.DepthNineteen6339Upper.row_b3
#print axioms Erdos41.DepthNineteen6339Upper.price
