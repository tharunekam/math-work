module
prelude
public import SortedTripleMask

@[expose] public section
namespace Erdos41.DepthSeventeenCatalogUpper

def row : List Nat := [0,3,8,26,43,107,161,272,517,550,997,1314,1645,2010,2219,3054,3718]

theorem row_b3 : PrefixTransplant.B3 (fun x => x∈row) :=
  SortedTripleMask.b3_of_pass row (by decide +kernel)

theorem increasing : row.Pairwise (· < ·) ∧ row.length=17 := by decide

theorem price : row.zipIdx.all (fun p =>
    decide (96*p.1 ≤ 73*(p.2+1)^3)) = true ∧
    row[11]? = some 1314 ∧
    96*1314 = 73*(12:Nat)^3 := by decide

end Erdos41.DepthSeventeenCatalogUpper
#print axioms Erdos41.DepthSeventeenCatalogUpper.row_b3
#print axioms Erdos41.DepthSeventeenCatalogUpper.price
