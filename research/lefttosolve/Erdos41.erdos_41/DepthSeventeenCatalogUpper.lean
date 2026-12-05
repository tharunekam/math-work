module
prelude
public import SortedTripleMask

@[expose] public section
namespace Erdos41.DepthSeventeenCatalogUpper

def row : List Nat := [0,1,4,27,38,59,171,238,389,749,1000,1299,1586,2158,2654,3311,3939]

theorem row_b3 : PrefixTransplant.B3 (fun x => x∈row) :=
  SortedTripleMask.b3_of_pass row (by decide +kernel)

theorem increasing : row.Pairwise (· < ·) ∧ row.length=17 := by decide

theorem price : row.zipIdx.all (fun p =>
    decide (4096*p.1 ≤ 3311*(p.2+1)^3)) = true ∧
    row[15]? = some 3311 ∧
    4096*3311 = 3311*(16:Nat)^3 := by decide

end Erdos41.DepthSeventeenCatalogUpper
#print axioms Erdos41.DepthSeventeenCatalogUpper.row_b3
#print axioms Erdos41.DepthSeventeenCatalogUpper.price
