module
prelude
public import SortedTripleMask

@[expose] public section
namespace Erdos41.DepthSeventeenCatalogUpper

def row : List Nat := [0,3,18,26,43,107,161,263,420,766,933,1306,1614,2163,2717,3318,3747]

theorem row_b3 : PrefixTransplant.B3 (fun x => x∈row) :=
  SortedTripleMask.b3_of_pass row (by decide +kernel)

theorem increasing : row.Pairwise (· < ·) ∧ row.length=17 := by decide

theorem price : row.zipIdx.all (fun p =>
    decide (2048*p.1 ≤ 1659*(p.2+1)^3)) = true ∧
    row[15]? = some 3318 ∧
    2048*3318 = 1659*(16:Nat)^3 := by decide

end Erdos41.DepthSeventeenCatalogUpper
#print axioms Erdos41.DepthSeventeenCatalogUpper.row_b3
#print axioms Erdos41.DepthSeventeenCatalogUpper.price
