module
prelude
public import SortedTripleMask

@[expose] public section
namespace Erdos41.DepthNineteenCatalogUpper

def row : List Nat := [0,3,18,26,43,107,161,263,653,904,995,1586,2022,2378,3181,3578,4419,5048,6202]

theorem row_b3 : PrefixTransplant.B3 (fun x => x∈row) :=
  SortedTripleMask.b3_of_pass row (by decide +kernel)

theorem increasing : row.Pairwise (· < ·) ∧ row.length=19 := by decide

theorem price : row.zipIdx.all (fun p =>
    decide (3375*p.1 ≤ 3181*(p.2+1)^3)) = true ∧
    row[14]? = some 3181 ∧ 3375*3181 = 3181*(15:Nat)^3 := by decide

end Erdos41.DepthNineteenCatalogUpper
#print axioms Erdos41.DepthNineteenCatalogUpper.row_b3
#print axioms Erdos41.DepthNineteenCatalogUpper.price
