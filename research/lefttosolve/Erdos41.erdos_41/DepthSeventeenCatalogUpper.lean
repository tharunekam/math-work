module
prelude
public import SortedTripleMask

@[expose] public section
namespace Erdos41.DepthSeventeenCatalogUpper

def row : List Nat := [0,3,4,26,38,66,147,335,492,686,931,1377,1661,2070,2634,3225,3832]

theorem row_b3 : PrefixTransplant.B3 (fun x => x∈row) :=
  SortedTripleMask.b3_of_pass row (by decide +kernel)

theorem increasing : row.Pairwise (· < ·) ∧ row.length=17 := by decide

theorem price : row.zipIdx.all (fun p =>
    decide (64*p.1 ≤ 51*(p.2+1)^3)) = true ∧
    row[11]? = some 1377 ∧
    64*1377 = 51*(12:Nat)^3 := by decide

end Erdos41.DepthSeventeenCatalogUpper
#print axioms Erdos41.DepthSeventeenCatalogUpper.row_b3
#print axioms Erdos41.DepthSeventeenCatalogUpper.price
