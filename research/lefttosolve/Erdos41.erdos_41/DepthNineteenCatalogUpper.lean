module
prelude
public import SortedTripleMask

@[expose] public section
namespace Erdos41.DepthNineteenCatalogUpper

def row : List Nat := [0,3,18,26,43,107,161,263,496,619,883,1635,1800,2531,3075,3624,4317,5543,6330]

theorem row_b3 : PrefixTransplant.B3 (fun x => x∈row) :=
  SortedTripleMask.b3_of_pass row (by decide +kernel)

theorem increasing : row.Pairwise (· < ·) ∧ row.length=19 := by decide

theorem price : row.zipIdx.all (fun p =>
    decide (5832*p.1 ≤ 5543*(p.2+1)^3)) = true ∧
    row[17]? = some 5543 ∧ 5832*5543 = 5543*(18:Nat)^3 := by decide

end Erdos41.DepthNineteenCatalogUpper
#print axioms Erdos41.DepthNineteenCatalogUpper.row_b3
#print axioms Erdos41.DepthNineteenCatalogUpper.price
