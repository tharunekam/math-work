module
prelude
public import SortedTripleMask

@[expose] public section
namespace Erdos41.DepthEighteenCatalogUpper

def row : List Nat := [0,3,4,26,38,66,145,232,384,621,1051,1327,1846,2179,2779,3617,4290,5040]

theorem row_b3 : PrefixTransplant.B3 (fun x => x∈row) :=
  SortedTripleMask.b3_of_pass row (by decide +kernel)

theorem increasing : row.Pairwise (· < ·) ∧ row.length=18 := by decide

theorem price : row.zipIdx.all (fun p =>
    decide (4096*p.1 ≤ 3617*(p.2+1)^3)) = true ∧
    row[15]? = some 3617 ∧ 4096*3617 = 3617*(16:Nat)^3 := by decide

end Erdos41.DepthEighteenCatalogUpper
#print axioms Erdos41.DepthEighteenCatalogUpper.row_b3
#print axioms Erdos41.DepthEighteenCatalogUpper.price
