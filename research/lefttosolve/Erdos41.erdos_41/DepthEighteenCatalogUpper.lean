module
prelude
public import SortedTripleMask

@[expose] public section
namespace Erdos41.DepthEighteenCatalogUpper

def row : List Nat := [0,3,4,26,38,66,145,232,368,555,1029,1379,1638,2222,2867,3402,4310,5136]

theorem row_b3 : PrefixTransplant.B3 (fun x => x∈row) :=
  SortedTripleMask.b3_of_pass row (by decide +kernel)

theorem increasing : row.Pairwise (· < ·) ∧ row.length=18 := by decide

theorem price : row.zipIdx.all (fun p =>
    decide (243*p.1 ≤ 214*(p.2+1)^3)) = true ∧
    row[17]? = some 5136 ∧ 243*5136 = 214*(18:Nat)^3 := by decide

end Erdos41.DepthEighteenCatalogUpper
#print axioms Erdos41.DepthEighteenCatalogUpper.row_b3
#print axioms Erdos41.DepthEighteenCatalogUpper.price
