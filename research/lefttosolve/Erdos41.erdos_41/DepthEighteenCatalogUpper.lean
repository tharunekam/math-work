module
prelude
public import SortedTripleMask

@[expose] public section
namespace Erdos41.DepthEighteenCatalogUpper

def row : List Nat := [0,3,18,26,43,107,161,263,496,832,1139,1496,1844,2266,2764,3572,4293,5069]

theorem row_b3 : PrefixTransplant.B3 (fun x => x∈row) :=
  SortedTripleMask.b3_of_pass row (by decide +kernel)

theorem increasing : row.Pairwise (· < ·) ∧ row.length=18 := by decide

theorem price : row.zipIdx.all (fun p =>
    decide (4913*p.1 ≤ 4293*(p.2+1)^3)) = true ∧
    row[16]? = some 4293 ∧ 4913*4293 = 4293*(17:Nat)^3 := by decide

end Erdos41.DepthEighteenCatalogUpper
#print axioms Erdos41.DepthEighteenCatalogUpper.row_b3
#print axioms Erdos41.DepthEighteenCatalogUpper.price
