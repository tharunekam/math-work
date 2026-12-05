module
prelude
public import SortedTripleMask

@[expose] public section
namespace Erdos41.DepthEighteenCatalogUpper

def row : List Nat := [0,4,7,27,32,93,137,212,355,500,667,1121,1540,2389,3039,3619,4328,5055]

theorem row_b3 : PrefixTransplant.B3 (fun x => x∈row) :=
  SortedTripleMask.b3_of_pass row (by decide +kernel)

theorem increasing : row.Pairwise (· < ·) ∧ row.length=18 := by decide

theorem price : row.zipIdx.all (fun p =>
    decide (1125*p.1 ≤ 1013*(p.2+1)^3)) = true ∧
    row[14]? = some 3039 ∧ 1125*3039 = 1013*(15:Nat)^3 := by decide

end Erdos41.DepthEighteenCatalogUpper
#print axioms Erdos41.DepthEighteenCatalogUpper.row_b3
#print axioms Erdos41.DepthEighteenCatalogUpper.price
