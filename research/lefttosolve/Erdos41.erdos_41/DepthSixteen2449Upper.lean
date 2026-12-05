module

prelude
public import SortedTripleMask

@[expose] public section
namespace Erdos41.DepthSixteen2449Upper

def row : List Nat := [0,1,4,27,38,59,168,270,381,667,849,1210,1524,1990,2449,2895]

private theorem checked : (SortedTripleMask.run 0
    ((SortedTripleMask.triples row).map List.sum)).isSome = true := by decide +kernel

theorem row_b3 : PrefixTransplant.B3 (fun x => x ∈ row) :=
  SortedTripleMask.b3_of_pass row checked

theorem increasing : row.Pairwise (· < ·) ∧ row.length = 16 := by decide

theorem cubic_deadlines : row.zipIdx.all (fun p =>
    decide (3375*p.1 ≤ 2449*(p.2+1)^3)) = true ∧
    row[14]? = some 2449 ∧ 3375*2449 = 2449*(15:Nat)^3 := by decide

end Erdos41.DepthSixteen2449Upper

#print axioms Erdos41.DepthSixteen2449Upper.row_b3
#print axioms Erdos41.DepthSixteen2449Upper.increasing
#print axioms Erdos41.DepthSixteen2449Upper.cubic_deadlines
