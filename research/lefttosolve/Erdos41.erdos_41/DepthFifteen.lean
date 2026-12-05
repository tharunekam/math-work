module

prelude
public import SortedTripleMask

@[expose] public section

namespace Erdos41.DepthFifteen

/-- A normalized fifteen-term row of cost 154/243. -/
def row : List Nat := [0,4,5,23,44,55,169,267,462,614,824,1056,1347,1719,2074]

private theorem checked : (SortedTripleMask.run 0
    ((SortedTripleMask.triples row).map List.sum)).isSome = true := by decide +kernel

theorem row_b3 : PrefixTransplant.B3 (fun x => x ∈ row) :=
  SortedTripleMask.b3_of_pass row checked

theorem increasing : row.Pairwise (· < ·) ∧ row.length = 15 := by decide

theorem cubic_deadlines : row.zipIdx.all (fun p =>
    decide (243*p.1 ≤ 154*(p.2+1)^3)) = true ∧
    row[8]? = some 462 ∧ 243*462 = 154*(9:Nat)^3 := by decide

end Erdos41.DepthFifteen

#print axioms Erdos41.DepthFifteen.row_b3
#print axioms Erdos41.DepthFifteen.increasing
#print axioms Erdos41.DepthFifteen.cubic_deadlines
