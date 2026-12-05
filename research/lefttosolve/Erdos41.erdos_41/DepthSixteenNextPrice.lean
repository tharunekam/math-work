module

prelude
public import Init

@[expose] public section
namespace Erdos41.DepthSixteen

private theorem leastNextPrice : (List.range 17).all (fun i : Nat =>
    decide (1739*i^3 ≤ 2744*((154*i^3)/243+1))) = true := by decide

/-- On the first sixteen integer coordinates, passing 154/243 forces at least 1739/2744. -/
theorem next_possible_price {i x : Nat} (hi : i ≤ 16) (h : 154*i^3 < 243*x) :
    1739*i^3 ≤ 2744*x := by
  have mem : i ∈ List.range 17 := List.mem_range.mpr (by omega)
  have first := of_decide_eq_true (List.all_eq_true.mp leastNextPrice i mem)
  have below : (154*i^3)/243 < x := (Nat.div_lt_iff_lt_mul (by decide : 0<243)).mpr (by
    simpa [Nat.mul_comm] using h)
  exact Nat.le_trans first (Nat.mul_le_mul_left 2744 below)

end Erdos41.DepthSixteen
#print axioms Erdos41.DepthSixteen.next_possible_price
