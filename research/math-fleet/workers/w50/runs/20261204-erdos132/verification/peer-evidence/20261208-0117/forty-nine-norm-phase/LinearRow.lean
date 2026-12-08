import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace Erdos132.F49Lift

/-- Integer representatives of an unramified, prescribed squared norm modulo 49
satisfy the displayed first-order linear equation modulo 7. -/
theorem linear_row {x y u v h r q : ℤ}
    (residue : x^2 + y^2 - h = 7*q)
    (lift : (49 : ℤ) ∣ (x+7*u)^2 + (y+7*v)^2 - (h+7*r)) :
    (7 : ℤ) ∣ 2*(x*u+y*v)-r+q := by
  obtain ⟨k, hk⟩ := lift
  refine ⟨k - (u^2+v^2), ?_⟩
  have eqn : 7*(2*(x*u+y*v)-r+q-7*(k-(u^2+v^2)))=0 := by
    linear_combination hk - residue
  exact sub_eq_zero.mp ((mul_eq_zero.mp eqn).resolve_left (by norm_num))

end Erdos132.F49Lift

#print axioms Erdos132.F49Lift.linear_row
