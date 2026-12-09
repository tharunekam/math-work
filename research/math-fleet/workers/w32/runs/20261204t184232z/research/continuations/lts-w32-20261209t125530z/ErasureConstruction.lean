import Mathlib

namespace Fleet661

/-- Research only: an erased pin realizes two actual equalities through adjacent
quarter-turns, provided the target coordinates obey the indicated linear equation. -/
theorem orbit_erasure_two_equalities (x y c d P L : ℝ)
    (h : c*(x+y)+d*(y-x) = (P-L)*(x^2+y^2)) :
    ((P*x-(c+L*(x+y)))^2+(P*y-(d+L*(y-x)))^2 =
      ((P*x-c)^2+(P*y-d)^2) ∧
    ((P*x+(d+L*(y-x)))^2+(P*y-(c+L*(x+y)))^2 =
      ((P*x+d)^2+(P*y-c)^2) := by
  constructor
  · have he :
        ((P*x-(c+L*(x+y)))^2+(P*y-(d+L*(y-x)))^2) -
        ((P*x-c)^2+(P*y-d)^2) =
          2*L*(c*(x+y)+d*(y-x)-(P-L)*(x^2+y^2)) := by ring
    rw [h, sub_self, mul_zero] at he
    exact sub_eq_zero.mp he
  · have he :
        ((P*x+(d+L*(y-x)))^2+(P*y-(c+L*(x+y)))^2) -
        ((P*x+d)^2+(P*y-c)^2) =
          2*L*(c*(x+y)+d*(y-x)-(P-L)*(x^2+y^2)) := by ring
    rw [h, sub_self, mul_zero] at he
    exact sub_eq_zero.mp he

end Fleet661
