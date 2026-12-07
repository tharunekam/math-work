import Mathlib

namespace Fleet661

/-- Research-only: equality at two different row offsets forces the midpoint identity. -/
theorem multilevel_fold_same_column (v t u : ℝ)
    (hne : t ≠ u) (h : (v+t)^2 = (v+u)^2) :
    2*v = -(t+u) := by
  have hp : (t-u)*(2*v+t+u) = 0 := by nlinarith [h]
  rcases mul_eq_zero.mp hp with hz | hz
  · exact False.elim (hne (sub_eq_zero.mp hz))
  · linarith

/-- The horizontal constants cancel between two equalities. -/
theorem multilevel_fold_two_collisions (x y v w t t' u u' : ℝ)
    (h : x^2+(v+t)^2 = y^2+(w+u)^2)
    (h' : x^2+(v+t')^2 = y^2+(w+u')^2) :
    2*(t-t')*v-2*(u-u')*w = (u^2-u'^2)-(t^2-t'^2) := by
  nlinarith [h,h']

/-- Integer row spacing version of the same cancellation. -/
theorem multilevel_fold_integer_cancel (x y v w c t t' u u' : ℤ)
    (hc : c ≠ 0)
    (h : x^2+(v+c*t)^2 = y^2+(w+c*u)^2)
    (h' : x^2+(v+c*t')^2 = y^2+(w+c*u')^2) :
    2*((t-t')*v-(u-u')*w) = c*((u^2-u'^2)-(t^2-t'^2)) := by
  have hp : c*(2*((t-t')*v-(u-u')*w)-c*((u^2-u'^2)-(t^2-t'^2))) = 0 := by
    nlinarith [h,h']
  rcases mul_eq_zero.mp hp with hz | hz
  · exact False.elim (hc hz)
  · exact sub_eq_zero.mp hz

/-- A split-coordinate congruence gives an actual norm divisor in any commutative ring. -/
theorem multilevel_fold_split_norm {R : Type*} [CommRing R]
    (i x y : R) (hi : i^2 = -1) (hy : y = i*x) :
    x^2+y^2 = 0 := by
  rw [hy, mul_pow, hi]
  ring

/-- Two monic shifted squares with equal linear coefficient have equal horizontal squares
    if their constant coefficients agree. -/
theorem multilevel_fold_polynomial_labels (x y v w : ℝ)
    (h₁ : 2*v = 2*w) (h₂ : x^2+v^2 = y^2+w^2) :
    v = w ∧ x^2 = y^2 := by
  have hv : v = w := by linarith
  constructor
  · exact hv
  · rw [hv] at h₂
    linarith

end Fleet661
