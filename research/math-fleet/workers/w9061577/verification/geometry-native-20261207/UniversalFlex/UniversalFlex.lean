import Mathlib

namespace W9061577.UniversalFlex

def cubicTail (n y : ℚ) : ℚ := y^3 - y + n
def mid (n y : ℚ) : ℚ := 3*y^4 - 6*y^2 + 12*n*y - 1
def tail (n y : ℚ) : ℚ := 9*n*y - 3*y^2 - 1
def quartic (n y : ℚ) : ℚ := (y^2 + 1)^2 - 8*n*y

/-- The flex equations eliminate both primitive slope parameters. -/
theorem quadratic_of_flex {a b n x y : ℚ}
    (curve : a*x^3 - y^3 - b*x + y - n = 0)
    (hessian : 3*a*x*y*(b*x-y+3*n) - a*x + b^2*y = 0) :
    4*y*(b*x)^2 + mid n y*(b*x) + cubicTail n y*tail n y = 0 := by
  unfold mid cubicTail tail
  linear_combination x^2*hessian - (3*y*(b*x-y+3*n)-1)*curve

theorem discriminant_factor (n y : ℚ) :
    (mid n y)^2-16*y*cubicTail n y*tail n y = (3*y^2-1)^2*quartic n y := by
  unfold mid cubicTail tail quartic
  ring

theorem square_of_quadratic {n y s : ℚ}
    (h : 4*y*s^2 + mid n y*s + cubicTail n y*tail n y = 0) :
    (8*y*s + mid n y)^2 = (3*y^2-1)^2*quartic n y := by
  linear_combination 16*y*h + discriminant_factor n y

/-- Away from the vanishing denominator the eliminated quartic has a rational point. -/
theorem quartic_point {n y s : ℚ} (hn : 3*y^2-1 ≠ 0)
    (h : 4*y*s^2 + mid n y*s + cubicTail n y*tail n y = 0) :
    ((8*y*s+mid n y)/(3*y^2-1))^2 = quartic n y := by
  rw [div_pow, div_eq_iff (pow_ne_zero _ hn)]
  simpa only [mul_comm] using square_of_quadratic h

/-- The same rational elliptic curve receives the flexes of every primitive slope. -/
theorem elliptic_point_of_quartic {n y k : ℚ} (h : k^2 = quartic n y) :
    let w := (k+y^2+1)/2
    (w*y - n)^2 = w^3 - w^2 + n^2 := by
  dsimp
  unfold quartic at h
  linear_combination -(k+y^2+1)/8*h

theorem flex_denominator_nonzero (y : ℚ) : 3*y^2-1 ≠ 0 := by
  intro h
  have h3 : ¬ IsSquare (3 : ℕ) := (by decide : Nat.Prime 3).not_isSquare
  apply h3
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨3*y, ?_⟩
  push_cast
  nlinarith

/-- A point at infinity cannot be a flex for any strictly positive pair of slopes. -/
theorem no_flex_at_infinity {u v x y : ℚ} (hu : 0 < u) (hv : 0 < v)
    (pt : x ≠ 0 ∨ y ≠ 0)
    (curve : (u^3+v^3)*x^3-y^3=0) :
    3*(u^3+v^3)*x*y*((u+v)*x-y) ≠ 0 := by
  have ha : 0 < u^3+v^3 := by positivity
  have hx : x ≠ 0 := by
    intro z
    subst x
    simp at curve
    exact pt.elim (fun h => h rfl) (fun h => h curve)
  have hy : y ≠ 0 := by
    intro z
    subst y
    simp [ha.ne', hx] at curve
  intro h
  have eq : (u+v)*x=y := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha.ne') hx) hy))
  rw [← eq, mul_pow, ← sub_mul] at curve
  have ab := (mul_eq_zero.mp curve).resolve_right (pow_ne_zero 3 hx)
  nlinarith [mul_pos (mul_pos hu hv) (add_pos hu hv)]

theorem elliptic_point_of_affine_flex {a b n x y : ℚ}
    (curve : a*x^3 - y^3 - b*x + y - n = 0)
    (hessian : 3*a*x*y*(b*x-y+3*n) - a*x + b^2*y = 0) :
    let k := (8*y*(b*x)+mid n y)/(3*y^2-1)
    let w := (k+y^2+1)/2
    (w*y - n)^2 = w^3 - w^2 + n^2 :=
  elliptic_point_of_quartic (quartic_point (flex_denominator_nonzero y) (quadratic_of_flex curve hessian))

end W9061577.UniversalFlex
