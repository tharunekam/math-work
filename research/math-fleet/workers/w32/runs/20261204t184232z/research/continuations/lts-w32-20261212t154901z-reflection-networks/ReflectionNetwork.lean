import Mathlib

namespace Fleet661ReflectionNetwork

/-- Multiplying a normal by a factor of real part one preserves the
    reciprocal pin equation at the conjugate of the remaining product. -/
theorem subset_pin_incidence (x y k : ℤ) :
    (x-k*y)*x - (y+k*x)*(-y) = x^2+y^2 := by ring

/-- The explicit reflected mate c = -v * conjugate b has norm N(v)N(b). -/
theorem explicit_mate_norm (vx vy bx by : ℤ) :
    (-(vx*bx+vy*by))^2 + (vx*by-vy*bx)^2 =
      (vx^2+vy^2)*(bx^2+by^2) := by ring

/-- The affine progression of Gaussian factors for gamma = 19+12i. -/
theorem factor_progression (t : ℤ) :
    19*(-5+24*t)-12*(-8+38*t)=1 ∧
    19*(-8+38*t)+12*(-5+24*t)=-212+1010*t := by
  constructor <;> ring

theorem factor_norm_progression (t : ℤ) :
    (-5+24*t)^2+(-8+38*t)^2 = 89-848*t+2020*t^2 := by ring

/-- At a fresh split prime the reduced mixed label is a nonzero
    constant divided by the relative-unit product. -/
theorem reciprocal_fingerprint_lock {F : Type*} [Field F] (c x y : F)
    (hc : c ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (he : c/x=c/y) : x=y := by
  have h := (div_eq_div_iff hx hy).mp he
  have hz : c*(y-x)=0 := by linear_combination h
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hc)).symm

/-- Distinct radial intervals force distinct attained distances. -/
theorem separated_radial_intervals (r s t d e : ℝ)
    (hd : s-r ≤ d) (he : e ≤ t+r)
    (hsep : t+r < s-r) : e < d :=
  lt_of_le_of_lt he (lt_of_lt_of_le hsep hd)

end Fleet661ReflectionNetwork
