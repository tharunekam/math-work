import Mathlib

namespace W32OrientationSieve

-- Elementary algebraic interfaces; the analytic sieve is NOT formalized here.
theorem norm_two_block (a b x y u v : ℤ) :
    (a*x-b*y+a*u+b*v)^2+(a*y+b*x+a*v-b*u)^2 =
      (a^2+b^2)*(x^2+y^2+u^2+v^2) +
      2*((a^2-b^2)*(x*u+y*v)-2*a*b*(y*u-x*v)) := by ring

theorem small_kernel (x y : ℤ) (h : x^2+y^2 < 4) :
    -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 := by
  have bound (z : ℤ) (hz : z^2 < 4) : -1 ≤ z ∧ z ≤ 1 := by
    constructor
    · by_contra! hn
      have hp : 0 ≤ (-z-2)*(-z+2) := mul_nonneg (by omega) (by omega)
      nlinarith only [hp,hz]
    · by_contra! hn
      have hp : 0 ≤ (z-2)*(z+2) := mul_nonneg (by omega) (by omega)
      nlinarith only [hp,hz]
  have hx : x^2 < 4 := by nlinarith only [h,sq_nonneg y]
  have hy : y^2 < 4 := by nlinarith only [h,sq_nonneg x]
  exact ⟨(bound x hx).1,(bound x hx).2,(bound y hy).1,(bound y hy).2⟩

theorem exponent_choices (e : ℕ) : e+1 ≤ 2^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ]
    omega

theorem one_component (e a b : ℕ) (hs : a+b=e) (ha : a=0) : b=e := by omega

theorem discriminant (x y u v : ℤ) :
    (x^2+y^2+u^2+v^2)^2-4*((x*u+y*v)^2+(y*u-x*v)^2) =
    (x^2+y^2-u^2-v^2)^2 := by ring

end W32OrientationSieve

#print axioms W32OrientationSieve.norm_two_block
#print axioms W32OrientationSieve.small_kernel
#print axioms W32OrientationSieve.exponent_choices
#print axioms W32OrientationSieve.one_component
#print axioms W32OrientationSieve.discriminant
