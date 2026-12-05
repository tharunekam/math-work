import DivisorFilter

/-! A necessary cubic lower bound on the input in the nonexceptional
equal-square-class branch. All coefficient gaps and square classes are variable. -/
namespace SixInputs.GapSieve

/-- With positive coefficient `a`, gap `d`, and input `x`, if the two
factors have common class `s` dividing `d` and the difference of their
square roots has `s*(v-u)^2 > 4`, then `64*s*a^3 < d^6*x`. -/
theorem cubic_input_bound (a d q x s u v : Int)
    (ha : 0 < a) (hs : 0 < s) (hq : 0 < q) (hu0 : 0 < u)
    (huv : u < v) (hd : d = s*q)
    (hu : a*x+1 = s*u^2) (hv : (a+d)*x+1 = s*v^2)
    (hn : 4 < s*(v-u)^2) :
    64*s*a^3 < d^6*x := by
  let h := v-u
  let k := v+u
  let t := (4*a+2*d)*h-d*k
  have hp : 0 < h := by dsimp [h]; omega
  have hk : 0 < k := by dsimp [k]; omega
  have hdk : 0 < d := hd ▸ Int.mul_pos hs hq
  have H : q*(s*h^2-4) = k*t := divisor_identity a d q x s u v (by omega) hd hu hv
  have hl : 0 < q*(s*h^2-4) := Int.mul_pos hq (by dsimp [h]; omega)
  have ht : 1 ≤ t := by
    by_cases hh : 1 ≤ t
    · exact hh
    · have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hk) (show t ≤ 0 by omega)
      omega
  have hkt : k ≤ k*t := by
    simpa using Int.mul_le_mul_of_nonneg_left ht (Int.le_of_lt hk)
  have small : k < d*h^2 := by
    have eqn : q*(s*h^2-4) = d*h^2-4*q := by rw [hd]; grind
    omega
  have hless : 4*a*h < d*k := by
    have diff : 0 < k^2 - (k-h)^2 := by
      have p : 0 < h*(2*k-h) := Int.mul_pos hp (by dsimp [h,k]; omega)
      grind
    have p := Int.mul_pos hdk diff
    have sum_eq : 4*a*h*k = d*(k-h)^2 - 4*q := by
      have hdiff : d*x = s*h*k := factor_difference a d x s u v hu hv
      have hqx : q*x = h*k := by apply Int.eq_of_mul_eq_mul_left (by omega : s ≠ 0); grind
      have hh : q*(s*u^2-1) = a*(h*k) := by rw [← hqx, ← hu]; grind
      dsimp [h,k] at *
      grind
    have xlt : (4*a*h)*k < (d*k)*k := by grind
    exact Int.lt_of_mul_lt_mul_right xlt (Int.le_of_lt hk)
  have hA : 4*a < d^2*h := by
    have p := Int.mul_lt_mul_of_pos_left small hdk
    have z : (4*a)*h < (d^2*h)*h := by grind
    exact Int.lt_of_mul_lt_mul_right z (Int.le_of_lt hp)
  have hB : 4*s*a*h^2 < d^2*x := by
    have p := Int.mul_lt_mul_of_pos_left hless (Int.mul_pos hs hp)
    have hdiff : d*x = s*h*k := factor_difference a d x s u v hu hv
    calc
      4*s*a*h^2 < (s*h)*(d*k) := by grind
      _ = d*(s*h*k) := by grind
      _ = d^2*x := by rw [← hdiff]; grind
  have squared : (4*a)*(4*a) < (d^2*h)*(d^2*h) := by
    calc
      (4*a)*(4*a) < (d^2*h)*(4*a) := Int.mul_lt_mul_of_pos_right hA (by omega)
      _ < (d^2*h)*(d^2*h) := Int.mul_lt_mul_of_pos_left hA (by omega)
  have product_pos : 0 < 4*s*a := Int.mul_pos (by omega) ha
  have d4pos : 0 < d^4 := by
    have := Int.mul_pos hdk hdk
    have := Int.mul_pos this this
    grind
  have p₁ := Int.mul_lt_mul_of_pos_left squared product_pos
  have p₂ := Int.mul_lt_mul_of_pos_left hB d4pos
  grind

#print axioms cubic_input_bound
end SixInputs.GapSieve
