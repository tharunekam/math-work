import Mathlib.Tactic

/-! An exact certificate for comparing cubic edit costs at every real clone ratio at least one. -/

namespace W390CubicDistance

def difference (d a b c A B C x : ℝ) : ℝ :=
  d*x^3+(a-A)*x^2+(b-B)*x+c-C

/-- Five linear inequalities between the coefficient vectors and a constant
term bound suffice to compare the cubics on the whole ray. -/
theorem nonnegative (d a b c A B C x : ℝ) (hd : 0 ≤ d) (hx : 1 ≤ x) (hc : C ≤ c)
    (at_one : A+B+C ≤ d+a+b+c) (at_one_derivative : 2*A+B ≤ 3*d+2*a+b)
    (middle : 8*A+5*B+3*C ≤ 12*d+8*a+5*b+3*c)
    (large_slope : A ≤ 4*d+a) (large_value : 2*A+B ≤ 4*d+2*a+b) :
    0 ≤ difference d a b c A B C x := by
  have constant : 0 ≤ c-C := sub_nonneg.mpr hc
  have slope : 0 ≤ 4*d+a-A := sub_nonneg.mpr large_slope
  have value : 0 ≤ 4*d+2*a+b-2*A-B := by linarith only [large_value]
  have expansion (y : ℝ) :
      difference d a b c A B C y =
        y*(d*(y-2)^2+(4*d+a-A)*(y-2)+(4*d+2*a+b-2*A-B))+(c-C) := by
    unfold difference
    ring
  have above (y : ℝ) (hy : 2 ≤ y) : 0 ≤ difference d a b c A B C y := by
    rw [expansion]
    have step : 0 ≤ y-2 := sub_nonneg.mpr hy
    have pos : 0 ≤ y := by linarith only [hy]
    exact add_nonneg (mul_nonneg pos (add_nonneg
      (add_nonneg (mul_nonneg hd (sq_nonneg _)) (mul_nonneg slope step)) value)) constant
  by_cases hlarge : 2 ≤ x
  · exact above x hlarge
  · have t : 0 ≤ x-1 := sub_nonneg.mpr hx
    have u : 0 ≤ 2-x := sub_nonneg.mpr (le_of_not_ge hlarge)
    have p : 0 ≤ difference d a b c A B C 1 := by
      unfold difference
      linarith only [at_one]
    have derivative : 0 ≤ 3*d+2*a+b-2*A-B := by linarith only [at_one_derivative]
    have beta : 0 ≤ 12*d+8*a+5*b+3*c-8*A-5*B-3*C := by linarith only [middle]
    have endp := above 2 (by norm_num)
    have formula : difference d a b c A B C x =
        difference d a b c A B C 1*(2-x)^3 +
        (3*difference d a b c A B C 1+(3*d+2*a+b-2*A-B))*(x-1)*(2-x)^2 +
        (12*d+8*a+5*b+3*c-8*A-5*B-3*C)*(x-1)^2*(2-x) +
        difference d a b c A B C 2*(x-1)^3 := by
      unfold difference
      ring
    rw [formula]
    exact add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg p (pow_nonneg u 3))
      (mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg (by norm_num) p) derivative) t)
        (sq_nonneg _)))
      (mul_nonneg (mul_nonneg beta (sq_nonneg _)) u)) (mul_nonneg endp (pow_nonneg t 3))

/-- Homogeneous form for any positive light scale q and any heavy scale M at least q. -/
theorem homogeneous (d a b c A B C q M : ℝ) (hd : 0 ≤ d) (hq : 0 < q) (hM : q ≤ M)
    (hc : C ≤ c) (one : A+B+C ≤ d+a+b+c) (deriv : 2*A+B ≤ 3*d+2*a+b)
    (middle : 8*A+5*B+3*C ≤ 12*d+8*a+5*b+3*c)
    (large_slope : A ≤ 4*d+a) (large_value : 2*A+B ≤ 4*d+2*a+b) :
    A*q*M^2+B*q^2*M+C*q^3 ≤ d*M^3+a*q*M^2+b*q^2*M+c*q^3 := by
  have hx : 1 ≤ M/q := (le_div_iff₀ hq).2 (by simpa using hM)
  have lower := nonnegative d a b c A B C (M/q) hd hx hc one deriv middle large_slope large_value
  have scaled := mul_nonneg lower (pow_nonneg hq.le 3)
  have eq : difference d a b c A B C (M/q)*q^3 =
      (d*M^3+a*q*M^2+b*q^2*M+c*q^3)-(A*q*M^2+B*q^2*M+C*q^3) := by
    unfold difference
    field_simp [hq.ne'] <;> ring
  exact sub_nonneg.mp (eq ▸ scaled)

end W390CubicDistance
