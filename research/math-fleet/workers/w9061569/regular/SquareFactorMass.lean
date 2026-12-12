import Mathlib

namespace Erdos552

theorem square_factor_bad (x u : ℝ) :
    -(x^2) ≤ u^2 + 2*x*u := by
  nlinarith [sq_nonneg (u+x)]

theorem square_factor_cross (x u : ℝ) :
    -2*x*u ≤ u^2/2 + 2*x^2 := by
  nlinarith [sq_nonneg (u+2*x)]

theorem square_factor_log_scalar (y z : ℝ) (hy : 0 < y) (hz : 0 < z) :
    Real.log ((y*z)*z) ≤ y-1 + 2*(z-1) := by
  rw [Real.log_mul (mul_ne_zero hy.ne' hz.ne') hz.ne',
    Real.log_mul hy.ne' hz.ne']
  linarith [Real.log_le_sub_one_of_pos hy, Real.log_le_sub_one_of_pos hz]

theorem square_factor_ratio (m a : ℝ) (hm : 0 < m) (ha : 0 ≤ a) :
    2*m/(m+a)-1 ≤ |a-m|/m := by
  have hden : 0 < m+a := by linarith
  have h1 : m-a ≤ |a-m| := by
    have h := neg_abs_le (a-m)
    linarith
  have h2 : (m-a)*m ≤ |a-m| * (m+a) := by
    nlinarith [mul_le_mul_of_nonneg_right h1 hm.le,
      mul_nonneg (abs_nonneg (a-m)) ha]
  calc
    2*m/(m+a)-1 = (m-a)/(m+a) := by
      field_simp
      <;> ring
    _ ≤ |a-m|/m := (div_le_div_iff₀ hden hm).2 h2

theorem square_factor_good (E Q T n d R : ℝ)
    (hE : 4*d*n-8*R ≤ E) (hQ : Q ≤ d*n+R)
    (hT : -2*T ≤ E/2+2*Q) :
    -6*R ≤ E+2*T := by
  linarith

theorem square_factor_mass (E Eg Eb T Tg Tb Qb d b R : ℝ)
    (hE : E = Eg+Eb) (hT : T = Tg+Tb)
    (hg : -6*R ≤ Eg+2*Tg) (hb : -Qb ≤ Eb+2*Tb)
    (hq : Qb ≤ d*b+R) :
    -E-2*T-7*R ≤ d*b := by
  linarith

theorem square_factor_finite (E T R d n b : ℝ)
    (hn : 0 ≤ n) (hd : 0 < d)
    (hE : E ≤ (1501/1000 : ℝ)*n*d)
    (hT : T ≤ -(899/1000 : ℝ)*n*d)
    (hR : R ≤ (1/80 : ℝ)*n*d)
    (hmass : -E-2*T-7*R ≤ d*b) :
    n/5 ≤ b := by
  have hnd : 0 ≤ n*d := mul_nonneg hn hd.le
  have h : d*(n/5) ≤ d*b := by nlinarith
  by_contra hnot
  have hlt : b < n/5 := lt_of_not_ge hnot
  nlinarith [mul_pos hd (sub_pos.mpr hlt)]

end Erdos552

#print axioms Erdos552.square_factor_bad
#print axioms Erdos552.square_factor_cross
#print axioms Erdos552.square_factor_log_scalar
#print axioms Erdos552.square_factor_ratio
#print axioms Erdos552.square_factor_good
#print axioms Erdos552.square_factor_mass
#print axioms Erdos552.square_factor_finite
