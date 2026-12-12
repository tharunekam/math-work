import Mathlib

namespace Erdos552

theorem square_factor_weighted_good (E Q T n d R L : ℝ)
    (hE : 4*d*n+8*d*L-8*R ≤ E) (hQ : Q ≤ d*n+R)
    (hT : 2*|T| ≤ E/2+2*Q) :
    4*d*L-6*R ≤ E-2*|T| := by
  linarith

theorem square_factor_weighted_mass (E Eg Eb T Tg Tb Qb d b R L : ℝ)
    (hE : E = Eg+Eb) (hT : |T| ≤ |Tg|+|Tb|)
    (hg : 4*d*L-6*R ≤ Eg-2*|Tg|) (hb : -Qb ≤ Eb-2*|Tb|)
    (hq : Qb ≤ d*b+R) :
    2*|T|-E+4*d*L-7*R ≤ d*b := by
  linarith

theorem square_factor_principal_log (P h H : ℝ) (hP : 1 ≤ P)
    (hh : 0 < h) (hH : h ≤ H) :
    Real.log P - Real.log H ≤ Real.log (P/h) := by
  have hp : 0 < P := by linarith
  rw [Real.log_div hp.ne' hh.ne']
  have ht := Real.log_le_log hh hH
  linarith

theorem square_factor_principal_budget (d b E T R P h H : ℝ)
    (hd : 0 ≤ d) (hP : 1 ≤ P) (hh : 0 < h) (hH : h ≤ H)
    (hm : 2*|T|-E+4*d*Real.log (P/h)-7*R ≤ d*b) :
    2*|T|-E-4*d*Real.log H-7*R ≤ d*b := by
  have hlog := square_factor_principal_log P h H hP hh hH
  have hnonneg := Real.log_nonneg hP
  have ht : -Real.log H ≤ Real.log (P/h) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left ht hd]

end Erdos552

#print axioms Erdos552.square_factor_weighted_good
#print axioms Erdos552.square_factor_weighted_mass
#print axioms Erdos552.square_factor_principal_log
#print axioms Erdos552.square_factor_principal_budget
