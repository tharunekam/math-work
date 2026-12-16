import E39TaggedVolumeWindow
import Mathlib.Analysis.Real.Sqrt

namespace DenseSidon.MixedRadix.IndexTwelve

/-- Exact sufficient window for the seven-bit reserve at arbitrary rational
rate a/b. It specializes to X < 288j+228 at rate 5/12. -/
theorem rational_tag_window {a b X Q S rx ry j : ℤ}
    (ha : 0≤a) (hb : 0<b) (ab : a<b) (lx : 0≤rx) (ly : 0≤ry)
    (shell : j+1≤Q)
    (balance : b*(b-a)*S+b^2*X+2*a*b*Q+(a+b)*rx+2*b*ry+10*a*b =
      (a^2+2*a*b)*X+4*b^2)
    (window : (a^2+2*a*b-b^2)*X < 2*b^2*j+11*a*b-3*b^2) :
    S≤2*j := by
  by_contra! exceed
  have z : 2*j+1≤S := by omega
  have c0 : 0<b*(b-a) := mul_pos hb (sub_pos.mpr ab)
  have c1 : 0≤2*a*b := by positivity
  have ls := mul_le_mul_of_nonneg_left z c0.le
  have lq := mul_le_mul_of_nonneg_left shell c1
  have p0 : 0≤(a+b)*rx := by positivity
  have p1 : 0≤2*b*ry := by positivity
  nlinarith only [ls,lq,p0,p1,balance,window]

/-- Without the floor and constant terms, the exact code-range cost 2J
changes a target proportion a/b into at most b/(a+2b). This is a statement
about the tagged coefficient-budget strategy. -/
theorem compensated_rate {a b X J : ℝ} (ha : 0<a) (hb : 0<b) (hx : 0<X) (hj : 0≤J)
    (pay : (a^2+2*a*b-b^2)*X≤2*b^2*J) : a*X/(b*(X+2*J))≤b/(a+2*b) := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [pay]

/-- The only positive fixed point of this rate transformation is sqrt(2)-1.
Targeting any larger rate gives a compensated rate strictly below it. -/
theorem compensated_below_critical {a b : ℝ} (hb : 0<b) (crit : Real.sqrt 2-1<a/b) :
    b/(a+2*b)<Real.sqrt 2-1 := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have s0 := Real.sqrt_nonneg (2:ℝ)
  have positive : 0<Real.sqrt 2-1 := by nlinarith
  have above := (lt_div_iff₀ hb).mp crit
  have aa : 0<a := (mul_pos positive hb).trans above
  apply (div_lt_iff₀ (by positivity)).mpr
  have gain := mul_pos positive (sub_pos.mpr above)
  nlinarith only [gain,show (Real.sqrt 2)^2*b=2*b by rw [sq]]

theorem index_twelve_compensates : (12:ℝ)/29<Real.sqrt 2-1 := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have s0 := Real.sqrt_nonneg (2:ℝ)
  nlinarith

end DenseSidon.MixedRadix.IndexTwelve
#print axioms DenseSidon.MixedRadix.IndexTwelve.rational_tag_window
#print axioms DenseSidon.MixedRadix.IndexTwelve.compensated_rate
#print axioms DenseSidon.MixedRadix.IndexTwelve.compensated_below_critical
#print axioms DenseSidon.MixedRadix.IndexTwelve.index_twelve_compensates
