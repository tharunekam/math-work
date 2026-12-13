import Mathlib

namespace Erdos552

theorem involution_covariance_reduce (x p t b gamma : ℝ)
    (hx : 0 < x) (hxp : x ≤ p) (hp : p ≤ 1)
    (ht : 0 ≤ t) (htg : t ≤ gamma)
    (hb : b ≤ p*(1/2-x)) (hgap : 1/2-x ≤ t)
    (hc : 2*(p*t-b)^2 ≤ p*(1-p)*t*(gamma-t)) :
    2*x*(t-1/2+x)^2 ≤ (1-x)*t*(gamma-t) := by
  have hp0 : 0 < p := lt_of_lt_of_le hx hxp
  have ha : 0 ≤ p*(t-1/2+x) := mul_nonneg hp0.le (by linarith)
  have hab : p*(t-1/2+x) ≤ p*t-b := by linarith
  have hs : (p*(t-1/2+x))^2 ≤ (p*t-b)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hab)
      (show 0 ≤ p*t-b+p*(t-1/2+x) by linarith)]
  have hpc : p*(2*p*(t-1/2+x)^2) ≤ p*((1-p)*t*(gamma-t)) := by
    nlinarith
  have hcancel := le_of_mul_le_mul_left hpc hp0
  have h1 := mul_nonneg (sub_nonneg.mpr hxp) (sq_nonneg (t-1/2+x))
  have h2 := mul_nonneg (sub_nonneg.mpr hxp)
    (mul_nonneg ht (sub_nonneg.mpr htg))
  nlinarith

theorem involution_covariance_barrier (x t : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 3/7) (ht : 107/80-2*x ≤ t) :
    (1-x)*t*(1-t) < 2*x*(t-1/2+x)^2 := by
  let y := 3/7-x
  let z := t-(107/80-2*x)
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hz : 0 ≤ z := by dsimp [z]; linarith
  have hc : 0 ≤ 67/40-93*x/40 := by linarith
  have h1 := mul_nonneg (sq_nonneg y) hy
  have h2 := mul_nonneg hz hc
  have h3 := mul_nonneg (show 0 ≤ 1+x by linarith) (sq_nonneg z)
  have he : 2*x*(t-1/2+x)^2-(1-x)*t*(1-t) =
      2*y^3+10*y^2/7+22599*y/313600+153/219520+
      z*(67/40-93*x/40)+(1+x)*z^2 := by
    dsimp [y,z]
    ring
  nlinarith [sq_nonneg y]

theorem involution_covariance_high (x p : ℝ)
    (hx : 3/7 ≤ x) (hx' : x ≤ 1/2) (hp : x ≤ p) (hp' : p ≤ 1) :
    13/80 ≤ 1/2-2*x+p*(5*x-1/2)-p^2 := by
  have h1 := mul_nonneg (sub_nonneg.mpr hp)
    (show 0 ≤ 4*x-1/2-p by linarith)
  have h2 : 0 ≤ x-3/7 := by linarith
  have he : 1/2-2*x+p*(5*x-1/2)-p^2-13/80 =
      (p-x)*(4*x-1/2-p)+4*(x-3/7)^2+13/14*(x-3/7)+3/3920 := by ring
  nlinarith [sq_nonneg (x-3/7)]

theorem involution_covariance_excess (x p t b : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1/2) (hp : x ≤ p) (hp' : p ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hb : b ≤ p*(1/2-x))
    (hc : 2*(p*t-b)^2 ≤ p*(1-p)*t*(1-t))
    (hleak : 3/2-2*x-t ≥ 1/2-2*x+p*(5*x-1/2)-p^2) :
    13/80 ≤ 3/2-2*x-t := by
  by_cases h : 3/7 ≤ x
  · exact le_trans (involution_covariance_high x p h hx' hp hp') hleak
  · by_contra hbad
    have ht0 : 107/80-2*x ≤ t := by linarith
    have hx0 : 0 < x := by linarith
    have hgap : 1/2-x ≤ t := by linarith
    have hred := involution_covariance_reduce x p t b 1 hx0 hp hp' ht ht' hb hgap hc
    have hbar := involution_covariance_barrier x t hx (by linarith) ht0
    linarith

end Erdos552

#print axioms Erdos552.involution_covariance_reduce
#print axioms Erdos552.involution_covariance_barrier
#print axioms Erdos552.involution_covariance_high
#print axioms Erdos552.involution_covariance_excess
