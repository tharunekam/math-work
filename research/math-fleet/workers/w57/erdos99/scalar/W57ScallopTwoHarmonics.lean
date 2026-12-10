import Mathlib

namespace W57.ScallopTwoHarmonics

/-- The certified rectangular coefficient bounds imply a nonzero phase
invariant. The analytic integral and rational quadrature bounds themselves
are separate inputs, not claimed by this theorem. -/
theorem invariant_bound (r s p q : ℝ)
    (hrlo : 7579/10000 ≤ r) (hrhi : r ≤ 7582/10000)
    (hslo : -5885/10000 ≤ s) (hshi : s ≤ -5881/10000)
    (hplo : 1948/10000 ≤ p) (hphi : p ≤ 1953/10000)
    (hqlo : -8230/10000 ≤ q) (hqhi : q ≤ -8225/10000) :
    q*(r^2-s^2)-2*p*r*s < -(1:ℝ)/100 := by
  have hr0 : 0 ≤ r := by linarith
  have hs0 : 0 ≤ -s := by linarith
  have hq0 : q ≤ 0 := by linarith
  have hr2 : (7579/10000:ℝ)^2 ≤ r^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hrlo)
      (show 0 ≤ r+7579/10000 by linarith)]
  have hs2 : s^2 ≤ (5885/10000:ℝ)^2 := by
    nlinarith [mul_nonneg
      (show 0 ≤ (5885/10000:ℝ)+s by linarith)
      (show 0 ≤ (5885/10000:ℝ)-s by linarith)]
  have hdiff : (7579/10000:ℝ)^2-(5885/10000:ℝ)^2 ≤ r^2-s^2 := by
    linarith
  have hd0 : 0 ≤ (7579/10000:ℝ)^2-(5885/10000:ℝ)^2 := by norm_num
  have hqprod : q*(r^2-s^2) ≤ (-8225/10000:ℝ)*
      ((7579/10000:ℝ)^2-(5885/10000:ℝ)^2) := by
    calc
      _ ≤ q*((7579/10000:ℝ)^2-(5885/10000:ℝ)^2) :=
        mul_le_mul_of_nonpos_left hdiff hq0
      _ ≤ _ := mul_le_mul_of_nonneg_right hqhi hd0
  have hpr : p*r ≤ (1953/10000:ℝ)*(7582/10000:ℝ) :=
    mul_le_mul hphi hrhi hr0 (by norm_num)
  have hprs : p*r*(-s) ≤ (1953/10000:ℝ)*(7582/10000:ℝ)*(5885/10000:ℝ) :=
    mul_le_mul hpr (by linarith) hs0 (by norm_num)
  nlinarith only [hqprod, hprs]

/-- Scalar closure of the two-harmonic phase argument. Here u and v
are the two normalized deficit bounds, d the phase mismatch, and beta
the normalized length of one family. -/
theorem phase_contradiction (u v beta d : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : (9/10:ℝ)*u ≤ 1/1000)
    (hv' : (4/5:ℝ)*v ≤ 1/1000)
    (hbeta : (1-u)/2 ≤ beta)
    (hd : 1/50 < d)
    (hbudget : beta*d ≤ 5*u+v) : False := by
  have hb0 : 0 ≤ beta := by linarith
  have hprod := mul_le_mul_of_nonneg_left (le_of_lt hd) hb0
  linarith

/-- Transfer a signed flux lower bound at either of the first two
harmonics into a common positive-part capacity lower bound. -/
theorem flux_bound (p d k x : ℝ) (hp : 0 < p)
    (hd : 0 ≤ d) (hk : k ≤ 2)
    (h : x ≤ 2*p*k*d) : max 0 (x/(4*p)) ≤ d := by
  apply max_le hd
  apply (div_le_iff₀ (by positivity : 0 < 4*p)).2
  have hm := mul_nonneg (sub_nonneg.mpr hk) (mul_nonneg hp.le hd)
  nlinarith only [h, hm]

#print axioms invariant_bound
#print axioms phase_contradiction
#print axioms flux_bound

end W57.ScallopTwoHarmonics
