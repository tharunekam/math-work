import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! Sharp transport and Fourier bounds for compactly supported real density differences.
The primitive D is the difference of the two cumulative distribution functions. -/

open MeasureTheory Set
open scoped BigOperators

namespace W91.SingerCDFTransport

/-- Expenditure α to the left of a leaves only e−α for a nonincreasing
plateau on [a,c]. This is the shared height estimate for every lag. -/
theorem remaining_height (D : ℝ → ℝ) (hD : Continuous D) {l a c r α e : ℝ}
    (hac : a < c) (hcr : c ≤ r)
    (hleft : α ≤ ∫ x in l..a, D x)
    (hmono : AntitoneOn D (Icc a c)) (hpos : ∀ x ∈ Icc c r, 0 ≤ D x)
    (htotal : (∫ x in l..r, D x) ≤ e) :
    D c ≤ (e-α)/(c-a) := by
  have hrect : (c-a)*D c ≤ ∫ x in a..c, D x := by
    have hh := intervalIntegral.integral_mono_on (μ := volume) hac.le
      (intervalIntegrable_const (c := D c)) (hD.intervalIntegrable a c)
      (fun x hx => hmono hx ⟨hac.le, le_rfl⟩ hx.2)
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hh
  have htail := intervalIntegral.integral_nonneg (μ := volume) hcr hpos
  have hsplit₁ := intervalIntegral.integral_add_adjacent_intervals
    (hD.intervalIntegrable l a (μ := volume)) (hD.intervalIntegrable a c)
  have hsplit₂ := intervalIntegral.integral_add_adjacent_intervals
    (hD.intervalIntegrable l c (μ := volume)) (hD.intervalIntegrable c r)
  apply (le_div_iff₀ (sub_pos.mpr hac)).mpr
  rw [mul_comm]
  linarith

/-- Equal first moments of the densities and equal CDF endpoint values
give cancellation of the signed area under the CDF difference. -/
theorem integral_cdf_eq_zero (D : ℝ → ℝ) {l r : ℝ}
    (hAC : AbsolutelyContinuousOnInterval D l r) (hl : D l=0) (hr : D r=0)
    (hmoment : (∫ x in l..r, x * deriv D x)=0) :
    (∫ x in l..r, D x)=0 := by
  have hid : ContDiff ℝ 1 (fun x : ℝ => x) := contDiff_id
  have hparts := hid.contDiffOn.absolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hAC
  have hd (x : ℝ) : deriv (fun z : ℝ => z) x=1 := (hasDerivAt_id x).deriv
  change (∫ x in l..r, x * deriv D x) =
    r * D r - l * D l - ∫ x in l..r, deriv (fun z : ℝ => z) x * D x at hparts
  simp only [hl, hr, mul_zero, sub_zero, hd, one_mul, hmoment, zero_sub] at hparts
  linarith

/-- Transport cost from the actual left positive area and the height at c.
Antitonicity is needed only on the middle interval [c,b]. -/
theorem cdf_abs_area_le (D : ℝ → ℝ) (hD : Continuous D) {l c b r A H : ℝ}
    (hcb : c ≤ b) (hbr : b ≤ r) (hH : 0 ≤ H)
    (hzero : (∫ x in l..r, D x)=0)
    (hleft : (∫ x in l..c, max (D x) 0) ≤ A)
    (hmono : AntitoneOn D (Icc c b)) (hheight : D c ≤ H)
    (htail : ∀ x ∈ Icc b r, D x ≤ 0) :
    (∫ x in l..r, |D x|) ≤ 2*(A+(b-c)*H) := by
  let P (x : ℝ) := max (D x) 0
  have hP : Continuous P := hD.max continuous_const
  have hmid : (∫ x in c..b, P x) ≤ (b-c)*H := by
    have hh := intervalIntegral.integral_mono_on (μ := volume) hcb
      (hP.intervalIntegrable c b) (intervalIntegrable_const (c := H))
      (fun x hx => max_le ((hmono ⟨le_rfl,hcb⟩ hx hx.1).trans hheight) hH)
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hh
  have hlast : (∫ x in b..r, P x)=0 := by
    calc
      _ = ∫ _ in b..r, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hbr] at hx
        exact max_eq_right (htail x hx)
      _ = 0 := by simp
  have hsplit₁ := intervalIntegral.integral_add_adjacent_intervals
    (hP.intervalIntegrable l c (μ := volume)) (hP.intervalIntegrable c b)
  have hsplit₂ := intervalIntegral.integral_add_adjacent_intervals
    (hP.intervalIntegrable l b (μ := volume)) (hP.intervalIntegrable b r)
  change (∫ x in l..c, P x) ≤ A at hleft
  have harea : (∫ x in l..r, |D x|) = 2*(∫ x in l..r, P x) := by
    calc
      _ = ∫ x in l..r, 2*P x-D x := by
        apply intervalIntegral.integral_congr
        intro x _
        change |D x| = 2*max (D x) 0-D x
        by_cases hx : 0 ≤ D x
        · rw [abs_of_nonneg hx, max_eq_left hx]
          ring
        · rw [abs_of_neg (lt_of_not_ge hx), max_eq_right (le_of_not_ge hx)]
          ring
      _ = _ := by
        rw [intervalIntegral.integral_sub ((hP.intervalIntegrable l r).const_mul 2)
          (hD.intervalIntegrable l r), intervalIntegral.integral_const_mul, hzero, sub_zero]
  linarith

/-- The real Fourier error at every angle is bounded using the CDF of
a signed density. The constant is |t| with no projection loss. -/
theorem cosine_error_le_cdf_area (D : ℝ → ℝ) (hD : Continuous D)
    {l r : ℝ} (hlr : l ≤ r) (hAC : AbsolutelyContinuousOnInterval D l r)
    (hl : D l=0) (hr : D r=0) (t θ : ℝ) :
    |∫ x in l..r, Real.cos (t*x+θ) * deriv D x| ≤ |t| * (∫ x in l..r, |D x|) := by
  let φ (x : ℝ) := Real.cos (t*x+θ)
  have hsmooth : ContDiff ℝ 1 φ := by dsimp [φ]; fun_prop
  have hparts := hsmooth.contDiffOn.absolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hAC
  have hd (x : ℝ) : |deriv φ x| ≤ |t| := by
    have ha : HasDerivAt (fun z : ℝ => t*z+θ) t x := by
      simpa using (((hasDerivAt_id x).const_mul t).add_const θ)
    change |deriv (fun z : ℝ => Real.cos (t*z+θ)) x| ≤ |t|
    rw [ha.cos.deriv, abs_mul, abs_neg]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (t*x+θ))
      (abs_nonneg t)
  change |∫ x in l..r, φ x * deriv D x| ≤ _
  rw [hparts, hl, hr, mul_zero, mul_zero, sub_zero, zero_sub, abs_neg]
  have hh : ‖∫ x in l..r, deriv φ x * D x‖ ≤ ∫ x in l..r, |t| * |D x| := by
    apply intervalIntegral.norm_integral_le_of_norm_le hlr
    · exact Filter.Eventually.of_forall fun x _ => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hd x) (abs_nonneg _)
    · exact (hD.abs.intervalIntegrable l r).const_mul _
  simpa only [Real.norm_eq_abs, intervalIntegral.integral_const_mul] using hh

/-- Finite-certificate interface for each cumulative lag. A, H may be
affine in the common deficit expenditure. -/
theorem cosine_error_le_budget (D : ℝ → ℝ) (hD : Continuous D)
    {l c b r A H : ℝ} (hlc : l ≤ c) (hcb : c ≤ b) (hbr : b ≤ r) (hH : 0 ≤ H)
    (hAC : AbsolutelyContinuousOnInterval D l r) (hl : D l=0) (hr : D r=0)
    (hmoment : (∫ x in l..r, x * deriv D x)=0)
    (hleft : (∫ x in l..c, max (D x) 0) ≤ A)
    (hmono : AntitoneOn D (Icc c b)) (hheight : D c ≤ H)
    (htail : ∀ x ∈ Icc b r, D x ≤ 0) (t θ : ℝ) :
    |∫ x in l..r, Real.cos (t*x+θ) * deriv D x| ≤ |t| * (2*(A+(b-c)*H)) :=
  (cosine_error_le_cdf_area D hD (hlc.trans (hcb.trans hbr)) hAC hl hr t θ).trans
    (mul_le_mul_of_nonneg_left
      (cdf_abs_area_le D hD hcb hbr hH (integral_cdf_eq_zero D hAC hl hr hmoment)
        hleft hmono hheight htail) (abs_nonneg t))

/-- The same deficit expenditure α is used at each lag. Nonnegative
weighted sums attain an upper bound at one endpoint of [0,e]. -/
theorem weighted_endpoint_budget {ι : Type*} (s : Finset ι) (w U V E : ι → ℝ)
    {α e : ℝ} (hα : 0 ≤ α) (hαe : α ≤ e) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hb : ∀ i ∈ s, E i ≤ U i+V i*α) :
    (∑ i ∈ s, w i*E i) ≤ max (∑ i ∈ s, w i*U i) (∑ i ∈ s, w i*(U i+V i*e)) := by
  have hexpand (z : ℝ) :
      (∑ i ∈ s, w i*(U i+V i*z)) = (∑ i ∈ s, w i*U i)+(∑ i ∈ s, w i*V i)*z := by
    simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib, Finset.sum_mul]
  have hsum := Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hb i hi) (hw i hi))
  rw [hexpand] at hsum
  rw [hexpand]
  by_cases h : 0 ≤ ∑ i ∈ s, w i*V i
  · apply hsum.trans
    apply le_trans _ (le_max_right _ _)
    linarith [mul_le_mul_of_nonneg_left hαe h]
  · apply hsum.trans
    apply le_trans _ (le_max_left _ _)
    linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hα]

end W91.SingerCDFTransport
