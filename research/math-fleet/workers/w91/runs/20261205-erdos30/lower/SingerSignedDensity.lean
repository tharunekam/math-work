import SingerCDFTransport
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Apply the CDF estimates to an ordinary compact interval of signed densities. -/

open MeasureTheory Set

namespace W91.SingerSignedDensity

/-- The signed cumulative mass from the left endpoint of the calculation. -/
noncomputable def cumulative (f : ℝ → ℝ) (l x : ℝ) : ℝ := ∫ z in l..x, f z

/-- The density may jump at the edges of the smoothing cells. Only integrability
and almost-everywhere density inequalities on the indicated intervals are needed. -/
theorem fourier_error_of_density (f : ℝ → ℝ) (hf : Integrable f)
    {l c b r A H : ℝ} (hlc : l ≤ c) (hcb : c ≤ b) (hbr : b ≤ r) (hH : 0 ≤ H)
    (hmass : (∫ x in l..r, f x)=0) (hmoment : (∫ x in l..r, x*f x)=0)
    (hmiddle : ∀ᵐ x, x ∈ Icc c b → f x ≤ 0)
    (hafter : ∀ᵐ x, x ∈ Icc b r → 0 ≤ f x)
    (hleft : (∫ x in l..c, max (cumulative f l x) 0) ≤ A)
    (hheight : cumulative f l c ≤ H) (t θ : ℝ) :
    |∫ x in l..r, Real.cos (t*x+θ) * f x| ≤ |t| * (2*(A+(b-c)*H)) := by
  let D := cumulative f l
  have hI (a b' : ℝ) : IntervalIntegrable f volume a b' := hf.intervalIntegrable
  have hD : Continuous D := intervalIntegral.continuous_primitive hI l
  have hAC : AbsolutelyContinuousOnInterval D l r :=
    (hI l r).absolutelyContinuousOnInterval_intervalIntegral (c := l) (by simp)
  have hDl : D l=0 := by simp [D, cumulative]
  have hDr : D r=0 := hmass
  have hstep (x y : ℝ) : D x+(∫ z in x..y, f z)=D y :=
    intervalIntegral.integral_add_adjacent_intervals (hI l x) (hI x y)
  have hmono : AntitoneOn D (Icc c b) := by
    intro x hx y hy hxy
    have hsign : (∫ z in x..y, f z) ≤ 0 := by
      calc
        _ ≤ ∫ _ in x..y, (0:ℝ) := by
          apply intervalIntegral.integral_mono_ae_restrict hxy (hI x y) intervalIntegrable_const
          change ∀ᵐ z ∂volume.restrict (Icc x y), f z ≤ (0 : ℝ)
          rw [ae_restrict_iff' measurableSet_Icc]
          filter_upwards [hmiddle] with z hz hmem
          exact hz ⟨hx.1.trans hmem.1, hmem.2.trans hy.2⟩
        _ = 0 := by simp
    linarith [hstep x y]
  have htail (x : ℝ) (hx : x ∈ Icc b r) : D x ≤ 0 := by
    have hsign : 0 ≤ ∫ z in x..r, f z := by
      apply intervalIntegral.integral_nonneg_of_ae_restrict hx.2
      change ∀ᵐ z ∂volume.restrict (Icc x r), (0 : ℝ) ≤ f z
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hafter] with z hz hmem
      exact hz ⟨hx.1.trans hmem.1, hmem.2⟩
    linarith [hstep x r]
  have hreplace (g : ℝ → ℝ) :
      (∫ x in l..r, g x * deriv D x) = ∫ x in l..r, g x * f x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(hI l r).ae_hasDerivAt_integral] with x hx hmem
    have he : deriv D x=f x := (hx (uIoc_subset_uIcc hmem) l (by simp)).deriv
    rw [he]
  have hm : (∫ x in l..r, x*deriv D x)=0 := (hreplace (fun x => x)).trans hmoment
  rw [← hreplace (fun x => Real.cos (t*x+θ))]
  exact W91.SingerCDFTransport.cosine_error_le_budget D hD hlc hcb hbr hH hAC hDl hDr
    hm hleft hmono hheight htail t θ

end W91.SingerSignedDensity
