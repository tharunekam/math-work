import Mathlib

/-! Change of scale and a lower bound for a finite Mellin integral on a positive rectangle. -/

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace W34MellinIntegral

theorem scale_kernel (k : ℝ → ℝ) {x : ℝ} (hx : 0 < x) (a b : ℝ) :
    (∫ h in a..b, k (x * h) / h ^ 2) =
      x * ∫ u in x * a..x * b, k u / u ^ 2 := by
  calc
    _ = ∫ h in a..b, x ^ 2 * (k (x * h) / (x * h) ^ 2) := by
      apply intervalIntegral.integral_congr
      intro h _
      by_cases hh : h = 0
      · simp [hh]
      · field_simp [hx.ne', hh]
    _ = x ^ 2 * (x⁻¹ * ∫ u in x * a..x * b, k u / u ^ 2) := by
      rw [intervalIntegral.integral_const_mul]
      have he := intervalIntegral.integral_comp_mul_left
        (a := a) (b := b) (fun u : ℝ => k u / u ^ 2) hx.ne'
      simpa only [smul_eq_mul] using congrArg (fun t : ℝ => x ^ 2 * t) he
    _ = _ := by field_simp [hx.ne']

theorem kernel_window_le (k : ℝ → ℝ) (hk : Continuous k) (hkn : ∀ t, 0 ≤ k t)
    {x a b u v : ℝ} (hx : 0 < x) (ha : 0 < a) (hab : a ≤ b)
    (hxu : x * a ≤ u) (huv : u ≤ v) (hvx : v ≤ x * b) :
    x * (∫ w in u..v, k w / w ^ 2) ≤ ∫ h in a..b, k (x * h) / h ^ 2 := by
  rw [scale_kernel k hx]
  apply mul_le_mul_of_nonneg_left _ hx.le
  apply intervalIntegral.integral_mono_interval hxu huv hvx
  · exact Filter.Eventually.of_forall (fun w => div_nonneg (hkn w) (sq_nonneg w))
  · apply ContinuousOn.intervalIntegrable_of_Icc (mul_le_mul_of_nonneg_left hab hx.le)
    exact hk.continuousOn.div (continuous_id.pow 2).continuousOn
      (fun w hw => pow_ne_zero 2 (ne_of_gt ((mul_pos hx ha).trans_le hw.1)))

theorem mellin_rectangle (g k : ℝ → ℝ) (hg : Continuous g) (hk : Continuous k)
    (hgn : ∀ x, 0 ≤ g x) (hkn : ∀ x, 0 ≤ k x)
    {B R a b u v : ℝ} (hB : 0 < B) (hBR : B ≤ R)
    (ha : 0 < a) (hab : a ≤ b) (hRu : R * a ≤ u) (huv : u ≤ v) (hvB : v ≤ B * b) :
    (∫ w in u..v, k w / w ^ 2) * (∫ x in B..R, x * g x) ≤
      ∫ h in a..b, (∫ x in B..R, g x * k (x * h)) / h ^ 2 := by
  let F : ℝ → ℝ → ℝ := fun x h => g x * k (x * h) / (max a h) ^ 2
  have hF : Continuous (Function.uncurry F) := by
    change Continuous (fun p : ℝ × ℝ => g p.1 * k (p.1 * p.2) / (max a p.2) ^ 2)
    exact ((hg.comp continuous_fst).mul (hk.comp (continuous_fst.mul continuous_snd))).div
      ((continuous_const.max continuous_snd).pow 2)
      (fun p => pow_ne_zero 2 (ne_of_gt (ha.trans_le (le_max_left _ _))))
  have hiF : IntegrableOn (Function.uncurry F) (uIoc B R ×ˢ uIoc a b) := by
    rw [uIoc_of_le hBR, uIoc_of_le hab]
    apply (hF.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc B R ×ˢ Icc a b))).mono_set
    intro p hp
    exact ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩
  have hCont : Continuous (fun x => ∫ h in a..b, F x h) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF a b
  rw [← intervalIntegral.integral_const_mul]
  calc
    _ ≤ ∫ x in B..R, ∫ h in a..b, F x h := by
      apply intervalIntegral.integral_mono_on hBR
        ((continuous_const.mul (continuous_id.mul hg)).intervalIntegrable B R)
        (hCont.intervalIntegrable B R)
      intro x hx
      have hxpos := hB.trans_le hx.1
      have hwin := kernel_window_le k hk hkn hxpos ha hab
        ((mul_le_mul_of_nonneg_right hx.2 ha.le).trans hRu) huv
        (hvB.trans (mul_le_mul_of_nonneg_right hx.1 (ha.le.trans hab)))
      have he : (∫ h in a..b, F x h) = g x * ∫ h in a..b, k (x * h) / h ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro h hh
        rw [uIcc_of_le hab] at hh
        dsimp [F]
        rw [max_eq_right hh.1]
        ring
      change (∫ w in u..v, k w / w ^ 2) * (x * g x) ≤ ∫ h in a..b, F x h
      rw [he]
      calc
        _ = g x * (x * (∫ w in u..v, k w / w ^ 2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hwin (hgn x)
    _ = ∫ h in a..b, ∫ x in B..R, F x h :=
      MeasureTheory.intervalIntegral_intervalIntegral_swap hiF
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro h hh
      rw [uIcc_of_le hab] at hh
      change (∫ x in B..R, F x h) = (∫ x in B..R, g x * k (x * h)) / h ^ 2
      rw [div_eq_mul_inv, ← intervalIntegral.integral_mul_const]
      apply intervalIntegral.integral_congr
      intro x _
      dsimp [F]
      rw [max_eq_right hh.1, div_eq_mul_inv]

end W34MellinIntegral
