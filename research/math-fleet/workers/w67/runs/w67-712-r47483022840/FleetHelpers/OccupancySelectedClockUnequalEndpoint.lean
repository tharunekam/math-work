import Mathlib

namespace FleetHelpers.OccupancySelectedClockUnequalEndpoint

theorem pair_identity (C B₁ B₂ : ℝ) :
    1 - C*B₁ - C*B₂ + C*B₁*B₂ =
      (1-C*B₁)*(1-C*B₂)+C*(1-C)*B₁*B₂ := by
  ring

theorem slope_residual (x z y e g f : ℝ) :
    (x*x+z*z-y*y-e*x-g*z+f*y) - (x+z+y-f)*(x+z-y) =
      -2*x*z-(e-f)*x-(g-f)*z := by
  ring

theorem slope_residual_nonpos (x z y e g f : ℝ)
    (hx : 0 ≤ x) (hz : 0 ≤ z) (he : f ≤ e) (hg : f ≤ g) :
    (x*x+z*z-y*y-e*x-g*z+f*y) - (x+z+y-f)*(x+z-y) ≤ 0 := by
  rw [slope_residual]
  have h₁ : 0 ≤ 2*x*z := mul_nonneg (mul_nonneg (by norm_num) hx) hz
  have h₂ : 0 ≤ (e-f)*x := mul_nonneg (sub_nonneg.mpr he) hx
  have h₃ : 0 ≤ (g-f)*z := mul_nonneg (sub_nonneg.mpr hg) hz
  linarith

theorem directed_cross (r₁ r₂ R₁ R₂ C c : ℝ)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (h₁ : r₁ ≤ R₁) (h₂ : r₂ ≤ R₂)
    (hR₁ : R₁ ≤ 1) (hR₂ : R₂ ≤ 1)
    (hC : 0 ≤ C) (hCc : C ≤ c) (hc : c ≤ 1) :
    r₁*r₂*(1-c)*C*(1-R₁)*(1-R₂) ≤
      R₁*R₂*(1-C)*c*(1-r₁)*(1-r₂) := by
  have hA : r₁*r₂ ≤ R₁*R₂ :=
    mul_le_mul h₁ h₂ hr₂ (hr₁.trans h₁)
  have hB : r₁*r₂*(1-c) ≤ R₁*R₂*(1-C) :=
    mul_le_mul hA (sub_le_sub_left hCc 1) (sub_nonneg.mpr hc)
      (mul_nonneg (hr₁.trans h₁) (hr₂.trans h₂))
  have hn : 0 ≤ R₁*R₂*(1-C) :=
    mul_nonneg (mul_nonneg (hr₁.trans h₁) (hr₂.trans h₂))
      (sub_nonneg.mpr (hCc.trans hc))
  have hD : r₁*r₂*(1-c)*C ≤ R₁*R₂*(1-C)*c :=
    mul_le_mul hB hCc hC hn
  have hE : r₁*r₂*(1-c)*C*(1-R₁) ≤ R₁*R₂*(1-C)*c*(1-r₁) :=
    mul_le_mul hD (sub_le_sub_left h₁ 1) (sub_nonneg.mpr hR₁)
      (mul_nonneg hn (hC.trans hCc))
  exact mul_le_mul hE (sub_le_sub_left h₂ 1) (sub_nonneg.mpr hR₂)
    (mul_nonneg (mul_nonneg hn (hC.trans hCc))
      (sub_nonneg.mpr (h₁.trans hR₁)))

theorem residual_mass (sizes : List ℕ) :
    2 * (sizes.map (fun n => n/2)).sum +
      (sizes.map (fun n => n%2)).sum = sizes.sum := by
  induction sizes with
  | nil => simp
  | cons n ns ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

theorem residual_global (sizes : List ℕ) :
    (sizes.map (fun n => n/2)).sum +
      (sizes.map (fun n => n%2)).sum / 2 = sizes.sum / 2 := by
  have h := residual_mass sizes
  omega

end FleetHelpers.OccupancySelectedClockUnequalEndpoint
