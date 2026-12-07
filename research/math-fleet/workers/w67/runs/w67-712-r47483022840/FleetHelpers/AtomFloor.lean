import Mathlib

namespace FleetHelpers.AtomFloor

/-- Lower bound minus one after isolating the last prefix cell. -/
noncomputable def margin (a z : ℝ) : ℝ :=
  let δ : ℝ := 61 / 250
  let K := 8 * δ
  let g := K / 2 - K^2 / 12
  let A := g * (1 - K / 6)
  let B := K^2 / 144 + g * (K - g) / 12
  let C := K * g / 6
  K / 2 - K^2 / 36 - 1 +
    A * ((1-z)^2 / a + z^2) +
    B * ((1-z)^3 / a^2 + z^3) +
    C * (a * (a-1) / 2 * δ^3 + (1-z) * z^2)

theorem prefix_surplus_identity (K s x : ℝ) :
    3 * (s - x)^2 + K * s*x - K*s^2/2 - (K/2-K^2/12)*s^2 =
      3 * (x - (1-K/6)*s)^2 := by ring

theorem one_cell : 1 ≤ (244/125 : ℝ)/2 - (244/125 : ℝ)^2/36 +
    (30866/46875 : ℝ)*(1 - (244/125 : ℝ)/6) +
    ((244/125 : ℝ)^2/144 + (30866/46875 : ℝ)*((244/125 : ℝ) - 30866/46875)/12) := by
  norm_num

theorem two_cells (z : ℝ) (hl : (0 : ℝ) ≤ z) (hh : z ≤ ((189 : ℝ) / 250)) :
    0 ≤ margin 1 z := by
  have hleft : 0 ≤ z - (0 : ℝ) := sub_nonneg.mpr hl
  have hright : 0 ≤ ((189 : ℝ) / 250) - z := sub_nonneg.mpr hh
  have hpoly : margin 1 z =
      ((21718602088 : ℝ) / 22785532875) * (((189 : ℝ) / 250) - z)^3 +
      ((753323812184 : ℝ) / 949397203125) * (z - (0 : ℝ)) * (((189 : ℝ) / 250) - z)^2 +
      ((67967896107112 : ℝ) / 118674650390625) * (z - (0 : ℝ))^2 * (((189 : ℝ) / 250) - z) +
      ((184491627540172 : ℝ) / 356023951171875) * (z - (0 : ℝ))^3 := by
    norm_num [margin] <;> ring
  rw [hpoly]
  positivity

theorem three_cells (z : ℝ) (hl : (0 : ℝ) ≤ z) (hh : z ≤ ((64 : ℝ) / 125)) :
    0 ≤ margin 2 z := by
  have hleft : 0 ≤ z - (0 : ℝ) := sub_nonneg.mpr hl
  have hright : 0 ≤ ((64 : ℝ) / 125) - z := sub_nonneg.mpr hh
  have hpoly : margin 2 z =
      ((24668901217459 : ℝ) / 27648000000000) * (((64 : ℝ) / 125) - z)^3 +
      ((6481488673459 : ℝ) / 9216000000000) * (z - (0 : ℝ)) * (((64 : ℝ) / 125) - z)^2 +
      ((606701908443 : ℝ) / 1024000000000) * (z - (0 : ℝ))^2 * (((64 : ℝ) / 125) - z) +
      ((2212880295355751 : ℝ) / 3456000000000000) * (z - (0 : ℝ))^3 := by
    norm_num [margin] <;> ring
  rw [hpoly]
  positivity

private theorem four_cells_left (z : ℝ) (hl : (0 : ℝ) ≤ z) (hh : z ≤ ((67 : ℝ) / 500)) :
    0 ≤ margin 3 z := by
  have hleft : 0 ≤ z - (0 : ℝ) := sub_nonneg.mpr hl
  have hright : 0 ≤ ((67 : ℝ) / 500) - z := sub_nonneg.mpr hh
  have hpoly : margin 3 z =
      ((2278389744884576 : ℝ) / 142744939453125) * (((67 : ℝ) / 500) - z)^3 +
      ((1407506641660576 : ℝ) / 47581646484375) * (z - (0 : ℝ)) * (((67 : ℝ) / 500) - z)^2 +
      ((834555050260592 : ℝ) / 47581646484375) * (z - (0 : ℝ))^2 * (((67 : ℝ) / 500) - z) +
      ((67664902211817644 : ℝ) / 17843117431640625) * (z - (0 : ℝ))^3 := by
    norm_num [margin] <;> ring
  rw [hpoly]
  positivity

private theorem four_cells_right (z : ℝ) (hl : ((67 : ℝ) / 500) ≤ z) (hh : z ≤ ((67 : ℝ) / 250)) :
    0 ≤ margin 3 z := by
  have hleft : 0 ≤ z - ((67 : ℝ) / 500) := sub_nonneg.mpr hl
  have hright : 0 ≤ ((67 : ℝ) / 250) - z := sub_nonneg.mpr hh
  have hpoly : margin 3 z =
      ((67664902211817644 : ℝ) / 17843117431640625) * (((67 : ℝ) / 250) - z)^3 +
      ((3445602571229032 : ℝ) / 660856201171875) * (z - ((67 : ℝ) / 500)) * (((67 : ℝ) / 250) - z)^2 +
      ((1085941256464688 : ℝ) / 220285400390625) * (z - ((67 : ℝ) / 500))^2 * (((67 : ℝ) / 250) - z) +
      ((6701989493168128 : ℝ) / 1982568603515625) * (z - ((67 : ℝ) / 500))^3 := by
    norm_num [margin] <;> ring
  rw [hpoly]
  positivity

theorem five_cells (z : ℝ) (hl : (0 : ℝ) ≤ z) (hh : z ≤ ((3 : ℝ) / 125)) :
    0 ≤ margin 4 z := by
  have hleft : 0 ≤ z - (0 : ℝ) := sub_nonneg.mpr hl
  have hright : 0 ≤ ((3 : ℝ) / 125) - z := sub_nonneg.mpr hh
  have hpoly : margin 4 z =
      ((616213293002 : ℝ) / 1423828125) * (((3 : ℝ) / 125) - z)^3 +
      ((836267110879 : ℝ) / 949218750) * (z - (0 : ℝ)) * (((3 : ℝ) / 125) - z)^2 +
      ((235633016516 : ℝ) / 474609375) * (z - (0 : ℝ))^2 * (((3 : ℝ) / 125) - z) +
      ((1713418125176 : ℝ) / 35595703125) * (z - (0 : ℝ))^3 := by
    norm_num [margin] <;> ring
  rw [hpoly]
  positivity

theorem four_cells (z : ℝ) (hl : 0 ≤ z) (hh : z ≤ 67/250) :
    0 ≤ margin 3 z := by
  by_cases h : z ≤ 67/500
  · exact four_cells_left z hl h
  · exact four_cells_right z (le_of_lt (lt_of_not_ge h)) hh

end FleetHelpers.AtomFloor
