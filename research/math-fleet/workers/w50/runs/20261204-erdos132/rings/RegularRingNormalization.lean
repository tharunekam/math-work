import RegularRingCross

namespace Erdos132.RegularRingCross

open Erdos132.CircleIncidence (Plane)
open Erdos132.RegularRingCoordinates (polygon)

private theorem ratio_pos {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : 0 < ‖a/b‖ :=
  norm_pos_iff.mpr (div_ne_zero ha hb)

private theorem ratio_ne_one {a b : ℂ} (hb : b ≠ 0) (diff : ‖a‖ ≠ ‖b‖) :
    ‖a/b‖ ≠ 1 := by
  intro eq
  rw [norm_div] at eq
  have h := (div_eq_iff (norm_ne_zero_iff.mpr hb)).mp eq
  exact diff (by simpa only [one_mul] using h)

private theorem phase_unit {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖(a/b) / (‖a/b‖ : ℂ)‖ = 1 := by
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (ratio_pos ha hb)]
  exact div_self (ratio_pos ha hb).ne'

/-- Every pair of independently scaled and rotated full polygons at the
same center, with unequal nonzero radii, is represented by the phase model. -/
noncomputable def fromScales (c a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (diff : ‖a‖ ≠ ‖b‖) : Model where
  center := c
  base := b
  base_ne := hb
  ratio := ‖a/b‖
  ratio_pos := ratio_pos ha hb
  unequal := ratio_ne_one hb diff
  phase := (a/b)/(‖a/b‖ : ℂ)
  phase_unit := phase_unit ha hb

theorem fromScales_outerScale (c a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (diff : ‖a‖ ≠ ‖b‖) :
    (fromScales c a b ha hb diff).outerScale = a := by
  change b*(‖a/b‖ : ℂ)*((a/b)/(‖a/b‖ : ℂ)) = a
  have ne : (‖a/b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ratio_pos ha hb).ne'
  field_simp [hb,ne] <;> ring

theorem exists_polygon_model (n m : ℕ) [NeZero n] [NeZero m]
    (c a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (diff : ‖a‖ ≠ ‖b‖) :
    ∃ P : Model, P.outer n = polygon n c a ha ∧ P.inner m = polygon m c b hb := by
  let P := fromScales c a b ha hb diff
  refine ⟨P,?_,rfl⟩
  have eq : (⟨P.outerScale,P.outer_ne⟩ : {z : ℂ // z ≠ 0}) = ⟨a,ha⟩ :=
    Subtype.ext (fromScales_outerScale c a b ha hb diff)
  change polygon n c P.outerScale P.outer_ne = polygon n c a ha
  let polys (z : {z : ℂ // z ≠ 0}) := polygon n c z.val z.property
  change polys ⟨P.outerScale,P.outer_ne⟩ = polys ⟨a,ha⟩
  exact congrArg polys eq

end Erdos132.RegularRingCross
#print axioms Erdos132.RegularRingCross.fromScales_outerScale
#print axioms Erdos132.RegularRingCross.exists_polygon_model
