import Mathlib

namespace FleetHelpers.OccupancyChord

/-- Nonnegative endpoint interpolation on a unit interval. -/
def chord (a b t : ℚ) : ℚ := (1 - t) * a + t * b

theorem chord_nonneg (a b t : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : 0 ≤ chord a b t := by
  unfold chord
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht') ha) (mul_nonneg ht hb)

theorem chord_mono (a b c d t : ℚ) (ha : a ≤ c) (hb : b ≤ d)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : chord a b t ≤ chord c d t := by
  unfold chord
  exact add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left hb ht)

/-- Replacing two opposite-slope chords by the chord of the endpoint
products gives a pointwise lower bound. -/
theorem opposite_slope (a b c d t : ℚ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hs : (b - a) * (d - c) ≤ 0) :
    chord (a * c) (b * d) t ≤ chord a b t * chord c d t := by
  have hm : 0 ≤ t * (1 - t) := mul_nonneg ht (sub_nonneg.mpr ht')
  have h : 0 ≤ -(t * (1 - t) * ((b - a) * (d - c))) :=
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hm hs)
  have he : chord a b t * chord c d t - chord (a * c) (b * d) t =
      -(t * (1 - t) * ((b - a) * (d - c))) := by
    unfold chord
    ring
  rw [← he] at h
  exact sub_nonneg.mp h

theorem compress_weighted (a b c d t w : ℚ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hs : (b - a) * (d - c) ≤ 0) (hw : 0 ≤ w) :
    w * chord (a * c) (b * d) t ≤ w * (chord a b t * chord c d t) := by
  exact mul_le_mul_of_nonneg_left (opposite_slope a b c d t ht ht' hs) hw

end FleetHelpers.OccupancyChord
