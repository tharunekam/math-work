import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive-coordinate windows for perpendicular pins

These algebraic lemmas support the separated-window charging argument in
`math-research.md`. The pin is `(0,h)`, the two blue points are `(x,0)` and
`(y,0)`, and a unit circle has center `(u,v)`.

This file proves restricted helper statements, not Erdős Problem 104.
-/

namespace W15PinAnnuli

/-- Eliminate a unit-circle center from two horizontal contacts and a pin.
Only the two horizontal contacts need to be distinct for this identity. -/
theorem perpendicular_pin_relation {x y h u v : ℝ} (hxy : x ≠ y)
    (hx : (x - u) ^ 2 + v ^ 2 = 1)
    (hy : (y - u) ^ 2 + v ^ 2 = 1)
    (hp : u ^ 2 + (h - v) ^ 2 = 1) :
    (x ^ 2 + h ^ 2) * (y ^ 2 + h ^ 2) = 4 * h ^ 2 := by
  have hprod : (x - y) * (x + y - 2 * u) = 0 := by
    nlinarith [hx, hy]
  have hmid : x + y - 2 * u = 0 :=
    (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hxy)
  have hu : 2 * u = x + y := by linarith
  have hxu : 2 * x * u = x * (x + y) := by rw [← hu]; ring
  have hv : 2 * h * v = h ^ 2 + x * y := by
    nlinarith [hx, hp, hxu]
  have hfirst : h * (x + y) = 2 * h * u := by rw [← hu]; ring
  have hsecond : h ^ 2 - x * y = 2 * h * (h - v) := by nlinarith [hv]
  calc
    (x ^ 2 + h ^ 2) * (y ^ 2 + h ^ 2) =
        (h * (x + y)) ^ 2 + (h ^ 2 - x * y) ^ 2 := by ring
    _ = (2 * h * u) ^ 2 + (2 * h * (h - v)) ^ 2 := by
      rw [hfirst, hsecond]
    _ = 4 * h ^ 2 * (u ^ 2 + (h - v) ^ 2) := by ring
    _ = 4 * h ^ 2 := by rw [hp]; ring

/-- Nonnegative solutions of the pin relation lie in its physical domain. -/
theorem relation_upper_bounds {Y s t : ℝ} (hY : 0 < Y)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hrel : (s + Y) * (t + Y) = 4 * Y) :
    s ≤ 4 - Y ∧ t ≤ 4 - Y := by
  constructor
  · by_contra h
    have hgap : 0 < s + Y - 4 := by linarith
    have hpos := mul_pos hgap hY
    have hnonneg := mul_nonneg ht (show 0 ≤ s + Y by linarith)
    nlinarith [hrel, hpos, hnonneg]
  · by_contra h
    have hgap : 0 < t + Y - 4 := by linarith
    have hpos := mul_pos hgap hY
    have hnonneg := mul_nonneg hs (show 0 ≤ t + Y by linarith)
    nlinarith [hrel, hpos, hnonneg]

/-- At least one squared horizontal coordinate reaches the positive fixed point. -/
theorem fixed_point_le_max {h s t : ℝ} (hh : 0 < h)
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hrel : (s + h ^ 2) * (t + h ^ 2) = 4 * h ^ 2) :
    h * (2 - h) ≤ max s t := by
  by_contra hmax
  have hm : max s t < h * (2 - h) := lt_of_not_ge hmax
  have hsl : s < h * (2 - h) := lt_of_le_of_lt (le_max_left _ _) hm
  have htl : t < h * (2 - h) := lt_of_le_of_lt (le_max_right _ _) hm
  have hh2 : 0 < h ^ 2 := sq_pos_of_pos hh
  have hsp : 0 < s + h ^ 2 := by linarith
  have htp : 0 < t + h ^ 2 := by linarith
  have hsa : s + h ^ 2 < 2 * h := by nlinarith [hsl]
  have hta : t + h ^ 2 < 2 * h := by nlinarith [htl]
  have hp1 := mul_lt_mul_of_pos_left hta hsp
  have hp2 := mul_lt_mul_of_pos_right hsa (show 0 < 2 * h by linarith)
  nlinarith [hrel, hp1, hp2]

/-- On heights `[1,2)`, the fixed point is at least one third of the domain end. -/
theorem one_third_deficit_le_fixed_point {h : ℝ} (hlo : 1 ≤ h) (hhi : h < 2) :
    (4 - h ^ 2) / 3 ≤ h * (2 - h) := by
  have hprod := mul_nonneg (show 0 ≤ h - 1 by linarith)
    (show 0 ≤ 2 - h by linarith)
  nlinarith [hprod]

/-- The physical domain has positive length for the heights used here. -/
theorem deficit_pos {h : ℝ} (hlo : 1 ≤ h) (hhi : h < 2) :
    0 < 4 - h ^ 2 := by
  have hprod := mul_pos (show 0 < 2 - h by linarith)
    (show 0 < 2 + h by linarith)
  nlinarith [hprod]

/-- A threshold strictly below the fixed point leaves a contact in `(a,4-h²]`.
These windows are disjoint for a separated sequence of pins. -/
theorem separated_window_contact {h s t a : ℝ} (hlo : 1 ≤ h)
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hrel : (s + h ^ 2) * (t + h ^ 2) = 4 * h ^ 2)
    (ha : a < h * (2 - h)) :
    (a < s ∧ s ≤ 4 - h ^ 2) ∨ (a < t ∧ t ≤ 4 - h ^ 2) := by
  have hh : 0 < h := by linarith
  obtain ⟨hsu, htu⟩ := relation_upper_bounds (sq_pos_of_pos hh) hs ht hrel
  have hm := fixed_point_le_max hh hs ht hrel
  rcases le_max_iff.mp hm with hqs | hqt
  · exact Or.inl ⟨lt_of_lt_of_le ha hqs, hsu⟩
  · exact Or.inr ⟨lt_of_lt_of_le ha hqt, htu⟩

/-- A factor-four gap in deficits suffices for the separated-window hypothesis. -/
theorem quarter_deficit_window_contact {h s t a : ℝ} (hlo : 1 ≤ h)
    (hhi : h < 2) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hrel : (s + h ^ 2) * (t + h ^ 2) = 4 * h ^ 2)
    (ha : a ≤ (4 - h ^ 2) / 4) :
    (a < s ∧ s ≤ 4 - h ^ 2) ∨ (a < t ∧ t ≤ 4 - h ^ 2) := by
  have hpos := deficit_pos hlo hhi
  have hthird := one_third_deficit_le_fixed_point hlo hhi
  apply separated_window_contact hlo hs ht hrel
  nlinarith [ha, hpos, hthird]

end W15PinAnnuli

#print axioms W15PinAnnuli.perpendicular_pin_relation
#print axioms W15PinAnnuli.relation_upper_bounds
#print axioms W15PinAnnuli.fixed_point_le_max
#print axioms W15PinAnnuli.one_third_deficit_le_fixed_point
#print axioms W15PinAnnuli.deficit_pos
#print axioms W15PinAnnuli.separated_window_contact
#print axioms W15PinAnnuli.quarter_deficit_window_contact
