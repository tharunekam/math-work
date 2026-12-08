import Mathlib.Tactic

namespace Erdos132.CircleTorusPinIdentities

variable {K : Type*} [Field K]

/-- Squared chord in split multiplicative coordinates, with host radius one. -/
def chord (z : K) : K := 2 - z - z⁻¹

theorem chord_difference (z w : K) (hz : z ≠ 0) (hw : w ≠ 0) :
    z * w * (chord z - chord w) = (w - z) * (z * w - 1) := by
  unfold chord
  field_simp
  <;> ring

theorem chord_coincidence (z w : K) (hz : z ≠ 0) (hw : w ≠ 0) :
    chord z = chord w ↔ z = w ∨ z * w = 1 := by
  constructor
  · intro h
    have hzero : (w - z) * (z * w - 1) = 0 := by
      rw [← chord_difference z w hz hw, h, sub_self, mul_zero]
    rcases mul_eq_zero.mp hzero with ha | hb
    · exact Or.inl (sub_eq_zero.mp ha).symm
    · exact Or.inr (sub_eq_zero.mp hb)
  · intro h
    have hzero : (w - z) * (z * w - 1) = 0 := by
      rcases h with ha | hb
      · rw [ha, sub_self, zero_mul]
      · rw [hb, sub_self, mul_zero]
    rw [← chord_difference z w hz hw] at hzero
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (mul_ne_zero hz hw))

theorem chord_zero (z : K) (hz : z ≠ 0) : chord z = 0 ↔ z = 1 := by
  have h : chord (1 : K) = 0 := by simp [chord]
  rw [← h, chord_coincidence z 1 hz one_ne_zero]
  simp

/-- Vanishing is the squared circumradius condition for a nondegenerate pin triangle. -/
def pin (r a b c : K) : K :=
  r * (2 * (a*b+b*c+c*a) - a^2 - b^2 - c^2) - a*b*c

theorem pin_equilateral (r a : K) : pin r a a a = -(a^2) * (a-3*r) := by
  unfold pin
  ring

theorem pin_isosceles (r a b : K) : pin r a a b = b * (r*(4*a-b)-a^2) := by
  unfold pin
  ring

theorem pin_radius_side (r b c : K) :
    pin r r b c = -r * (r^2-2*r*(b+c)+b^2-b*c+c^2) := by
  unfold pin
  ring

theorem pin_two_radius_sides (r a : K) : pin r r r a = -r*a*(a-3*r) := by
  unfold pin
  ring

theorem pin_one_unknown (r a b x : K) :
    pin r a b x = -(r*x^2 + (a*b-2*r*(a+b))*x + r*(a-b)^2) := by
  unfold pin
  ring

theorem pin_two_unknown (r a x : K) :
    pin r x x a = -a*(x^2-4*r*x+r*a) := by
  unfold pin
  ring

theorem pin_mixed_unknowns (r a x y : K) :
    pin r a x y =
      -(r*x^2+(a-2*r)*x*y+r*y^2-2*r*a*(x+y)+r*a^2) := by
  unfold pin
  ring

end Erdos132.CircleTorusPinIdentities

#print axioms Erdos132.CircleTorusPinIdentities.chord_coincidence
#print axioms Erdos132.CircleTorusPinIdentities.chord_zero
#print axioms Erdos132.CircleTorusPinIdentities.pin_radius_side
#print axioms Erdos132.CircleTorusPinIdentities.pin_mixed_unknowns
