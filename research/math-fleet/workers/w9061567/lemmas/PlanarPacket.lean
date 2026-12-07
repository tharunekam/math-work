import Mathlib

namespace PlanarTripleColoring

noncomputable section

private theorem packetOfAreas (a b c u v w z : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h₁ : b*v = (b+c)*u + a*z)
    (h₂ : b*w = c*u + (a+b)*z)
    (h₃ : v-w = u-z) :
    (decide (0 < u) = decide (0 < v) ∧ decide (0 < v) = decide (0 < w)) ∨
    (decide (0 < u) = decide (0 < v) ∧ decide (0 < w) = decide (0 < z)) ∨
    (decide (0 < v) = decide (0 < w) ∧ decide (0 < w) = decide (0 < z)) := by
  by_cases hu : 0 < u
  · by_cases hz : 0 < z
    · have hv : 0 < v := (mul_pos_iff_of_pos_left hb).mp (by rw [h₁]; positivity)
      have hw : 0 < w := (mul_pos_iff_of_pos_left hb).mp (by rw [h₂]; positivity)
      simp [hu,hv,hw,hz]
    · by_cases hv : 0 < v <;> by_cases hw : 0 < w <;> simp [hu,hv,hw,hz]
      linarith
  · by_cases hz : 0 < z
    · by_cases hv : 0 < v <;> by_cases hw : 0 < w <;> simp [hu,hv,hw,hz]
      linarith
    · have hu' := le_of_not_gt hu
      have hz' := le_of_not_gt hz
      have hv : ¬ 0 < v := by
        intro h
        have prod := mul_pos hb h
        rw [h₁] at prod
        exact (not_lt_of_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hu')
          (mul_nonpos_of_nonneg_of_nonpos ha.le hz'))) prod
      have hw : ¬ 0 < w := by
        intro h
        have prod := mul_pos hb h
        rw [h₂] at prod
        exact (not_lt_of_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hc.le hu')
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) hz'))) prod
      simp [hu,hv,hw,hz]

def area (a b c : ℝ × ℝ) : ℝ :=
  (b.1-a.1)*(c.2-a.2) - (c.1-a.1)*(b.2-a.2)

def orientation (a b c : ℝ × ℝ) : Bool := decide (0 < area a b c)

/-- Increasing x-coordinates suffice. The convention sends a collinear triple to false. -/
theorem packet (a b c d : ℝ × ℝ) (ab : a.1 < b.1) (bc : b.1 < c.1) (cd : c.1 < d.1) :
    (orientation a b c = orientation a b d ∧ orientation a b d = orientation a c d) ∨
    (orientation a b c = orientation a b d ∧ orientation a c d = orientation b c d) ∨
    (orientation a b d = orientation a c d ∧ orientation a c d = orientation b c d) := by
  exact packetOfAreas (b.1-a.1) (c.1-b.1) (d.1-c.1)
    (area a b c) (area a b d) (area a c d) (area b c d)
    (sub_pos.mpr ab) (sub_pos.mpr bc) (sub_pos.mpr cd)
    (by unfold area; ring) (by unfold area; ring) (by unfold area; ring)

#print axioms packet

end

end PlanarTripleColoring
