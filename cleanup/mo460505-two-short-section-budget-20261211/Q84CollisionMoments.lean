import Mathlib

namespace MO460505.Q84CollisionMoments

-- Coordinate form of the second moment of the four points of a ternary line.
theorem line_moment (a b c d : ZMod 3) :
    a * c + b * d + (a + b) * (c + d) + (a - b) * (c - d) = 0 := by
  have h : (3 : ZMod 3) = 0 := by decide
  calc
    a * c + b * d + (a + b) * (c + d) + (a - b) * (c - d) =
        3 * (a * c + b * d) := by ring
    _ = 0 := by rw [h, zero_mul]

-- Once the total pair-collision count is at most five, a point cannot
-- have multiplicity four. The following bounded arithmetic is reusable.
theorem collision_point (k : ℤ) (hk : 0 ≤ k ∧ k ≤ 3) :
    (k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) ∧
      (k = 2 → k * (k - 1) = 2) ∧
      (k = 3 → k * (k - 1) = 6) := by
  obtain ⟨h0, h3⟩ := hk
  interval_cases k <;> norm_num

-- a counts double points; b counts triple points. S is the odd support.
theorem collision_profiles (a b ell S : ℤ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 1 ≤ ell ∧ ell ≤ 5)
    (h : ell = a + 3 * b) (hs : S = 60 - 2 * (a + b)) :
    (ell = 1 → a = 1 ∧ b = 0 ∧ S = 58) ∧
    (ell = 2 → a = 2 ∧ b = 0 ∧ S = 56) ∧
    (ell = 3 → (a = 3 ∧ b = 0 ∧ S = 54) ∨ (a = 0 ∧ b = 1 ∧ S = 58)) ∧
    (ell = 4 → (a = 4 ∧ b = 0 ∧ S = 52) ∨ (a = 1 ∧ b = 1 ∧ S = 56)) ∧
    (ell = 5 → (a = 5 ∧ b = 0 ∧ S = 50) ∨ (a = 2 ∧ b = 1 ∧ S = 54)) := by
  omega

-- The parity moment relation in characteristic three, in one coordinate.
theorem correction_moment (s c : ZMod 3) (h : s + 2 * c = 0) : s = c := by
  have hthree : (3 : ZMod 3) = 0 := by decide
  calc
    s = s + 2 * c - 2 * c := by ring
    _ = -(2 * c) := by rw [h, zero_sub]
    _ = c - 3 * c := by ring
    _ = c := by rw [hthree, zero_mul, sub_zero]

end MO460505.Q84CollisionMoments

#print axioms MO460505.Q84CollisionMoments.line_moment
#print axioms MO460505.Q84CollisionMoments.collision_point
#print axioms MO460505.Q84CollisionMoments.collision_profiles
#print axioms MO460505.Q84CollisionMoments.correction_moment
