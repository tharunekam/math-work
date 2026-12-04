import PlanarGram
import Mathlib.Tactic.FinCases

namespace Erdos132.Seven

open Erdos132.PlanarGram

/-- Signed horizontal and vertical offsets for the east, north, west and
south side bisectors of a square. -/
noncomputable def squareX (i : Fin 4) (r : ℝ) : ℝ := ![r,0,-r,0] i
noncomputable def squareY (i : Fin 4) (r : ℝ) : ℝ := ![0,r,0,-r] i

/-- Among any three distinct arms one pair is opposite. -/
theorem three_arms_opposite : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
    i+2 = j ∨ i+2 = k ∨ j+2 = k := by decide

/-- Opposite arms have squared separation (r+s)² even when the two radii
are different. Translating the square center leaves the formula unchanged. -/
theorem opposite_arm_distance (i j : Fin 4) (g : i+2 = j) (r s : ℝ) :
    (squareX i r - squareX j s)^2 + (squareY i r - squareY j s)^2 = (r+s)^2 := by
  subst j
  fin_cases i
  · change (r - -s)^2 + (0-0)^2 = (r+s)^2
    ring
  · change (0-0)^2 + (r - -s)^2 = (r+s)^2
    ring
  · change (-r - s)^2 + (0-0)^2 = (r+s)^2
    ring
  · change (0-0)^2 + (-r - s)^2 = (r+s)^2
    ring

/-- In plane coordinates centered at any point, three distinct equally
distant arm sites include two at squared distance four times the radius
squared. The index type of the three sites is independent of Fin 4. -/
theorem three_arms_opposite_sq (p : Fin 3 → Plane) (arm : Fin 3 → Fin 4)
    (hi : Function.Injective arm) (cx cy r : ℝ)
    (hx : ∀ i, p i 0 = cx + squareX (arm i) r)
    (hy : ∀ i, p i 1 = cy + squareY (arm i) r) :
    ∃ i j : Fin 3, i ≠ j ∧ sqDist (p i) (p j) = 4*r^2 := by
  have pair (i j : Fin 3) (hopp : arm i + 2 = arm j) :
      sqDist (p i) (p j) = 4*r^2 := by
    rw [sqDist_coords,hx,hx,hy,hy]
    simp only [add_sub_add_left_eq_sub]
    rw [opposite_arm_distance _ _ hopp]
    ring
  rcases three_arms_opposite (arm 0) (arm 1) (arm 2)
      (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide)) with h | h | h
  · exact ⟨0,1,by decide,pair _ _ h⟩
  · exact ⟨0,2,by decide,pair _ _ h⟩
  · exact ⟨1,2,by decide,pair _ _ h⟩

end Erdos132.Seven
#print axioms Erdos132.Seven.three_arms_opposite
#print axioms Erdos132.Seven.opposite_arm_distance
#print axioms Erdos132.Seven.three_arms_opposite_sq
