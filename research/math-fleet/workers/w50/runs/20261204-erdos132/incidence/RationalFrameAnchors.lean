import RationalFrameModel

namespace Erdos132.GaussianLatticeRare

open Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances)

/-- With a right isosceles anchor frame, squared-distance differences from
each site to the three anchors suffice to construct rational distance marks.
The three anchors themselves may lie outside the configuration. -/
theorem rational_anchor_differences (A : Finset Plane) (o u v : Plane) (different : u ≠ o)
    (turn₀ : v 0 - o 0 = -(u 1 - o 1)) (turn₁ : v 1 - o 1 = u 0 - o 0)
    (q : Plane → ℚ × ℚ)
    (differences : ∀ x ∈ A,
      sqDist u o * ((q x).1 : ℝ) = sqDist x o - sqDist x u ∧
      sqDist u o * ((q x).2 : ℝ) = sqDist x o - sqDist x v) :
    A.card ≤ 2 ^ (rareDistances A).card := by
  let L := sqDist u o
  have positive : 0 < L := sqDist_pos different
  apply of_scaled_rational_distances A q (4 / L) (div_pos (by norm_num) positive)
  intro x hx y hy
  let X := ((q x).1 : ℝ) - ((q y).1 : ℝ)
  let Y := ((q x).2 : ℝ) - ((q y).2 : ℝ)
  let dx := x 0 - y 0
  let dy := x 1 - y 1
  let a := u 0 - o 0
  let b := u 1 - o 1
  have project₀ : L * X = 2 * (a * dx + b * dy) := by
    obtain ⟨hx', _⟩ := differences x hx
    obtain ⟨hy', _⟩ := differences y hy
    simp only [sqDist_coords] at hx' hy'
    dsimp only [L, X, a, b, dx, dy]
    rw [sqDist_coords]
    linear_combination hx' - hy'
  have project₁ : L * Y = 2 * (-b * dx + a * dy) := by
    obtain ⟨_, hx'⟩ := differences x hx
    obtain ⟨_, hy'⟩ := differences y hy
    have v₀ : v 0 = o 0 - (u 1 - o 1) := by linarith [turn₀]
    have v₁ : v 1 = o 1 + (u 0 - o 0) := by linarith [turn₁]
    simp only [sqDist_coords, v₀, v₁] at hx' hy'
    dsimp only [L, Y, a, b, dx, dy]
    rw [sqDist_coords]
    linear_combination hx' - hy'
  have norm : L = a^2 + b^2 := sqDist_coords u o
  have metric : (dist x y)^2 = dx^2 + dy^2 := sqDist_coords x y
  have squared : L^2 * (X^2 + Y^2) = 4 * L * (dist x y)^2 := calc
    _ = (L*X)^2 + (L*Y)^2 := by ring
    _ = _ := by rw [project₀, project₁, norm, metric]; ring
  change X^2 + Y^2 = (4 / L) * (dist x y)^2
  calc
    _ = (4 * (dist x y)^2) / L := by
      apply (eq_div_iff positive.ne').2
      apply mul_left_cancel₀ positive.ne'
      linear_combination squared
    _ = _ := by ring

end Erdos132.GaussianLatticeRare

#print axioms Erdos132.GaussianLatticeRare.rational_anchor_differences
