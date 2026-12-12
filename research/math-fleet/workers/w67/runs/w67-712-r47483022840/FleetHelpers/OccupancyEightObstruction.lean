import Mathlib

open scoped BigOperators

namespace FleetHelpers.OccupancyEightObstruction

/-- Normalize total label mass to five and each coordinate to two. -/
theorem triple_mass (n : ℚ) (h : 3 * n + 4 * (5 - n) ≤ 16) :
    4 ≤ n := by linarith

/-- The fractional-cover budget forces equality at the 5:3 boundary. -/
theorem saturated_cover (n w e : ℚ) (hn : 4 ≤ n) (hw : w ≤ 2)
    (he : 0 ≤ e) (h : n + e ≤ 2 * w) :
    n = 4 ∧ w = 2 ∧ e = 0 := by
  constructor
  · linarith
  constructor <;> linarith

/-- A coordinate unused by triples cannot have the prescribed degree. -/
theorem spare_coordinate (n : ℚ) (hn : 4 ≤ n) (h : 2 ≤ 5 - n) :
    False := by linarith

/-- A nonnegative linear combination of nonnegative columns cannot be negative. -/
theorem weighted_separator {α : Type*} (A : Finset α) (w c : α → ℚ)
    (hw : ∀ a ∈ A, 0 ≤ w a) (hc : ∀ a ∈ A, 0 ≤ c a)
    (hneg : (∑ a ∈ A, w a * c a) < 0) : False := by
  have hsum : 0 ≤ ∑ a ∈ A, w a * c a :=
    Finset.sum_nonneg (fun a ha => mul_nonneg (hw a ha) (hc a ha))
  exact (not_lt_of_ge hsum) hneg

/-- Triplication and full-coordinate padding reach the excluded boundary. -/
theorem boundary_padding (q h : ℤ) (hb : 5 * h ≤ 2 * q) :
    0 ≤ 2 * q - 5 * h ∧
    3 * q + (2 * q - 5 * h) = 5 * (q - h) ∧
    3 * h + (2 * q - 5 * h) = 2 * (q - h) := by
  constructor
  · omega
  constructor <;> ring

end FleetHelpers.OccupancyEightObstruction
