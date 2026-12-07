import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

/-!
The 196-square assembled from the scale-49 domino and its distinct-scale
half-square consumes 28 of the first 98 oblongs. Its exact complementary
area cannot be the sum of two natural squares, even allowing a zero side.
-/
namespace W101.Scale49Residual

def remaining : List ℕ := [3,4,13,14,17,18,21,22,25,26,27,28,33,34,37,38,39,40,41,42,43,44,45,46,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96]

theorem remaining_card : remaining.length = 70 := by decide +kernel

theorem remaining_area : (remaining.map (fun k => k*(k+1))).sum = 284984 := by
  decide +kernel

set_option maxRecDepth 12000 in
theorem nonsquare_remainders :
    ∀ i : Fin 534, (284984-i.val^2).sqrt^2 ≠ 284984-i.val^2 := by
  decide +kernel

theorem no_two_squares (a b : ℕ) : a^2+b^2 ≠ 284984 := by
  intro sum
  have bound : a < 534 := by
    by_contra! large
    have h : (534 : ℕ)^2 ≤ a^2 := Nat.pow_le_pow_left large 2
    norm_num at h
    omega
  have rest : 284984-a^2 = b^2 := by omega
  apply nonsquare_remainders ⟨a,bound⟩
  change (284984-a^2).sqrt^2 = 284984-a^2
  rw [rest, Nat.sqrt_eq' b]

theorem complement_needs_three (a b : ℕ) :
    a^2+b^2 ≠ (remaining.map (fun k => k*(k+1))).sum := by
  rw [remaining_area]
  exact no_two_squares a b

#print axioms no_two_squares
#print axioms complement_needs_three
end W101.Scale49Residual
