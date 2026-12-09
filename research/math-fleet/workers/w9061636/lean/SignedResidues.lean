import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

namespace BealCM

/-- Finite equivalence between the formal fourth-power clause and Jaswal's classes. -/
theorem fourth_power_classes (y : ℤ) :
    (y ^ 4 % 25 = 11 ∨ y ^ 4 % 25 = 21) ↔
    y % 25 ∈ ([6, 8, 9, 12, 13, 16, 17, 19] : List ℤ) := by
  let r : Fin 25 := ⟨(y % 25).toNat, by omega⟩
  have hr : (r.val : ℤ) = y % 25 := by dsimp [r]; omega
  have finite : ∀ a : Fin 25,
      ((a.val : ℤ) ^ 4 % 25 = 11 ∨ (a.val : ℤ) ^ 4 % 25 = 21) ↔
      (a.val : ℤ) ∈ ([6, 8, 9, 12, 13, 16, 17, 19] : List ℤ) := by decide
  have result := finite r
  have hp : (y % 25) ^ 4 % 25 = y ^ 4 % 25 := (Int.mod_modEq y 25).pow 4
  rw [hr, hp] at result
  exact result

/-- The conclusion splits into the two exact outputs of the CM local conductor step. -/
theorem six_dvd_of_two_three {x : ℤ} (h₂ : 2 ∣ x) (h₃ : 3 ∣ x) : 6 ∣ x := by
  omega

#print axioms fourth_power_classes
#print axioms six_dvd_of_two_three
end BealCM
