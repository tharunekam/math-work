import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Arithmetic support for a restricted Harborth-seed investigation.
This file does not prove Erdős 1082(i), any cardinality bound, or the
geometric interpretation of the three moment polynomials.
-/

namespace HarborthResearch

def momentOne (ρ R : ℝ) : ℝ := 8 * R + 4 * (1 + ρ)
def momentTwo (ρ R : ℝ) : ℝ :=
  8 * R ^ 2 + 16 * (1 + ρ) * R + 4 * (1 + ρ ^ 2)
def momentThree (ρ R : ℝ) : ℝ :=
  8 * R ^ 3 + 36 * (1 + ρ) * R ^ 2 + 36 * (1 + ρ ^ 2) * R +
    4 * (1 + ρ ^ 3)

/-- For the two roots of `ρ²-4ρ+1`, equality of the first three
moment differences identifies the omitted member of the four-value palette. -/
theorem omitted_distance_unique (ρ R R' c d : ℝ)
    (hρ : ρ ^ 2 = 4 * ρ - 1)
    (hc : c = 2 ∨ c = 4 ∨ c = 2 * ρ ∨ c = 4 * ρ)
    (hd : d = 2 ∨ d = 4 ∨ d = 2 * ρ ∨ d = 4 * ρ)
    (h₁ : momentOne ρ R - c = momentOne ρ R' - d)
    (h₂ : momentTwo ρ R - c ^ 2 = momentTwo ρ R' - d ^ 2)
    (h₃ : momentThree ρ R - c ^ 3 = momentThree ρ R' - d ^ 3) :
    c = d := by
  by_contra hne
  have hR' : R' = R + (d - c) / 8 := by
    dsimp [momentOne] at h₁
    linarith
  rw [hR'] at h₂ h₃
  have hp : (d - c) * (16 * R - 9 * c - 7 * d + 16 * (1 + ρ)) = 0 := by
    dsimp [momentTwo] at h₂
    nlinarith only [h₂]
  have hR : R = (9 * c + 7 * d) / 16 - (1 + ρ) := by
    rcases mul_eq_zero.mp hp with h | h
    · exact False.elim (hne (by linarith))
    · linarith
  rw [hR] at h₃
  dsimp [momentThree] at h₃
  have hρ₃ : ρ ^ 3 = 15 * ρ - 4 := by
    have hm := congrArg (fun x : ℝ => ρ * x) hρ
    nlinarith only [hρ, hm]
  rcases hc with rfl | rfl | rfl | rfl <;>
    rcases hd with rfl | rfl | rfl | rfl <;>
    first | exact hne rfl | nlinarith only [hρ, hρ₃, h₃]

#print axioms omitted_distance_unique

end HarborthResearch
