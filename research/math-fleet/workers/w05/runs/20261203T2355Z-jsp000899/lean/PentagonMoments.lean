import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Arithmetic support for the regular-pentagon investigation of JSP-000899.
This proves only a polynomial implication. The geometric moment interpretation,
finite-set cardinalities, and the original conjecture are not asserted here.
-/

namespace PentagonResearch

def momentOne (R : ℝ) : ℝ := 5 * (R + 1)
def momentTwo (R : ℝ) : ℝ := 5 * (R ^ 2 + 4 * R + 1)
def momentThree (R : ℝ) : ℝ := 5 * (R ^ 3 + 9 * R ^ 2 + 9 * R + 1)
def momentFour (R : ℝ) : ℝ :=
  5 * (R ^ 4 + 16 * R ^ 3 + 36 * R ^ 2 + 16 * R + 1)

/-- An omitted value satisfying the unit pentagon chord polynomial cannot
be exchanged for a different value while preserving four radial moments. -/
theorem old_distance_swap_unique (R S c d : ℝ)
    (hc : c ^ 2 - 5 * c + 5 = 0)
    (h₁ : momentOne R - c = momentOne S - d)
    (h₂ : momentTwo R - c ^ 2 = momentTwo S - d ^ 2)
    (h₃ : momentThree R - c ^ 3 = momentThree S - d ^ 3)
    (h₄ : momentFour R - c ^ 4 = momentFour S - d ^ 4) :
    c = d := by
  by_contra hne
  have hcd : c - d ≠ 0 := sub_ne_zero.mpr hne
  have hS : S = R + (d - c) / 5 := by
    dsimp [momentOne] at h₁
    linarith
  rw [hS] at h₂ h₃ h₄
  have hp₂ : (c - d) * (-5 * R + 3 * c + 2 * d - 10) = 0 := by
    dsimp [momentTwo] at h₂
    nlinarith only [h₂]
  have hR : R = (3 * c + 2 * d) / 5 - 2 := by
    have h := (mul_eq_zero.mp hp₂).resolve_left hcd
    linarith
  rw [hR] at h₃ h₄
  have hp₃ : (c - d) *
      (2 * c ^ 2 - 4 * c * d - 25 * c + 2 * d ^ 2 - 25 * d + 125) = 0 := by
    dsimp [momentThree] at h₃
    nlinarith only [h₃]
  have hf₃ := (mul_eq_zero.mp hp₃).resolve_left hcd
  have hp₄ : (c - d) *
      (3 * c ^ 3 - 3 * c ^ 2 * d - 38 * c ^ 2 - 3 * c * d ^ 2 -
        74 * c * d + 225 * c + 3 * d ^ 3 - 38 * d ^ 2 + 225 * d - 200) = 0 := by
    dsimp [momentFour] at h₄
    nlinarith only [h₄]
  have hf₄ := (mul_eq_zero.mp hp₄).resolve_left hcd
  have hm := congrArg (fun x : ℝ => (3 * (c + d)) * x) hf₃
  have hsum : c + d = 27 / 5 := by
    nlinarith only [hf₃, hf₄, hm]
  have hd : d = 27 / 5 - c := by linarith
  rw [hd] at hf₃
  have hcval : c = 13 / 5 := by
    nlinarith only [hc, hf₃]
  rw [hcval] at hc
  norm_num at hc

#print axioms old_distance_swap_unique

end PentagonResearch
