import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace VegaCycleProfiles
noncomputable section

def single (x : ℝ) := (338-286*x+248*x^2)/16900
def low (x : ℝ) := (338-416*x+328*x^2)/16900
def high (x : ℝ) := (260*x+40*x^2)/16900
def early (x : ℝ) := (338-676*x+588*x^2)/16900
def middle (x : ℝ) := (390*x-140*x^2)/16900
def two (x : ℝ) := if x≤13/18 then low x else high x
def three (x : ℝ) := if x≤13/28 then early x else if x≤13/18 then middle x else high x

theorem ordered (x : ℝ) (h0 : 0≤x) (h1 : x≤1) : three x≤two x ∧ two x≤single x := by
  have nonneg : 0≤1-x := sub_nonneg.mpr h1
  constructor
  · by_cases a : x≤13/28
    · have b : x≤13/18 := by linarith
      simp only [three,two,if_pos a,if_pos b,early,low]
      nlinarith only [mul_nonneg h0 nonneg]
    · by_cases b : x≤13/18
      · simp only [three,two,if_neg a,if_pos b,middle,low]
        have u : 0≤13-18*x := by linarith
        nlinarith only [mul_nonneg u nonneg]
      · simp [three,two,a,b]
  · by_cases b : x≤13/18
    · simp only [two,if_pos b,single,low]
      have u : 0≤130-80*x := by linarith
      nlinarith only [mul_nonneg h0 u]
    · simp only [two,if_neg b,single,high]
      have u : 0≤338-208*x := by linarith
      nlinarith only [mul_nonneg nonneg u]

theorem single_square (x : ℝ) : single x = 15/992+(248/16900)*(x-143/248)^2 := by
  unfold single
  ring

theorem least_worst (x : ℝ) : 15/992≤single x ∧ (single x = 15/992 ↔ x=143/248) := by
  rw [single_square]
  constructor
  · nlinarith only [sq_nonneg (x-143/248)]
  · constructor
    · intro h
      have hsq : (x-143/248)^2=0 := by linarith
      have hz : x-143/248=0 := by simpa only [sq_eq_zero_iff] using hsq
      linarith
    · rintro rfl
      norm_num

theorem positive_ray_strict (x : ℝ) (h0 : 0<x) (h1 : x≤1) : single x<1/50 := by
  unfold single
  have hh := mul_nonneg h0.le (sub_nonneg.mpr h1)
  nlinarith

end
end VegaCycleProfiles
#print axioms VegaCycleProfiles.ordered
#print axioms VegaCycleProfiles.least_worst
#print axioms VegaCycleProfiles.positive_ray_strict
