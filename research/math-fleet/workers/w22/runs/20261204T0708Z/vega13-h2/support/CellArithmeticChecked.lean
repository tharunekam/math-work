import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace W22Vega13.CellArithmetic

theorem bound18
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : ℝ)
    (htotal : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 = 1)
    (hP : 1 / 2 < x0 + (x1 + (x2 + (x3 + x4))))
    (hJ : x3 + x4 + x5 + x8 < 2 / 5)
    (h01_available : x0+x1+x6+x7+x9+x10+x11+x12 ≤ 1 / 2)
    (h04_mass : x0+x4 ≤ 11 / 50) (h12_mass : x1+x2 ≤ 11 / 50)
    (h23_available : x2+x3+x5+x7+x8+x10+x11+x12 ≤ 1 / 2)
    (h34_mass : x3+x4 ≤ 11 / 50) :
    11 / 50 ≤ x0+x6+x9 := by
  have hf14 : 0 ≤ 2 - 5 * (x3 + x4 + x5 + x8) := by
    linarith only [hJ]
  have hf37 : 0 ≤ 2 * (x0 + x1 + x2 + x3 + x4) - 1 := by
    linarith only [hP]
  have hf38 : 0 ≤ 1 - 2 * (x0 + x1 + x6 + x7 + x9 +
      x10 + x11 + x12) := by linarith only [h01_available]
  have hf39 : 0 ≤ 11 - 50 * (x0 + x4) := by linarith only [h04_mass]
  have hf40 : 0 ≤ 11 - 50 * (x1 + x2) := by linarith only [h12_mass]
  have hf41 : 0 ≤ 1 - 2 * (x2 + x3 + x5 + x7 + x8 +
      x10 + x11 + x12) := by linarith only [h23_available]
  have hf42 : 0 ≤ 11 - 50 * (x3 + x4) := by linarith only [h34_mass]
  linear_combination (norm := ring_nf <;> norm_num) (1/5 : ℝ) * hf14 +
    (1/2 : ℝ) * hf37 + (1/2 : ℝ) * hf38 + (1/50 : ℝ) * hf39 +
    (1/25 : ℝ) * hf40 + (1/2 : ℝ) * hf41 + (1/50 : ℝ) * hf42 + 2 * htotal.symm

#print axioms bound18

theorem bound19
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : ℝ)
    (htotal : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 = 1)
    (hP : 1 / 2 < x0 + (x1 + (x2 + (x3 + x4))))
    (hJ : x3 + x4 + x5 + x8 < 2 / 5)
    (h01_available : x0+x1+x6+x7+x9+x10+x11+x12 ≤ 1 / 2)
    (h04_mass : x0+x4 ≤ 11 / 50) (h12_mass : x1+x2 ≤ 11 / 50)
    (h23_available : x2+x3+x5+x7+x8+x10+x11+x12 ≤ 1 / 2)
    (sym10 : x6 ≤ x5) (sym43 : x9 ≤ x8) :
    11 / 50 ≤ x3+x5+x8 := by
  have hf14 : 0 ≤ 2 - 5 * (x3 + x4 + x5 + x8) := by
    linarith only [hJ]
  have hf34 := sub_nonneg.mpr sym10
  have hf36 := sub_nonneg.mpr sym43
  have hf37 : 0 ≤ 2 * (x0 + x1 + x2 + x3 + x4) - 1 := by
    linarith only [hP]
  have hf38 : 0 ≤ 1 - 2 * (x0 + x1 + x6 + x7 + x9 +
      x10 + x11 + x12) := by linarith only [h01_available]
  have hf39 : 0 ≤ 11 - 50 * (x0 + x4) := by linarith only [h04_mass]
  have hf40 : 0 ≤ 11 - 50 * (x1 + x2) := by linarith only [h12_mass]
  have hf41 : 0 ≤ 1 - 2 * (x2 + x3 + x5 + x7 + x8 +
      x10 + x11 + x12) := by linarith only [h23_available]
  linear_combination (norm := ring_nf <;> norm_num) (1/5 : ℝ) * hf14 + hf34 + hf36 +
    (1/2 : ℝ) * hf37 + (1/2 : ℝ) * hf38 + (1/25 : ℝ) * hf39 +
    (1/25 : ℝ) * hf40 + (1/2 : ℝ) * hf41 + 2 * htotal.symm

#print axioms bound19

theorem cost (u : ℝ) (hl : 11/50 ≤ u) (hu : u ≤ 1/2) : (1/2-u)^2/2 ≤ 1/25 := by
  nlinarith only [mul_nonneg (show 0 ≤ u-11/50 by linarith only [hl])
    (show 0 ≤ 1/2-u by linarith only [hu]), hl, hu]

#print axioms cost
end W22Vega13.CellArithmetic
