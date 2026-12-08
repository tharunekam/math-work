import Mathlib

namespace W163.SidonPairCorner

theorem triangleMean :
    ((0 : ℚ) + 1 + 2 + 2) / 4 = 5/4 := by norm_num

theorem triangleLoss :
    (2 : ℚ) - (0 + 1 + 2 + 2) / 4 = 3/4 := by norm_num

theorem lossBases :
    (1 : ℚ)/2 = 2/4 ∧ (3 : ℚ)/4 = 3/4 ∧
    (3 : ℚ)/4 + 1/4 = 4/4 ∧
    (3 : ℚ)/4 + 1/4 + 1/5 = (6/25)*5 := by norm_num

theorem quarterStep (m : ℕ) (hm : 4 ≤ m) (l : ℝ)
    (hl : l ≤ (m : ℝ)/4) :
    l + 1/((m : ℝ)+1) ≤ ((m : ℝ)+1)/4 := by
  have h : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (m : ℝ)+1 := by linarith
  have hrec : 1/((m : ℝ)+1) ≤ (1 : ℝ)/4 := by
    apply (div_le_iff₀ hp).2
    linarith
  linarith

theorem largeStep (m : ℕ) (hm : 5 ≤ m) (l : ℝ)
    (hl : l ≤ (6/25 : ℝ)*m) :
    l + 1/((m : ℝ)+1) ≤ (6/25 : ℝ)*((m : ℝ)+1) := by
  have h : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (m : ℝ)+1 := by linarith
  have hrec : 1/((m : ℝ)+1) ≤ (6/25 : ℝ) := by
    apply (div_le_iff₀ hp).2
    linarith
  linarith

theorem stabilityGap (m l : ℝ) (hl : l ≤ (6/25)*m) :
    l ≤ m/4-m/100 := by linarith

#print axioms triangleMean
#print axioms triangleLoss
#print axioms lossBases
#print axioms quarterStep
#print axioms largeStep
#print axioms stabilityGap

end W163.SidonPairCorner
