import Mathlib

/-!
# Arithmetic for the restricted private-neighbor case

The hypotheses are explicit counting bounds, not assertions about all C4-free
graphs. In a graph application the linear covering bound must retain its
all-roots-private hypothesis. This lemma cannot discharge the general root.
-/

namespace Erdos159Research

/-- Convert a linear cover and a cubic edge-square budget to a cubic cover-square budget. -/
theorem cover_square_le_sixteen_cube (N a e : ℕ)
    (hcover : N ≤ 3 * a + e) (hedges : e ^ 2 ≤ a ^ 3) :
    N ^ 2 ≤ 16 * a ^ 3 := by
  have hcross : 2 * a * e ≤ a ^ 2 + e ^ 2 := by
    have hreal : 2 * (a : ℝ) * (e : ℝ) ≤ (a : ℝ) ^ 2 + (e : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((a : ℝ) - (e : ℝ))]
    exact_mod_cast hreal
  have hsmall : a ^ 2 ≤ a ^ 3 := by
    by_cases ha : a = 0
    · simp [ha]
    · have ha1 : 1 ≤ a := by omega
      have h := Nat.mul_le_mul_left (a ^ 2) ha1
      simpa [pow_succ] using h
  have hsquare : N ^ 2 ≤ (3 * a + e) ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul hcover hcover
  nlinarith

end Erdos159Research
