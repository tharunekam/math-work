import Mathlib

namespace MordellReplayExamples

-- Keep the real casts visible to exact_mod_cast at the proof boundary.
example (A B C : ℤ) :
    (let a : ℝ := A;
     let b : ℝ := B;
     let c : ℝ := C;
    -1 < c → c < 9 → -1 < b - 2*c → b - 2*c < 3 →
    -2 < a - 8*c → a - 8*c < 2 →
    0 ≤ c ∧ c ≤ 8 ∧ -1 < B - 2*C ∧ B - 2*C < 3 ∧ -2 < A - 8*C ∧ A - 8*C < 2) := by
  intro a b c hcneg hcup hbneg hbup haneg haup
  have hci0 : (-1 : ℤ) < C := by
    dsimp only [c] at hcneg
    exact_mod_cast hcneg
  have hci1 : C < (9 : ℤ) := by
    dsimp only [c] at hcup
    exact_mod_cast hcup
  have ci0 : 0 ≤ C := by omega
  have ci8 : C ≤ 8 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [c]
    exact_mod_cast ci0
  · dsimp only [c]
    exact_mod_cast ci8
  · dsimp only [b, c] at hbneg
    exact_mod_cast hbneg
  · dsimp only [b, c] at hbup
    exact_mod_cast hbup
  · dsimp only [a, c] at haneg
    exact_mod_cast haneg
  · dsimp only [a, c] at haup
    exact_mod_cast haup

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
/-- A declaration docstring can go immediately before the declaration. -/
private theorem doc_after_options (n : ℤ) : n + 0 = n := by simp

example (h : ℤ) (e : h^2 = 82 * (0 : ℤ)^2 - 8) : h^2 = -8 := by
  norm_num at e
  exact e

example (h : ℤ) (e : h^2 = 82 * (0 : ℤ)^2 - 729) : h^2 = -729 := by
  norm_num at e
  exact e

example (h : ℤ) (e : h^2 = 82 * (1 : ℤ)^2 - 729) : h^2 = -647 := by
  norm_num at e
  exact e

example (h : ℤ) (e : h^2 = 82 * (2 : ℤ)^2 - 729) : h^2 = -401 := by
  norm_num at e
  exact e

example (b : ℤ) (bp : 1 ≤ |b|) : 1 ≤ |b| * |b| := by
  nlinarith [mul_self_le_mul_self (show (0 : ℤ) ≤ 1 by decide) bp]

private abbrev Quad := Zsqrtd (82 : ℤ)

-- Restrict simp to the integer cast of the whole integer power.
example (A : ℤ) (T : Quad) : (((A^3 : ℤ) : Quad) * T).re = A^3 * T.re := by
  simp only [Zsqrtd.re_mul, Zsqrtd.intCast_val, mul_zero, zero_mul, add_zero]

example (A : ℤ) (T : Quad) : (((A^3 : ℤ) : Quad) * T).im = A^3 * T.im := by
  simp only [Zsqrtd.im_mul, Zsqrtd.intCast_val, zero_mul, add_zero]

end MordellReplayExamples
