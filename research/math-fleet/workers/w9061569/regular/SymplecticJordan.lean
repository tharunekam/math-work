import Mathlib

namespace Erdos552

/-- Half-multiplicity of size j after squaring paired root blocks. -/
def jordanHalfCount (b : ℕ → ℕ) (j : ℕ) : ℕ :=
  2 * b (2*j) + b (2*j-1) + b (2*j+1)

/-- Sum of half-multiplicities on an interval starting at l. -/
def jordanWindow (b : ℕ → ℕ) (l : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => jordanWindow b l m + jordanHalfCount b (l+m)

/-- Adjacent-pair contributions cancel modulo two in an interval. -/
theorem jordan_window_parity (b : ℕ → ℕ) (l m : ℕ) :
    jordanWindow b l m % 2 = (b (2*l-1) + b (2*(l+m)-1)) % 2 := by
  induction m with
  | zero =>
    simp only [jordanWindow, Nat.add_zero]
    omega
  | succ m ih =>
    have h : 2*(l+m)+1 = 2*(l+(m+1))-1 := by omega
    simp only [jordanWindow, jordanHalfCount, Nat.succ_eq_add_one]
    rw [h]
    omega

/-- An isolated positive block size above one has even half-multiplicity. -/
theorem jordan_isolated_half_count (b : ℕ → ℕ) (j : ℕ) (hj : 2 ≤ j)
    (hlo : jordanHalfCount b (j-1) = 0)
    (hhi : jordanHalfCount b (j+1) = 0) :
    jordanHalfCount b j % 2 = 0 := by
  unfold jordanHalfCount at *
  have h1 : 2*(j-1)+1 = 2*j-1 := by omega
  have h2 : 2*(j+1)-1 = 2*j+1 := by omega
  rw [h1] at hlo
  rw [h2] at hhi
  omega

/-- The two isolated size-four blocks in the 25-vertex certificate. -/
theorem jordan_four_block_exclusion (b : ℕ → ℕ)
    (h3 : jordanHalfCount b 3 = 0)
    (h5 : jordanHalfCount b 5 = 0) : jordanHalfCount b 4 ≠ 1 := by
  have h := jordan_isolated_half_count b 4 (by omega) h3 h5
  omega

#print axioms Erdos552.jordan_window_parity
#print axioms Erdos552.jordan_isolated_half_count
#print axioms Erdos552.jordan_four_block_exclusion

end Erdos552
