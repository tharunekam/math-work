import Mathlib

open scoped BigOperators
open Finset

namespace W69Energy

/-- A nonnegative decreasing profile minimizes quadratic energy among profiles
with at least as much mass in every initial segment. Only its final value
needs an explicit sign assumption. -/
theorem prefix_square_energy (b v : ℕ → ℝ) (n : ℕ)
    (hfinal : 0 ≤ v n) (hdec : ∀ j < n, v (j + 1) ≤ v j)
    (hprefix : ∀ k ≤ n, 0 ≤ ∑ i ∈ range k, (b i - v i)) :
    (∑ i ∈ range n, (v i) ^ 2) ≤ ∑ i ∈ range n, (b i) ^ 2 := by
  have weighted : ∀ k ≤ n,
      v k * (∑ i ∈ range k, (b i - v i)) ≤
        ∑ i ∈ range k, v i * (b i - v i) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hkn
      have hk : k < n := by omega
      calc
        v (k + 1) * (∑ i ∈ range (k + 1), (b i - v i)) ≤
            v k * (∑ i ∈ range (k + 1), (b i - v i)) :=
          mul_le_mul_of_nonneg_right (hdec k hk) (hprefix (k + 1) hkn)
        _ = v k * (∑ i ∈ range k, (b i - v i)) + v k * (b k - v k) := by
          rw [sum_range_succ, mul_add]
        _ ≤ ∑ i ∈ range (k + 1), v i * (b i - v i) := by
          rw [sum_range_succ]
          exact add_le_add_right (ih hk.le) _
  have he : 0 ≤ ∑ i ∈ range n, v i * (b i - v i) :=
    (mul_nonneg hfinal (hprefix n le_rfl)).trans (weighted n le_rfl)
  calc
    (∑ i ∈ range n, (v i) ^ 2) ≤
        (∑ i ∈ range n, (v i) ^ 2) + 2 * ∑ i ∈ range n, v i * (b i - v i) := by
      linarith
    _ = ∑ i ∈ range n, ((v i) ^ 2 + 2 * (v i * (b i - v i))) := by
      rw [sum_add_distrib, mul_sum]
    _ ≤ ∑ i ∈ range n, (b i) ^ 2 := by
      apply sum_le_sum
      intro i _
      nlinarith [sq_nonneg (b i - v i)]

end W69Energy
