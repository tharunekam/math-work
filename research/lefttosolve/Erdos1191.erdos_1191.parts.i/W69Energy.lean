import Mathlib

open scoped BigOperators
open Finset

namespace W69Energy

/-- The energy bound depends on prefix counts only where the weight changes.
A flat initial weight allows arbitrary deficits inside that initial segment. -/
theorem prefix_square_energy_at_drops (b v : ℕ → ℝ) (n : ℕ)
    (hfinal : 0 ≤ v n * ∑ i ∈ range n, (b i - v i))
    (hdrop : ∀ j < n, 0 ≤ (v j - v (j + 1)) * ∑ i ∈ range (j + 1), (b i - v i)) :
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
          sub_nonneg.mp (by simpa only [sub_mul] using hdrop k hk)
        _ = v k * (∑ i ∈ range k, (b i - v i)) + v k * (b k - v k) := by
          rw [sum_range_succ, mul_add]
        _ ≤ ∑ i ∈ range (k + 1), v i * (b i - v i) := by
          rw [sum_range_succ]
          exact add_le_add (ih hk.le) le_rfl
  have he : 0 ≤ ∑ i ∈ range n, v i * (b i - v i) :=
    hfinal.trans (weighted n le_rfl)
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

/-- A nonnegative decreasing profile minimizes quadratic energy among profiles
with at least as much mass in every initial segment. -/
theorem prefix_square_energy (b v : ℕ → ℝ) (n : ℕ)
    (hfinal : 0 ≤ v n) (hdec : ∀ j < n, v (j + 1) ≤ v j)
    (hprefix : ∀ k ≤ n, 0 ≤ ∑ i ∈ range k, (b i - v i)) :
    (∑ i ∈ range n, (v i) ^ 2) ≤ ∑ i ∈ range n, (b i) ^ 2 :=
  prefix_square_energy_at_drops b v n (mul_nonneg hfinal (hprefix n le_rfl))
    fun j hj => mul_nonneg (sub_nonneg.mpr (hdec j hj)) (hprefix (j + 1) hj)

end W69Energy
