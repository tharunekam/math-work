import Mathlib

/-! Quantifiers and interval arithmetic for the characteristic-two construction. -/

namespace W68BinaryBands

/-- At the chosen even offset the lower square exceeds the bottom of the
rectangular construction by exactly a square independent of the degree. -/
theorem lower_gap (k c : ℕ) :
    (k + c + 1) ^ 2 = k * (k + 2 * c + 2) + (c + 1) ^ 2 := by ring

/-- For every positive loss, the whole registered band fits in the single
interval provided by the rectangular finite-field construction. -/
theorem subset_interval {k q c N : ℕ} (hc : 1 ≤ c) (hq : q = k + 2 * c + 2)
    (lo : (k + c + 1) ^ 2 ≤ N) (hi : N < (k + c + 3) ^ 2) :
    k * q ≤ N ∧ N ≤ q ^ 2 := by
  constructor
  · rw [hq]
    rw [lower_gap] at lo
    omega
  · have hs : k + c + 3 ≤ q := by omega
    exact (Nat.le_of_lt hi).trans (Nat.pow_le_pow_left hs 2)

private theorem le_pow_two (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => decide
  | succ m ih => rw [pow_succ]; omega

/-- The exact finite-field interval statement implies arbitrarily high, completely
covered even-degree bands at every positive loss. -/
theorem arbitrarily_large_covered_bands (realizable : ℕ → ℕ → Prop)
    (binary : ∀ m k N : ℕ, 2 ≤ k → k + 2 ≤ 2 ^ m → k % 2 = 0 →
      k * 2 ^ m ≤ N → N ≤ (2 ^ m) ^ 2 → realizable k N)
    (c K : ℕ) (hc : 1 ≤ c) :
    ∃ k : ℕ, K ≤ k ∧ k % 2 = 0 ∧ ∀ N : ℕ,
      (k + c + 1) ^ 2 ≤ N → N < (k + c + 3) ^ 2 → realizable k N := by
  let m := K + 2 * c + 4
  let q := 2 ^ (m + 1)
  let k := q - (2 * c + 2)
  have room : K + 2 * c + 6 ≤ q := by
    have h : (m + 1) + 1 ≤ q := le_pow_two (m + 1)
    dsimp [m] at h
    omega
  have hrel : q = k + 2 * c + 2 := by dsimp [k]; omega
  have hq_even : q % 2 = 0 := by simp [q, pow_succ]
  have hk_even : k % 2 = 0 := by omega
  have hk : K ≤ k := by omega
  refine ⟨k, hk, hk_even, ?_⟩
  intro N hlo hhi
  obtain ⟨low, high⟩ := subset_interval hc hrel hlo hhi
  exact binary (m + 1) k N (by omega) (show k + 2 ≤ q by omega) hk_even low high

end W68BinaryBands
