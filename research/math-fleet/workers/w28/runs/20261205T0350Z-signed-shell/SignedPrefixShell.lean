import Mathlib

open scoped BigOperators

namespace MathFleet.W28

/-- Exact nonresonance of a squarefree prefix at 3/4 (via 4 ∤ D), and
    cancellation of the thin-coordinate packing and candidate factors. -/
theorem signed_prefix_shell (D x : ℕ) (hD : ¬ 4 ∣ D)
    (s : Finset ℕ) (c : ℕ → ℝ) (K : ℝ) (hK : 0 < K)
    (hc : ∀ i ∈ s, 0 ≤ c i) :
    (4 * x ≠ 3 * D) ∧
      (∏ i ∈ s, min (c i) K) * (∏ i ∈ s, (1 + c i / K)) ≤
        (2 : ℝ) ^ s.card * ∏ i ∈ s, c i := by
  constructor
  · intro he
    apply hD
    omega
  · classical
    have hsingle : ∀ a : ℝ, 0 ≤ a → min a K * (1 + a / K) ≤ 2 * a := by
      intro a ha
      by_cases h : a ≤ K
      · rw [min_eq_left h]
        have hdiv : a / K ≤ 1 := (div_le_iff₀ hK).2 (by simpa using h)
        nlinarith [mul_nonneg ha (sub_nonneg.mpr hdiv)]
      · have h' : K ≤ a := le_of_lt (lt_of_not_ge h)
        rw [min_eq_right h']
        have he : K * (a / K) = a := by field_simp [ne_of_gt hK] <;> ring
        linarith
    calc
      (∏ i ∈ s, min (c i) K) * (∏ i ∈ s, (1 + c i / K)) =
          ∏ i ∈ s, (min (c i) K * (1 + c i / K)) := by rw [Finset.prod_mul_distrib]
      _ ≤ ∏ i ∈ s, (2 * c i) := by
        apply Finset.prod_le_prod
        · intro i hi
          have hci := hc i hi
          exact mul_nonneg (le_min hci hK.le) (by positivity)
        · intro i hi
          exact hsingle _ (hc i hi)
      _ = (2 : ℝ) ^ s.card * ∏ i ∈ s, c i := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]

end MathFleet.W28
