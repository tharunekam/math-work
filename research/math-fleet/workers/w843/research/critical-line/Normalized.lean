import PairFacts
import ExponentPairs

/-! Removing the square-root normalization turns the two exponent-pair estimates into dyadic bounds on the critical line. -/

namespace Fleet687.ClassicalPairs

open Expdb

private theorem normalize_majorant (k l ε : ℝ) {T N : ℝ} (ht : 0 < T) (hn : 0 < N) :
    ((T/N)^(k+ε) * N^(l+ε)) / Real.sqrt N =
      (T^k * N^(l-k-1/2)) * T^ε := by
  rw [Real.div_rpow ht.le hn.le, Real.sqrt_eq_rpow, Real.rpow_add ht,
    show l-k-1/2 = (l+ε)-(k+ε)-1/2 by ring, Real.rpow_sub hn, Real.rpow_sub hn]
  ring

/-- The actual exponential sums for the logarithmic phase satisfy the normalized Titchmarsh bound. -/
theorem normalized_log_sum {ε : ℝ} (loss : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T N : ℝ) (a b : ℕ),
      1 ≤ N → N ≤ T → IsDyadicSubinterval N a b →
      ‖exponentialSumAt Real.log T N a b‖ ≤ C * Real.sqrt N * T^((27:ℝ)/164+ε) := by
  obtain ⟨⟨c₁, h₁, first⟩, ⟨c₂, h₂, dual⟩⟩ := titchmarsh_log_sums loss
  refine ⟨max c₁ c₂, h₁.trans (le_max_left _ _), ?_⟩
  intro T N a b hN hNT segment
  have npos : 0 < N := zero_lt_one.trans_le hN
  have tpos : 0 < T := npos.trans_le hNT
  have sqpos : 0 < Real.sqrt N := Real.sqrt_pos.2 npos
  have apply_pair (c k l : ℝ) (cpos : 0 ≤ c) (cm : c ≤ max c₁ c₂)
      (estimate : ‖exponentialSumAt Real.log T N a b‖ ≤ c*((T/N)^(k+ε)*N^(l+ε)))
      (scale : T^k * N^(l-k-1/2) ≤ T^((27:ℝ)/164)) :
      ‖exponentialSumAt Real.log T N a b‖ ≤ max c₁ c₂ * Real.sqrt N * T^((27:ℝ)/164+ε) := by
    have normalized :
        ‖exponentialSumAt Real.log T N a b‖ / Real.sqrt N ≤ max c₁ c₂ * T^((27:ℝ)/164+ε) := by
      calc
        _ ≤ (c*((T/N)^(k+ε)*N^(l+ε))) / Real.sqrt N := div_le_div_of_nonneg_right estimate sqpos.le
        _ = c*(((T/N)^(k+ε)*N^(l+ε))/Real.sqrt N) := by ring
        _ = c*((T^k * N^(l-k-1/2))*T^ε) := by rw [normalize_majorant k l ε tpos npos]
        _ ≤ c*(T^((27:ℝ)/164)*T^ε) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right scale (by positivity)) cpos
        _ ≤ max c₁ c₂ * T^((27:ℝ)/164+ε) := by
          rw [Real.rpow_add tpos]
          exact mul_le_mul_of_nonneg_right cm (by positivity)
    calc
      _ ≤ (max c₁ c₂ * T^((27:ℝ)/164+ε)) * Real.sqrt N := (div_le_iff₀ sqpos).mp normalized
      _ = _ := by ring
  rcases le_total N (T^((1:ℝ)/2)) with small | large
  · apply apply_pair c₁ (11/82) (57/82) (by linarith) (le_max_left _ _) (first T N a b hN hNT segment)
    rw [show (57:ℝ)/82-11/82-1/2 = 5/82 by norm_num]
    exact ExponentPairs.small_scale tpos npos.le small
  · apply apply_pair c₂ (8/41) (26/41) (by linarith) (le_max_right _ _) (dual T N a b hN hNT segment)
    rw [show (26:ℝ)/41-8/41-1/2 = -(5:ℝ)/82 by norm_num]
    exact ExponentPairs.large_scale tpos large

#print axioms normalized_log_sum

end Fleet687.ClassicalPairs
