import Expdb.ExponentialSums.ExponentPairsNonAsymptotic
import Expdb.ExponentialSums.LogPhase

/-! Two complementary exponent pairs give explicit bounds on logarithmic-phase sums. -/

namespace Fleet687.ClassicalPairs

open Expdb

theorem first_pair : IsExponentPair (11/82) (57/82) := by
  have h := isExponentPair_zero_one.vanDerCorputB.vanDerCorputA.vanDerCorputA.vanDerCorputA.vanDerCorputB.vanDerCorputA
  convert h using 1 <;> norm_num [vanDerCorputA, vanDerCorputB]

theorem complementary_pair : IsExponentPair (8/41) (26/41) := by
  have h := first_pair.vanDerCorputB
  convert h using 1 <;> norm_num [vanDerCorputB]

theorem log_phase (P : ℕ) {δ : ℝ} (positive : 0 < δ) :
    IsApproximateModelPhaseFunction Real.log 1 P δ := by
  constructor
  · exact Real.contDiffOn_log.mono fun u hu ↦ by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one hu.1)
  · intro p _ u
    rw [modelPhaseErrorAt, iteratedDerivWithin_log_eq_rpow_neg_one p u, sub_self, norm_zero]
    exact positive.le

theorem log_sum_of_pair {k l : ℝ} (pair : IsExponentPair k l) {ε : ℝ} (loss : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T N : ℝ) (a b : ℕ),
      1 ≤ N → N ≤ T → IsDyadicSubinterval N a b →
      ‖exponentialSumAt Real.log T N a b‖ ≤ C * ((T/N)^(k+ε) * N^(l+ε)) := by
  obtain ⟨δ, hδ, P, _, C, hC, bound⟩ :=
    isExponentPairBound_iff_nonAsymptotic.mp pair.bound ε loss 1 zero_lt_one
  refine ⟨C, hC, ?_⟩
  intro T N a b hN hNT segment
  exact bound T N Real.log a b hN hNT (log_phase P hδ) segment

theorem titchmarsh_log_sums {ε : ℝ} (loss : 0 < ε) :
    (∃ C : ℝ, 1 ≤ C ∧ ∀ (T N : ℝ) (a b : ℕ),
      1 ≤ N → N ≤ T → IsDyadicSubinterval N a b →
      ‖exponentialSumAt Real.log T N a b‖ ≤ C * ((T/N)^((11:ℝ)/82+ε) * N^((57:ℝ)/82+ε))) ∧
    (∃ C : ℝ, 1 ≤ C ∧ ∀ (T N : ℝ) (a b : ℕ),
      1 ≤ N → N ≤ T → IsDyadicSubinterval N a b →
      ‖exponentialSumAt Real.log T N a b‖ ≤ C * ((T/N)^((8:ℝ)/41+ε) * N^((26:ℝ)/41+ε))) :=
  ⟨log_sum_of_pair first_pair loss, log_sum_of_pair complementary_pair loss⟩

#print axioms first_pair
#print axioms complementary_pair
#print axioms log_phase
#print axioms log_sum_of_pair
#print axioms titchmarsh_log_sums

end Fleet687.ClassicalPairs
