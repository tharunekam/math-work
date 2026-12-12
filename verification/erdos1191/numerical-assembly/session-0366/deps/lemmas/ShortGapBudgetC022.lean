import lemmas.WeightedSidonCollisionC022

/-!
# Finite weighted short-gap bound for Erdős 1191(i)

This counting step follows the weighted incidence argument of polarized-9c42,
building on W96 and the work of sessions 3727 and e7c4. Formalization by c022.
Each positive short gap occurs for at most one increasing pair of low marks.
-/

namespace ShortGapBudgetC022

open Finset EndpointGapInvolution WeightedSidonCollisionC022

/-- Consistency identifies the endpoints from the gap of an increasing pair. -/
theorem short_gap_injOn {b : ℕ → ℕ} (code : Consistent b)
    (P : Finset ℕ) (K : ℕ) (hP : ∀ a ∈ P, Mark b a) :
    Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1) (↑(shortPairs P K) : Set (ℕ × ℕ)) := by
  intro p hp q hq hgap
  obtain ⟨hp', _⟩ := mem_filter.mp hp
  obtain ⟨hq', _⟩ := mem_filter.mp hq
  obtain ⟨hpP, hltp⟩ := mem_filter.mp hp'
  obtain ⟨hqP, hltq⟩ := mem_filter.mp hq'
  obtain ⟨ha, hc⟩ := mem_product.mp hpP
  obtain ⟨hu, hv⟩ := mem_product.mp hqP
  have hend := WeightedSidonBridgeC022.marked_gap_endpoints code
    (hP _ ha) (hP _ hc) (hP _ hu) (hP _ hv) hltp hltq hgap
  exact Prod.ext hend.1 hend.2

/-- The interval of possible positive gaps has exactly `K` elements. -/
theorem short_pair_card {b : ℕ → ℕ} (code : Consistent b)
    (P : Finset ℕ) (K : ℕ) (hP : ∀ a ∈ P, Mark b a) :
    (shortPairs P K).card ≤ K := by
  calc
    (shortPairs P K).card ≤ (Icc 1 K).card := by
      refine card_le_card_of_injOn (fun p : ℕ × ℕ => p.2 - p.1) ?_
        (short_gap_injOn code P K hP)
      intro p hp
      obtain ⟨hinc, hmax⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨Nat.sub_pos_of_lt (mem_filter.mp hinc).2, hmax⟩
    _ = K := by simp

/-- Each short pair contributes at most `U²`, with at most one pair per gap. -/
theorem short_gap_budget {b : ℕ → ℕ} (code : Consistent b)
    (P : Finset ℕ) (w : ℕ → ℕ) (K U : ℕ)
    (hP : ∀ a ∈ P, Mark b a) (hw : ∀ a ∈ P, w a ≤ U) :
    lowShortWeight P w K ≤ K * U ^ 2 := by
  calc
    lowShortWeight P w K ≤ ∑ _p ∈ shortPairs P K, U ^ 2 := by
      refine sum_le_sum fun p hp => ?_
      have hinc := (mem_filter.mp hp).1
      obtain ⟨ha, hc⟩ := mem_product.mp (mem_filter.mp hinc).1
      rw [pairWeight, pow_two]
      exact Nat.mul_le_mul (hw _ ha) (hw _ hc)
    _ = (shortPairs P K).card * U ^ 2 := by simp only [sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ K * U ^ 2 := Nat.mul_le_mul_right _ (short_pair_card code P K hP)

end ShortGapBudgetC022

#print axioms ShortGapBudgetC022.short_gap_injOn
#print axioms ShortGapBudgetC022.short_pair_card
#print axioms ShortGapBudgetC022.short_gap_budget
