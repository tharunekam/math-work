import BlockFactorial

namespace Fleet687.Rosser

open Finset

/-- The weight of any family of distinct k-subsets of a band is bounded by
the kth power of the band's reciprocal mass divided by k factorial. -/
theorem distinct_rank_bound {ι : Type*} (P : Finset ι) (A : Finset (Finset ι))
    (v : ι → ℝ) (k : ℕ) {S : ℝ} (nonneg : ∀ i, 0 ≤ v i)
    (family : A ⊆ P.powersetCard k) (mass : ∑ i ∈ P, v i ≤ S) :
    ∑ T ∈ A, ∏ i ∈ T, v i ≤ S^k / k.factorial := by
  classical
  have all : (∑ T ∈ A, ∏ i ∈ T, v i) ≤ Fleet687.Bonferroni.rankMass P v k := by
    apply Finset.sum_le_sum_of_subset_of_nonneg family
    intro T _ _
    exact Finset.prod_nonneg (fun i _ => nonneg i)
  apply (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k) : (0:ℝ)<k.factorial)).mpr
  calc
    _ = (k.factorial : ℝ)*(∑ T ∈ A, ∏ i ∈ T, v i) := mul_comm _ _
    _ ≤ (k.factorial : ℝ)*Fleet687.Bonferroni.rankMass P v k :=
      mul_le_mul_of_nonneg_left all (Nat.cast_nonneg _)
    _ ≤ (∑ i ∈ P, v i)^k := Fleet687.Bonferroni.factorial_rankMass P v nonneg k
    _ ≤ S^k := pow_le_pow_left₀ (sum_nonneg (fun i _ => nonneg i)) mass k

/-- Group the distinct prime subsets by rank, allowing an arbitrary positive
terminal payoff for each incoming state of the next band. -/
theorem ranked_family_bound {ι : Type*} (P : Finset ι) (A : Finset (Finset ι))
    (v : ι → ℝ) (g : ℕ → ℝ) {S : ℝ} (nonneg : ∀ i, 0≤v i) (gpos : ∀ k, 0≤g k)
    (subsets : ∀ T ∈ A, T ⊆ P) (mass : ∑ i ∈ P, v i ≤ S) :
    ∑ T ∈ A, (∏ i ∈ T, v i)*g T.card ≤
      ∑ k ∈ range (P.card+1), (S^k / k.factorial)*g k := by
  classical
  calc
    _ = ∑ T ∈ A, ∑ k ∈ range (P.card+1),
          if T.card=k then (∏ i ∈ T, v i)*g k else 0 := by
      apply sum_congr rfl
      intro T member
      have rank : T.card ∈ range (P.card+1) :=
        mem_range.mpr (Nat.lt_succ_of_le (card_le_card (subsets T member)))
      simp [rank]
    _ = ∑ k ∈ range (P.card+1), ∑ T ∈ A.filter (fun T => T.card=k),
          (∏ i ∈ T, v i)*g k := by
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ _ := by
      apply sum_le_sum
      intro k _
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (gpos k)
      apply distinct_rank_bound P _ v k nonneg _ mass
      intro T member
      obtain ⟨inA, rank⟩ := mem_filter.mp member
      exact mem_powersetCard.mpr ⟨subsets T inA, rank⟩

end Fleet687.Rosser

#print axioms Fleet687.Rosser.distinct_rank_bound
#print axioms Fleet687.Rosser.ranked_family_bound
