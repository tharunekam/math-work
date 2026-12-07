import ConcreteSidonBlocks
import RankDensityTransfer
import RankPrefixStabilization

namespace CappedSidonDifferences

open ConcreteSidonBlocks RankDensityTransfer RankPrefixStabilization

private theorem range_sidon {D : ℕ} {a : ℕ → ℕ} (h : InfiniteRuler D a) :
    IsSidon (Set.range a) := by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ he
  rcases h.uniqueSums i u j v he with q | q
  · exact Or.inl ⟨congrArg a q.1,congrArg a q.2⟩
  · exact Or.inr ⟨congrArg a q.1,congrArg a q.2⟩

private theorem count_of_index {a : ℕ → ℕ} (hm : StrictMono a) {n T : ℕ}
    (hn : a n < T) : n ≤ prefixCard (Set.range a) T := by
  classical
  have hmap : ∀ i ∈ Finset.range n, a i ∈ initialMarks (Set.range a) T := by
    intro i hi
    exact mem_prefix.mpr ⟨(hm (Finset.mem_range.mp hi)).trans hn,⟨i,rfl⟩⟩
  have h := Finset.card_le_card_of_injOn a hmap hm.injective.injOn
  simpa [prefixCard] using h

/-- Every infinite Sidon ruler with the dyadic rank caps of Erdős 1191(i)
represents a fixed positive proportion of the positive differences below every sufficiently large
testing width. -/
theorem represented_at_all_large_widths {D : ℕ} {a : ℕ → ℕ} (h : InfiniteRuler D a) :
    ∃ N, ∀ W ≥ N, W ≤ 1536*(D+1)*diffCard (Set.range a) W := by
  let S := Set.range a
  have hs : IsSidon S := range_sidon h
  apply all_widths D (prefixCard S) (diffCard S) (diffCard_mono S) (prefix_card_sub_one S hs)
  intro k
  have hm (r : ℕ) (hr : r ≤ k) :
      (2:ℝ)^(2*k)*(2:ℝ)^r ≤ (prefixCard S (width D k*4^r):ℝ) := by
    have hn : a (2^(2*k+r)) < width D k*4^r :=
      (h.bounded (2*k+r)).trans_lt (width_rank hr)
    rw [← pow_add]
    exact_mod_cast count_of_index h.increasing hn
  have budget := concrete_budget S hs (width D k) k (width_pos D k)
    ((2:ℝ)^(2*k)) (by positivity) hm
  have hpow : ((2:ℝ)^(2*k))^2 = (4:ℝ)^(2*k) := by
    rw [← pow_mul, Nat.mul_comm (2*k) 2, pow_mul]; norm_num
  rw [hpow] at budget
  exact_mod_cast budget

/-- A sequence whose represented positive differences are arbitrarily sparse
at arbitrarily large widths cannot satisfy a fixed cap. -/
theorem sparse_differences_exclude_cap (D : ℕ) (a : ℕ → ℕ)
    (sparse : ∀ N, ∃ W ≥ N, 1536*(D+1)*diffCard (Set.range a) W < W) :
    ¬ InfiniteRuler D a := by
  intro h
  obtain ⟨N,hN⟩ := represented_at_all_large_widths h
  obtain ⟨W,hW,hs⟩ := sparse N
  exact (not_lt_of_ge (hN W hW)) hs

end CappedSidonDifferences
