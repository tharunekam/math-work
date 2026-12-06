import Mathlib

namespace Erdos165.QuotientCompression

open scoped BigOperators

def Independent {V : Type*} (E : V → V → Prop) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ E u v

/-- Independent quotient fibers lift to an independent set of the original
graph, with additive cardinality. Each fiber contains a chosen independent
set, and every cross-edge projects to a quotient edge. -/
theorem lift_weighted_rank {V Q : Type*} [DecidableEq V] [DecidableEq Q]
    (E : V → V → Prop) (F : Q → Q → Prop) (W : Finset V)
    (J : Finset Q) (L : Q → Finset V) (a : ℕ)
    (hJ : Independent F J)
    (hsub : ∀ i ∈ J, L i ⊆ W)
    (hwithin : ∀ i ∈ J, Independent E (L i))
    (hsep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (L i) (L j))
    (hcross : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      ∀ u ∈ L i, ∀ v ∈ L j, E u v → F i j)
    (hcap : ∀ S ⊆ W, Independent E S → S.card ≤ a) :
    (∑ i ∈ J, (L i).card) ≤ a := by
  classical
  have hs : J.biUnion L ⊆ W := by
    intro u hu
    obtain ⟨i,hi,hu'⟩ := Finset.mem_biUnion.mp hu
    exact hsub i hi hu'
  have hind : Independent E (J.biUnion L) := by
    intro u hu v hv he
    obtain ⟨i,hi,hu'⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨j,hj,hv'⟩ := Finset.mem_biUnion.mp hv
    by_cases hij : i = j
    · subst j
      exact hwithin i hi u hu' v hv' he
    · exact hJ i hi j hj (hcross i hi j hj hij u hu' v hv' he)
  have hd : (↑J : Set Q).PairwiseDisjoint L := by
    intro i hi j hj hne
    exact hsep i hi j hj hne
  have hc : (J.biUnion L).card = ∑ i ∈ J, (L i).card :=
    Finset.card_biUnion hd
  rw [← hc]
  exact hcap _ hs hind

/-- A nonempty selected retained block yields a rank gain of at least t
over the compressed weight. With no retained block, the exterior cap
already gives the desired lower-rank bound. -/
theorem compression_rank {Q : Type*} [DecidableEq Q]
    (J B : Finset Q) (w c : Q → ℕ) (a t : ℕ)
    (hweight : ∀ i ∈ J, c i ≤ w i)
    (hgain : ∀ i ∈ J, i ∈ B → t ≤ w i - c i)
    (hlift : (∑ i ∈ J, w i) ≤ a)
    (hout : (∀ i ∈ J, i ∉ B) → (∑ i ∈ J, c i) ≤ a-t) :
    (∑ i ∈ J, c i) ≤ a-t := by
  classical
  by_cases hb : ∃ i ∈ J, i ∈ B
  · obtain ⟨q,hq,hqB⟩ := hb
    have hg : c q + t ≤ w q := by
      have := hgain q hq hqB
      have := hweight q hq
      omega
    have hc : (∑ i ∈ J, (c i + if i = q then t else 0)) ≤
        ∑ i ∈ J, w i := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases he : i = q
      · subst i
        simpa using hg
      · simpa [he] using hweight i hi
    rw [Finset.sum_add_distrib] at hc
    have ht : (∑ i ∈ J, if i = q then t else 0) = t := by
      simp [hq]
    rw [ht] at hc
    omega
  · apply hout
    intro i hi hiB
    exact hb ⟨i,hi,hiB⟩

/-- The lower-rank order envelope charges each recovered vertex against the
available puncture budget. -/
theorem recovered_budget (n z recovered m : ℕ)
    (hz : z ≤ n) (horder : n-z+recovered ≤ m) :
    n+recovered ≤ m+z := by omega

end Erdos165.QuotientCompression

#print axioms Erdos165.QuotientCompression.lift_weighted_rank
#print axioms Erdos165.QuotientCompression.compression_rank
#print axioms Erdos165.QuotientCompression.recovered_budget
