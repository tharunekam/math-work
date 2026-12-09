import FormalConjecturesForMathlib.Combinatorics.Basic
import CubicCounting

namespace DenseSidon.Greedy

def asSet : Set ℕ := {x | union x}

theorem asSet_sidon : IsSidon asSet := by
  intro a ha b hb c hc d hd eq
  exact union_sidon a c b d ha hc hb hd eq

theorem asSet_infinite : asSet.Infinite := by
  intro fin
  obtain ⟨M,hm⟩ := fin.bddAbove
  obtain ⟨x,hx,ux⟩ := union_unbounded M
  exact (Nat.not_le_of_lt hx) (hm ux)

theorem count_eq (N : ℕ) : (Set.Icc 1 N ∩ asSet).ncard = (members N).length := by
  classical
  have same : Set.Icc 1 N ∩ asSet = ((members N).toFinset : Set ℕ) := by
    ext x
    simp only [Finset.mem_coe,List.mem_toFinset,member_iff,Set.mem_inter_iff,Set.mem_Icc]
    constructor
    · rintro ⟨⟨_,hi⟩,hx⟩
      exact ⟨hi,hx⟩
    · rintro ⟨hi,hu⟩
      obtain ⟨m,hm⟩ := hu
      exact ⟨⟨(occurs_below hm).1,hi⟩,m,hm⟩
  rw [same,Set.ncard_coe_finset,List.toFinset_card_of_nodup (members_nodup N)]

theorem erdos39_integer_bounds_through_six :
    ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧
      ∀ k : ℕ, 2 < k → k ≤ 6 → ∀ N : ℕ, 0 < N →
        N^(k-2) ≤ (Set.Icc 1 N ∩ A).ncard^(2*k) := by
  refine ⟨asSet,asSet_infinite,asSet_sidon,?_⟩
  intro k hk h6 N hn
  rw [count_eq]
  exact cubic_exponents k N hk h6 hn

end DenseSidon.Greedy

#print axioms DenseSidon.Greedy.erdos39_integer_bounds_through_six
