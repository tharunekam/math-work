import CofinalCounts
import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Order.Interval.Finset.Nat

namespace DenseSidon.Blocks

def endpointSet : Set ℕ := {x | cofinalSet x}

theorem endpointSet_sidon : IsSidon endpointSet := by
  intro a ha b hb c hc d hd eq
  exact cofinalSet_sidon a c b d ha hc hb hd eq

theorem endpointSet_count (N : ℕ) :
    (Set.Icc 1 N ∩ endpointSet).ncard=(cofinalMembers N).length := by
  classical
  have same : Set.Icc 1 N ∩ endpointSet = ((cofinalMembers N).toFinset : Set ℕ) := by
    ext x
    simp only [Finset.mem_coe,List.mem_toFinset,cofinalMembers_iff,Set.mem_inter_iff,Set.mem_Icc]
    constructor
    · rintro ⟨⟨pos,le⟩,inside⟩; exact ⟨le,pos,inside⟩
    · rintro ⟨le,pos,inside⟩; exact ⟨⟨pos,le⟩,inside⟩
  rw [same,Set.ncard_coe_finset,List.toFinset_card_of_nodup (cofinalMembers_nodup N)]

theorem endpointSet_infinite : endpointSet.Infinite := by
  intro finite
  obtain ⟨p,big,many⟩ := cofinal_square_root_count endpointSet.ncard
  rw [←endpointSet_count] at many
  exact (Nat.not_le_of_gt big) (many.trans (Set.ncard_le_ncard Set.inter_subset_right finite))

/-- A single infinite Sidon set reaches the square-root bound with constant
one half on cofinal endpoints. The finite family of exponents holds at the
same endpoints, for arbitrary upper parameter K. -/
theorem erdos39_cofinal_endpoint_bounds :
    ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧ ∀ B K : ℕ, ∃ N : ℕ, B<N ∧
      N≤4*(Set.Icc 1 N ∩ A).ncard^2 ∧
      ∀ k : ℕ, 2<k → k≤K → N^(k-2)≤(Set.Icc 1 N ∩ A).ncard^(2*k) := by
  refine ⟨endpointSet,endpointSet_infinite,endpointSet_sidon,?_⟩
  intro B K
  obtain ⟨N,large,root,all⟩ := simultaneous_cofinal_bounds B K
  exact ⟨N,large,by simpa only [endpointSet_count] using root,
    fun k hk hK => by simpa only [endpointSet_count] using all k hk hK⟩

end DenseSidon.Blocks
#print axioms DenseSidon.Blocks.endpointSet_count
#print axioms DenseSidon.Blocks.endpointSet_infinite
#print axioms DenseSidon.Blocks.erdos39_cofinal_endpoint_bounds
