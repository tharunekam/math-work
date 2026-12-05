module
public import ThreeHalvesTail
public import StructuralUpstream

@[expose] public section
namespace Erdos41.ThreeHalvesTail

/-- The original multiset predicate has exactly the same sharp starting
exponent for the integer parts of powers of 3/2. -/
theorem condition_iff (m : ℕ) :
    Iff (NtupleCondition {n : ℕ | tail m n} 3) (Nat.le 11 m) :=
  (Erdos41.list_B3_iff_upstream (tail m)).symm.trans (b3_iff m)

theorem infinite (m : ℕ) : Set.Infinite {n : ℕ | tail m n} := by
  intro finite
  obtain ⟨M,bound⟩ := finite.bddAbove
  obtain ⟨n,hn,large⟩ := unbounded m (M+1)
  have up : n≤M := bound hn
  omega

end Erdos41.ThreeHalvesTail
#print axioms Erdos41.ThreeHalvesTail.condition_iff
#print axioms Erdos41.ThreeHalvesTail.infinite
