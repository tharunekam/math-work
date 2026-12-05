import CubicObstruction
import FrontierCofinal
import ListTripleBridge

namespace Erdos41.PrefixSearch

private theorem frontier_index_iff_prefix (deadline : Nat → Nat) (n : Nat) :
    FrontierIndex.ExistsRow deadline n ↔ Nonempty (Prefix (fun i => deadline (i+1)) n) := by
  constructor
  · rintro ⟨f,hf,hB⟩
    refine ⟨⟨f,?_,?_⟩⟩
    · intro i j h
      exact hf i j h
    · exact (ListTripleBridge.list_iff_multiset_quotient _).mp hB
  · rintro ⟨p⟩
    exact ⟨p.val,fun i j h => p.property.1 h,
      (ListTripleBridge.list_iff_multiset_quotient _).mpr p.property.2⟩

/-- Erdős 41 is equivalent to termination of an exact collision-bit frontier at
some finite rank for each integer cubic bound. The search begins with no
prescribed first element. -/
theorem root_iff_exact_bitset_deadline_obstruction :
    (type_of% @Erdos41.erdos_41) ↔ ∀ D : Nat, ∃ n : Nat,
      FrontierCandidates.empty (fun i => D*i^3) n 0 []=true := by
  rw [root_iff_finite_deadline_obstruction]
  simp only [FrontierIndex.empty_iff,frontier_index_iff_prefix]

/-- A certificate need only use zero as the first entry and a dyadic terminal
rank for each dyadic cubic coefficient. -/
theorem root_iff_zero_seed_dyadic_obstruction :
    (type_of% @Erdos41.erdos_41) ↔ ∀ k : Nat, ∃ j : Nat,
      FrontierCandidates.empty (fun i => 2^k*i^3) (2^j-1) 1 [0]=true :=
  root_iff_exact_bitset_deadline_obstruction.trans FrontierCofinal.zero_seed_dyadic_iff

end Erdos41.PrefixSearch
#print axioms Erdos41.PrefixSearch.root_iff_exact_bitset_deadline_obstruction
#print axioms Erdos41.PrefixSearch.root_iff_zero_seed_dyadic_obstruction
