import C4ExactSphereMatching

/-! Lower bounds for the exact restricted second sphere in a four-cycle-free graph. -/

namespace Erdos159Research

open Finset SimpleGraph

universe u
variable {V : Type u} (G : SimpleGraph V)

/-- Removing the first neighbors from the two-step sphere costs at most their number. -/
theorem secondNeighborSphere_card_le_exact_add_neighbors (S : Finset V) (v : V) :
    (secondNeighborSphere G S v).card ≤
      (exactSecondNeighborSphere G S v).card + (neighborsInFinset G S v).card := by
  classical
  have hsub : secondNeighborSphere G S v ⊆
      exactSecondNeighborSphere G S v ∪ neighborsInFinset G S v := by
    intro x hx
    by_cases hvx : G.Adj v x
    · obtain ⟨u, _, hxu⟩ := (mem_secondNeighborSphere G).mp hx
      have hxS := neighborsInFinset_subset G S u ((mem_secondNeighborBranch G).mp hxu).2
      exact Finset.mem_union.mpr (Or.inr ((mem_neighborsInFinset G).mpr ⟨hxS, hvx⟩))
    · exact Finset.mem_union.mpr (Or.inl ((mem_exactSecondNeighborSphere G).mpr ⟨hx, hvx⟩))
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- A lower degree bound just at the first neighbors suffices for the product bound. -/
theorem neighbor_card_mul_sub_two_le_exactSecondNeighborSphere_card
    (S : Finset V) (d : ℕ) (v : V) (hv : v ∈ S) (h4 : ¬ (cycleGraph 4).IsContained G)
    (hdeg : ∀ u ∈ neighborsInFinset G S v, d ≤ (neighborsInFinset G S u).card) :
    (neighborsInFinset G S v).card * (d - 2) ≤ (exactSecondNeighborSphere G S v).card := by
  classical
  have hbranch (u : V) (hu : u ∈ neighborsInFinset G S v) :
      d - 1 ≤ (secondNeighborBranch G S v u).card := by
    have hvu : v ∈ neighborsInFinset G S u :=
      (mem_neighborsInFinset G).mpr ⟨hv, ((mem_neighborsInFinset G).mp hu).2.symm⟩
    have hdu := hdeg u hu
    have herase := Finset.card_erase_add_one hvu
    change d - 1 ≤ ((neighborsInFinset G S u).erase v).card
    omega
  have hfull : (neighborsInFinset G S v).card * (d - 1) ≤
      (secondNeighborSphere G S v).card := by
    calc
      _ = ∑ _u ∈ neighborsInFinset G S v, (d - 1) := by simp
      _ ≤ ∑ u ∈ neighborsInFinset G S v, (secondNeighborBranch G S v u).card :=
        Finset.sum_le_sum hbranch
      _ = (secondNeighborSphere G S v).card := by
        change _ = ((neighborsInFinset G S v).biUnion (secondNeighborBranch G S v)).card
        exact (Finset.card_biUnion (secondNeighborBranches_pairwiseDisjoint G S v h4)).symm
  by_cases hd : 2 ≤ d
  · have hp : d - 1 = (d - 2) + 1 := by omega
    rw [hp, Nat.mul_add, Nat.mul_one] at hfull
    have hadd := hfull.trans (secondNeighborSphere_card_le_exact_add_neighbors G S v)
    omega
  · have hz : d - 2 = 0 := by omega
    simp [hz]

/-- A four-cycle-free graph of restricted minimum degree d has at least d(d−2)
vertices in the exact second sphere about every member of the restriction. -/
theorem minimum_degree_mul_sub_two_le_exactSecondNeighborSphere_card
    (S : Finset V) (d : ℕ) (v : V) (hv : v ∈ S) (h4 : ¬ (cycleGraph 4).IsContained G)
    (hdeg : ∀ u ∈ S, d ≤ (neighborsInFinset G S u).card) :
    d * (d - 2) ≤ (exactSecondNeighborSphere G S v).card := by
  exact (Nat.mul_le_mul_right _ (hdeg v hv)).trans
    (neighbor_card_mul_sub_two_le_exactSecondNeighborSphere_card G S d v hv h4
      (fun u hu => hdeg u (neighborsInFinset_subset G S v hu)))

end Erdos159Research
