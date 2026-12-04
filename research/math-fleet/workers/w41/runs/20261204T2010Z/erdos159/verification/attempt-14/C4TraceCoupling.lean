import C4AnchorGraph

/-!
# Disjoint traces inside the neighborhood of an outside vertex

If `v` is outside a finite anchor set `I`, distinct neighbors of `v` cannot
share a neighbor in `I`: that would give two common neighbors of the distinct
vertices `v` and the shared anchor. Neither independence nor maximality is
assumed, and only the two displayed sets need to be finite.
-/

namespace Erdos159Research

open SimpleGraph Finset
open scoped BigOperators

universe u
variable {V : Type u} (G : SimpleGraph V)

/-- Traces into `I` of distinct neighbors of an outside vertex are disjoint. -/
theorem neighbor_traces_pairwiseDisjoint
    (hc4 : CommonNeighborUnique G) (I B : Finset V) {v : V}
    (hv : v ∉ I) (hB : ∀ w ∈ B, G.Adj v w) :
    (B : Set V).PairwiseDisjoint (neighborsInFinset G I) := by
  intro w hw z hz hwz
  apply Finset.disjoint_left.mpr
  intro a haw haz
  have haw' := (mem_neighborsInFinset G).mp haw
  have haz' := (mem_neighborsInFinset G).mp haz
  have hva : v ≠ a := by
    intro heq
    apply hv
    rw [heq]
    exact haw'.1
  exact hwz (hc4 hva (hB w hw) haw'.2.symm (hB z hz) haz'.2.symm)

/-- The total trace size in the neighborhood of an outside vertex costs at most `|I|`. -/
theorem neighbor_trace_card_sum_le
    (hc4 : CommonNeighborUnique G) (I B : Finset V) {v : V}
    (hv : v ∉ I) (hB : ∀ w ∈ B, G.Adj v w) :
    (∑ w ∈ B, (neighborsInFinset G I w).card) ≤ I.card := by
  classical
  have hsub : B.biUnion (neighborsInFinset G I) ⊆ I := by
    intro a ha
    obtain ⟨w, _, haw⟩ := Finset.mem_biUnion.mp ha
    exact neighborsInFinset_subset G I w haw
  rw [← Finset.card_biUnion (neighbor_traces_pairwiseDisjoint G hc4 I B hv hB)]
  exact Finset.card_le_card hsub

/-- A uniform trace lower bound limits the number of neighbors of an outside vertex. -/
theorem neighbor_trace_lower_mul_card_le
    (hc4 : CommonNeighborUnique G) (I B : Finset V) {v : V}
    (hv : v ∉ I) (hB : ∀ w ∈ B, G.Adj v w) (r : ℕ)
    (htrace : ∀ w ∈ B, r ≤ (neighborsInFinset G I w).card) :
    r * B.card ≤ I.card := by
  calc
    r * B.card = ∑ _w ∈ B, r := by simp [Nat.mul_comm]
    _ ≤ ∑ w ∈ B, (neighborsInFinset G I w).card := Finset.sum_le_sum htrace
    _ ≤ I.card := neighbor_trace_card_sum_le G hc4 I B hv hB

/-- The same coupling bound stated with the actual non-induced C4 exclusion. -/
theorem c4free_neighbor_trace_lower_mul_card_le
    (hC4 : ¬ (cycleGraph 4).IsContained G) (I B : Finset V) {v : V}
    (hv : v ∉ I) (hB : ∀ w ∈ B, G.Adj v w) (r : ℕ)
    (htrace : ∀ w ∈ B, r ≤ (neighborsInFinset G I w).card) :
    r * B.card ≤ I.card :=
  neighbor_trace_lower_mul_card_le G ((not_cycleFour_contained_iff G).mp hC4)
    I B hv hB r htrace

end Erdos159Research
