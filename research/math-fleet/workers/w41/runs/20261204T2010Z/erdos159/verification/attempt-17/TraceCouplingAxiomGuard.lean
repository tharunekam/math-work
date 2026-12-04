import C4TraceCoupling

/-! Full signatures for the general neighborhood/trace coupling. -/

open SimpleGraph Finset Erdos159Research
open scoped BigOperators

example {V : Type} (G : SimpleGraph V) (hc4 : CommonNeighborUnique G)
    (I B : Finset V) {v : V} (hv : v ∉ I)
    (hB : ∀ w ∈ B, G.Adj v w) :
    (B : Set V).PairwiseDisjoint (neighborsInFinset G I) :=
  neighbor_traces_pairwiseDisjoint G hc4 I B hv hB

example {V : Type} (G : SimpleGraph V) (hc4 : CommonNeighborUnique G)
    (I B : Finset V) {v : V} (hv : v ∉ I)
    (hB : ∀ w ∈ B, G.Adj v w) :
    (∑ w ∈ B, (neighborsInFinset G I w).card) ≤ I.card :=
  neighbor_trace_card_sum_le G hc4 I B hv hB

example {V : Type} (G : SimpleGraph V) (hc4 : CommonNeighborUnique G)
    (I B : Finset V) {v : V} (hv : v ∉ I)
    (hB : ∀ w ∈ B, G.Adj v w) (r : ℕ)
    (htrace : ∀ w ∈ B, r ≤ (neighborsInFinset G I w).card) :
    r * B.card ≤ I.card :=
  neighbor_trace_lower_mul_card_le G hc4 I B hv hB r htrace

example {V : Type} (G : SimpleGraph V)
    (hC4 : ¬ (cycleGraph 4).IsContained G) (I B : Finset V) {v : V}
    (hv : v ∉ I) (hB : ∀ w ∈ B, G.Adj v w) (r : ℕ)
    (htrace : ∀ w ∈ B, r ≤ (neighborsInFinset G I w).card) :
    r * B.card ≤ I.card :=
  c4free_neighbor_trace_lower_mul_card_le G hC4 I B hv hB r htrace

#print axioms Erdos159Research.neighbor_traces_pairwiseDisjoint
#print axioms Erdos159Research.neighbor_trace_card_sum_le
#print axioms Erdos159Research.neighbor_trace_lower_mul_card_le
#print axioms Erdos159Research.c4free_neighbor_trace_lower_mul_card_le
