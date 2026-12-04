import C4CrossPairBudget

/-! Literal signatures and named axiom reports for actual cross-pair packing. -/

open SimpleGraph Erdos159Research
open scoped BigOperators

example {V : Type} (G : SimpleGraph V) {J Z : Finset V} {q : V} {ab : V × V} :
    ab ∈ crossNeighborPairs G J Z q ↔
      (ab.1 ∈ J ∧ G.Adj q ab.1) ∧ (ab.2 ∈ Z ∧ G.Adj q ab.2) :=
  mem_crossNeighborPairs G

example {V : Type} (G : SimpleGraph V) (J Z : Finset V) (q : V) :
    (crossNeighborPairs G J Z q).card =
      (neighborsInFinset G J q).card * (neighborsInFinset G Z q).card :=
  crossNeighborPairs_card G J Z q

example {V : Type} (G : SimpleGraph V) (hc4 : CommonNeighborUnique G)
    (J Z Q : Finset V) (hJZ : Disjoint J Z) :
    (Q : Set V).PairwiseDisjoint (crossNeighborPairs G J Z) :=
  crossNeighborPairs_pairwiseDisjoint G hc4 J Z Q hJZ

example {V : Type} (G : SimpleGraph V) (hc4 : CommonNeighborUnique G)
    (J Z Q : Finset V) (hJZ : Disjoint J Z) :
    (∑ q ∈ Q, (neighborsInFinset G J q).card * (neighborsInFinset G Z q).card) ≤
      J.card * Z.card :=
  cross_neighbor_product_sum_le G hc4 J Z Q hJZ

example {V : Type} (G : SimpleGraph V) (hc4 : CommonNeighborUnique G)
    (J Z Q : Finset V) (hJZ : Disjoint J Z)
    (r : ℕ) (hproduct : ∀ q ∈ Q,
      r ≤ (neighborsInFinset G J q).card * (neighborsInFinset G Z q).card) :
    r * Q.card ≤ J.card * Z.card :=
  cross_neighbor_product_lower_mul_card_le G hc4 J Z Q hJZ r hproduct

example {V : Type} (G : SimpleGraph V) (hc4 : CommonNeighborUnique G)
    (J Z A B : Finset V) (hJZ : Disjoint J Z) (hAB : Disjoint A B) (r s : ℕ)
    (hA : ∀ q ∈ A,
      r ≤ (neighborsInFinset G J q).card * (neighborsInFinset G Z q).card)
    (hB : ∀ q ∈ B,
      s ≤ (neighborsInFinset G J q).card * (neighborsInFinset G Z q).card) :
    r * A.card + s * B.card ≤ J.card * Z.card :=
  cross_neighbor_two_thresholds G hc4 J Z A B hJZ hAB r s hA hB

example {V : Type} (G : SimpleGraph V) (hc4 : CommonNeighborUnique G)
    (J Z Q : Finset V) (hJZ : Disjoint J Z)
    (hJ : ∀ q ∈ Q, (neighborsInFinset G J q).Nonempty)
    (hZ : ∀ q ∈ Q, (neighborsInFinset G Z q).Nonempty)
    (htotal : ∀ q ∈ Q,
      3 ≤ (neighborsInFinset G J q).card + (neighborsInFinset G Z q).card) :
    2 * Q.card ≤ J.card * Z.card :=
  cross_neighbor_high_trace_twice_card_le G hc4 J Z Q hJZ hJ hZ htotal

example {V : Type} (G : SimpleGraph V) (hc4 : CommonNeighborUnique G)
    (J Z A B : Finset V) (hJZ : Disjoint J Z) (hAB : Disjoint A B)
    (hAJ : ∀ q ∈ A, (neighborsInFinset G J q).Nonempty)
    (hAZ : ∀ q ∈ A, (neighborsInFinset G Z q).Nonempty)
    (hBJ : ∀ q ∈ B, (neighborsInFinset G J q).Nonempty)
    (hBZ : ∀ q ∈ B, (neighborsInFinset G Z q).Nonempty)
    (hBtotal : ∀ q ∈ B,
      3 ≤ (neighborsInFinset G J q).card + (neighborsInFinset G Z q).card) :
    A.card + 2 * B.card ≤ J.card * Z.card :=
  cross_neighbor_mixed_weighted_card_le G hc4 J Z A B hJZ hAB hAJ hAZ hBJ hBZ hBtotal

#print axioms Erdos159Research.mem_crossNeighborPairs
#print axioms Erdos159Research.crossNeighborPairs_card
#print axioms Erdos159Research.crossNeighborPairs_pairwiseDisjoint
#print axioms Erdos159Research.cross_neighbor_product_sum_le
#print axioms Erdos159Research.cross_neighbor_product_lower_mul_card_le
#print axioms Erdos159Research.cross_neighbor_two_thresholds
#print axioms Erdos159Research.cross_neighbor_high_trace_twice_card_le
#print axioms Erdos159Research.cross_neighbor_mixed_weighted_card_le
