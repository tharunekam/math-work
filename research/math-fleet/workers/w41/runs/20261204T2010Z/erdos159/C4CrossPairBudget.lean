import C4AnchorGraph

/-!
# Cross-pair packing between two disjoint finite anchor sets

Every vertex with neighbors in both `J` and `Z` uses one ordered cross pair
for each choice of a neighbor in each set. Distinct vertices cannot use the
same pair in a C4-free graph. The disjointness of `J` and `Z` is essential:
it makes the two shared anchors distinct.

The ambient vertex type, anchor sets, and counted vertex sets need no
maximum-independent-set or private-neighbor structure. Only the displayed
sets are finite. These estimates do not by themselves prove the Ramsey root.
-/

namespace Erdos159Research

open SimpleGraph Finset
open scoped BigOperators

universe u
variable {V : Type u} (G : SimpleGraph V)

/-- Ordered pairs consisting of one `J`-neighbor and one `Z`-neighbor of `q`. -/
noncomputable def crossNeighborPairs (J Z : Finset V) (q : V) : Finset (V × V) := by
  classical
  exact (neighborsInFinset G J q) ×ˢ (neighborsInFinset G Z q)

@[simp] theorem mem_crossNeighborPairs {J Z : Finset V} {q : V} {ab : V × V} :
    ab ∈ crossNeighborPairs G J Z q ↔
      (ab.1 ∈ J ∧ G.Adj q ab.1) ∧ (ab.2 ∈ Z ∧ G.Adj q ab.2) := by
  classical
  simp only [crossNeighborPairs, Finset.mem_product, mem_neighborsInFinset]

theorem crossNeighborPairs_card (J Z : Finset V) (q : V) :
    (crossNeighborPairs G J Z q).card =
      (neighborsInFinset G J q).card * (neighborsInFinset G Z q).card := by
  classical
  simp only [crossNeighborPairs, Finset.card_product]

/-- A cross pair cannot be used by two distinct vertices in a C4-free graph. -/
theorem crossNeighborPairs_pairwiseDisjoint
    (hc4 : CommonNeighborUnique G) (J Z Q : Finset V) (hJZ : Disjoint J Z) :
    (Q : Set V).PairwiseDisjoint (crossNeighborPairs G J Z) := by
  intro q _ r _ hqr
  apply Finset.disjoint_left.mpr
  intro ab habq habr
  have hq := (mem_crossNeighborPairs G).mp habq
  have hr := (mem_crossNeighborPairs G).mp habr
  have hab : ab.1 = ab.2 := hc4 hqr hq.1.2 hr.1.2 hq.2.2 hr.2.2
  exact Finset.disjoint_left.mp hJZ hq.1.1 (hab.symm ▸ hq.2.1)

/-- Exact cross-pair packing, with no ambient finiteness or independence assumptions. -/
theorem cross_neighbor_product_sum_le
    (hc4 : CommonNeighborUnique G) (J Z Q : Finset V) (hJZ : Disjoint J Z) :
    (∑ q ∈ Q, (neighborsInFinset G J q).card * (neighborsInFinset G Z q).card) ≤
      J.card * Z.card := by
  classical
  have hsub : Q.biUnion (crossNeighborPairs G J Z) ⊆ J ×ˢ Z := by
    intro ab hab
    obtain ⟨q, _, hpair⟩ := Finset.mem_biUnion.mp hab
    have hdata := (mem_crossNeighborPairs G).mp hpair
    exact Finset.mem_product.mpr ⟨hdata.1.1, hdata.2.1⟩
  calc
    (∑ q ∈ Q, (neighborsInFinset G J q).card * (neighborsInFinset G Z q).card) =
        ∑ q ∈ Q, (crossNeighborPairs G J Z q).card := by
      apply Finset.sum_congr rfl
      intro q _
      exact (crossNeighborPairs_card G J Z q).symm
    _ = (Q.biUnion (crossNeighborPairs G J Z)).card :=
      (Finset.card_biUnion (crossNeighborPairs_pairwiseDisjoint G hc4 J Z Q hJZ)).symm
    _ ≤ (J ×ˢ Z).card := Finset.card_le_card hsub
    _ = J.card * Z.card := Finset.card_product J Z

/-- A pointwise lower bound on cross-pair usage bounds the whole vertex family. -/
theorem cross_neighbor_product_lower_mul_card_le
    (hc4 : CommonNeighborUnique G) (J Z Q : Finset V) (hJZ : Disjoint J Z)
    (r : ℕ) (hproduct : ∀ q ∈ Q,
      r ≤ (neighborsInFinset G J q).card * (neighborsInFinset G Z q).card) :
    r * Q.card ≤ J.card * Z.card := by
  calc
    r * Q.card = ∑ _q ∈ Q, r := by simp [Nat.mul_comm]
    _ ≤ ∑ q ∈ Q, (neighborsInFinset G J q).card * (neighborsInFinset G Z q).card :=
      Finset.sum_le_sum hproduct
    _ ≤ J.card * Z.card := cross_neighbor_product_sum_le G hc4 J Z Q hJZ

/-- Two disjoint vertex families can use different guaranteed cross-pair capacities. -/
theorem cross_neighbor_two_thresholds
    (hc4 : CommonNeighborUnique G) (J Z A B : Finset V)
    (hJZ : Disjoint J Z) (hAB : Disjoint A B) (r s : ℕ)
    (hA : ∀ q ∈ A,
      r ≤ (neighborsInFinset G J q).card * (neighborsInFinset G Z q).card)
    (hB : ∀ q ∈ B,
      s ≤ (neighborsInFinset G J q).card * (neighborsInFinset G Z q).card) :
    r * A.card + s * B.card ≤ J.card * Z.card := by
  classical
  calc
    r * A.card + s * B.card = (∑ _q ∈ A, r) + ∑ _q ∈ B, s := by
      simp [Nat.mul_comm]
    _ ≤ (∑ q ∈ A, (neighborsInFinset G J q).card * (neighborsInFinset G Z q).card) +
        ∑ q ∈ B, (neighborsInFinset G J q).card * (neighborsInFinset G Z q).card :=
      Nat.add_le_add (Finset.sum_le_sum hA) (Finset.sum_le_sum hB)
    _ = ∑ q ∈ A ∪ B,
        (neighborsInFinset G J q).card * (neighborsInFinset G Z q).card :=
      (Finset.sum_union hAB).symm
    _ ≤ J.card * Z.card := cross_neighbor_product_sum_le G hc4 J Z (A ∪ B) hJZ

private theorem two_le_product_of_positive_of_three_le_sum {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (htotal : 3 ≤ a + b) : 2 ≤ a * b := by
  by_cases haone : a = 1
  · rw [haone, Nat.one_mul]
    omega
  · have hatwo : 2 ≤ a := by omega
    have hbone : 1 ≤ b := by omega
    simpa only [Nat.mul_one] using Nat.mul_le_mul hatwo hbone

/-- Meeting both anchors with total trace at least three uses at least two cross pairs. -/
theorem cross_neighbor_high_trace_twice_card_le
    (hc4 : CommonNeighborUnique G) (J Z Q : Finset V) (hJZ : Disjoint J Z)
    (hJ : ∀ q ∈ Q, (neighborsInFinset G J q).Nonempty)
    (hZ : ∀ q ∈ Q, (neighborsInFinset G Z q).Nonempty)
    (htotal : ∀ q ∈ Q,
      3 ≤ (neighborsInFinset G J q).card + (neighborsInFinset G Z q).card) :
    2 * Q.card ≤ J.card * Z.card := by
  apply cross_neighbor_product_lower_mul_card_le G hc4 J Z Q hJZ 2
  intro q hq
  exact two_le_product_of_positive_of_three_le_sum
    (Finset.card_pos.mpr (hJ q hq)) (Finset.card_pos.mpr (hZ q hq)) (htotal q hq)

/-- A mixed family and a disjoint larger-trace family have weights one and two. -/
theorem cross_neighbor_mixed_weighted_card_le
    (hc4 : CommonNeighborUnique G) (J Z A B : Finset V)
    (hJZ : Disjoint J Z) (hAB : Disjoint A B)
    (hAJ : ∀ q ∈ A, (neighborsInFinset G J q).Nonempty)
    (hAZ : ∀ q ∈ A, (neighborsInFinset G Z q).Nonempty)
    (hBJ : ∀ q ∈ B, (neighborsInFinset G J q).Nonempty)
    (hBZ : ∀ q ∈ B, (neighborsInFinset G Z q).Nonempty)
    (hBtotal : ∀ q ∈ B,
      3 ≤ (neighborsInFinset G J q).card + (neighborsInFinset G Z q).card) :
    A.card + 2 * B.card ≤ J.card * Z.card := by
  have hlow : ∀ q ∈ A,
      1 ≤ (neighborsInFinset G J q).card * (neighborsInFinset G Z q).card := by
    intro q hq
    have hpositive := Nat.mul_pos
      (Finset.card_pos.mpr (hAJ q hq)) (Finset.card_pos.mpr (hAZ q hq))
    omega
  have hhigh : ∀ q ∈ B,
      2 ≤ (neighborsInFinset G J q).card * (neighborsInFinset G Z q).card := by
    intro q hq
    exact two_le_product_of_positive_of_three_le_sum
      (Finset.card_pos.mpr (hBJ q hq)) (Finset.card_pos.mpr (hBZ q hq)) (hBtotal q hq)
  simpa only [Nat.one_mul] using
    cross_neighbor_two_thresholds G hc4 J Z A B hJZ hAB 1 2 hlow hhigh

end Erdos159Research
