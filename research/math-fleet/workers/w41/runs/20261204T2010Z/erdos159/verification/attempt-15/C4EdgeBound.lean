import C4IndependentCounting

/-!
# An edge budget from the absence of a four-cycle

An unordered pair of vertices belongs to the neighbor set of at most one
vertex. Counting these pairs, and then applying the degree-sum identity and
Cauchy--Schwarz, gives a coarse cubic bound on the square of the edge count.
This is an auxiliary estimate; it does not prove the Ramsey statement.
-/

namespace Erdos159Research

open SimpleGraph Finset

universe u

variable {V : Type u} (G : SimpleGraph V)

/-- Neighbor-pair families of distinct vertices are disjoint. -/
theorem neighbor_pair_families_disjoint [Fintype V] [DecidableRel G.Adj]
    (hc4 : CommonNeighborUnique G) :
    ((univ : Finset V) : Set V).PairwiseDisjoint
      (fun v => (G.neighborFinset v).powersetCard 2) := by
  classical
  intro v _ w _ hvw
  apply Finset.disjoint_left.mpr
  intro A hAv hAw
  obtain ⟨hAv, hAcard⟩ := Finset.mem_powersetCard.mp hAv
  obtain ⟨hAw, _⟩ := Finset.mem_powersetCard.mp hAw
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hAcard
  have hva : G.Adj v a := (G.mem_neighborFinset v a).mp (hAv (by simp))
  have hvb : G.Adj v b := (G.mem_neighborFinset v b).mp (hAv (by simp))
  have hwa : G.Adj w a := (G.mem_neighborFinset w a).mp (hAw (by simp))
  have hwb : G.Adj w b := (G.mem_neighborFinset w b).mp (hAw (by simp))
  exact hvw (hc4 hab hva.symm hvb.symm hwa.symm hwb.symm)

/-- The unordered neighbor-pair budget of a four-cycle-free finite graph. -/
theorem neighbor_pair_budget [Fintype V] [DecidableRel G.Adj]
    (hc4 : CommonNeighborUnique G) :
    (∑ v, (G.degree v).choose 2) ≤ (Fintype.card V).choose 2 := by
  classical
  have hsub :
      (univ.biUnion fun v => (G.neighborFinset v).powersetCard 2) ⊆
        (univ : Finset V).powersetCard 2 := by
    intro A hA
    obtain ⟨v, _, hAv⟩ := Finset.mem_biUnion.mp hA
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ A, (Finset.mem_powersetCard.mp hAv).2⟩
  calc
    (∑ v, (G.degree v).choose 2) =
        (univ.biUnion fun v => (G.neighborFinset v).powersetCard 2).card := by
      rw [Finset.card_biUnion (neighbor_pair_families_disjoint G hc4)]
      simp only [Finset.card_powersetCard, SimpleGraph.card_neighborFinset_eq_degree]
    _ ≤ ((univ : Finset V).powersetCard 2).card := Finset.card_le_card hsub
    _ = (Fintype.card V).choose 2 := by
      simp only [Finset.card_powersetCard, Finset.card_univ]

/-- A division-free identity for unordered pairs of a natural-number-sized set. -/
theorem nat_sq_eq_two_mul_choose_two_add (d : ℕ) :
    d ^ 2 = 2 * d.choose 2 + d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
      rw [Nat.choose_succ_succ d 1, Nat.choose_one_right]
      simp only [Nat.succ_eq_add_one]
      nlinarith [ih]

/-- A coarse second-moment bound for the actual vertex degrees. -/
theorem degree_square_sum_le_twice_card_sq [Fintype V] [DecidableRel G.Adj]
    (hc4 : CommonNeighborUnique G) :
    (∑ v, (G.degree v) ^ 2) ≤ 2 * (Fintype.card V) ^ 2 := by
  classical
  have hdegree : (∑ v, G.degree v) ≤ (Fintype.card V) ^ 2 := by
    calc
      (∑ v, G.degree v) ≤ ∑ _v : V, Fintype.card V :=
        Finset.sum_le_sum fun v _ => (G.degree_lt_card_verts v).le
      _ = (Fintype.card V) ^ 2 := by simp [pow_two]
  have hidentity :
      (∑ v, (G.degree v) ^ 2) =
        2 * (∑ v, (G.degree v).choose 2) + ∑ v, G.degree v := by
    simp_rw [nat_sq_eq_two_mul_choose_two_add]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hpairs := neighbor_pair_budget G hc4
  have hcard := nat_sq_eq_two_mul_choose_two_add (Fintype.card V)
  nlinarith

/-- The square of the actual edge count is at most the cube of the vertex count. -/
theorem edge_card_sq_le_card_cube [Fintype V] [DecidableRel G.Adj]
    (hC4 : ¬ (cycleGraph 4).IsContained G) :
    G.edgeFinset.card ^ 2 ≤ (Fintype.card V) ^ 3 := by
  classical
  have hc4 : CommonNeighborUnique G :=
    (not_cycleFour_contained_iff G).mp hC4
  have hcauchy :
      (∑ v, G.degree v) ^ 2 ≤
        (∑ v, (G.degree v) ^ 2) * Fintype.card V := by
    simpa using
      (Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset V)
        (fun v => G.degree v) (fun _ => (1 : ℕ)))
  have hmain :
      (2 * G.edgeFinset.card) ^ 2 ≤ 2 * (Fintype.card V) ^ 3 := by
    calc
      (2 * G.edgeFinset.card) ^ 2 = (∑ v, G.degree v) ^ 2 := by
        rw [G.sum_degrees_eq_twice_card_edges]
      _ ≤ (∑ v, (G.degree v) ^ 2) * Fintype.card V := hcauchy
      _ ≤ (2 * (Fintype.card V) ^ 2) * Fintype.card V :=
        Nat.mul_le_mul_right _ (degree_square_sum_le_twice_card_sq G hc4)
      _ = 2 * (Fintype.card V) ^ 3 := by ring
  nlinarith

end Erdos159Research
