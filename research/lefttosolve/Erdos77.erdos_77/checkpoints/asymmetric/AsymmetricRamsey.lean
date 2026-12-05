import AsymmetricAlgebra
import ConferenceBound

namespace Erdos77Asymmetric

open Erdos77Bounds Erdos77Moments Erdos77Conference
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem classical_symmetry (k l : ℕ) :
    SimpleGraph.classicalRamsey k l = SimpleGraph.classicalRamsey l k := by
  unfold SimpleGraph.classicalRamsey SimpleGraph.graphRamsey
  congr 1
  ext n
  constructor <;> intro h G
  · rcases h Gᶜ with q | q
    · exact Or.inr q
    · exact Or.inl (by simpa only [compl_compl] using q)
  · rcases h Gᶜ with q | q
    · exact Or.inr q
    · exact Or.inl (by simpa only [compl_compl] using q)

private theorem classical_positive {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    0 < SimpleGraph.classicalRamsey k l := by
  rcases classicalRamsey_attained k l (⊥ : SimpleGraph (Fin (SimpleGraph.classicalRamsey k l))) with q | q
  all_goals
    have h := Fintype.card_le_of_injective q.some.toEmbedding q.some.toEmbedding.injective
    simp only [Fintype.card_fin] at h
    omega

/-- A prescribed-color edge has at most R(k-2,l)-1 neighbors in common in that color. -/
theorem asymmetric_pair_cap (G : SimpleGraph V) [DecidableRel G.Adj] {k l : ℕ}
    (hk : 2 ≤ k) (hG : G.CliqueFree k) (hC : Gᶜ.CliqueFree l) {i j : V} (hij : G.Adj i j) :
    (commonFinset G {i, j}).card ≤ SimpleGraph.classicalRamsey (k - 2) l - 1 := by
  apply Erdos77Common.common_card_le_of_ramsey_bound (s := {i, j}) (a := 2) (b := k - 2) (k := l)
    (by simpa only [Nat.add_sub_of_le hk] using hG) hC
  · refine ⟨?_, ?_⟩
    · simpa only [Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_pair] using
        (fun _ : i ≠ j => hij)
    · simp [hij.ne]
  · intro u hu v hv
    exact (mem_commonFinset G {i, j} v).mp hv u hu
  · intro hc
    apply clique_or_compl_of_classicalRamsey_le_card G (k - 2) l (commonFinset G {i, j})
    omega

/-- The signed row totals give the exact weights of two distinct edge caps. -/
theorem graph_weighted_cap (G : SimpleGraph V) [DecidableRel G.Adj] (A B : ℤ)
    (hr : ∀ i j, G.Adj i j → ((commonFinset G {i, j}).card : ℤ) ≤ A - 1)
    (hb : ∀ i j, Gᶜ.Adj i j → ((commonFinset Gᶜ {i, j}).card : ℤ) ≤ B - 1) :
    2 * triples (triangle G) ≤ (A + B - 2) * (Fintype.card V : ℤ) * ((Fintype.card V : ℤ) - 1) +
      (A - B) * ∑ i : V, ∑ j : V, edgeSign G i j := by
  have cell (i j : V) : 2 * (∑ w : V, triangle G i j w) ≤
      (A + B - 2) * (1 - (if i = j then (1 : ℤ) else 0)) + (A - B) * edgeSign G i j := by
    have cnt : (∑ w : V, triangle G i j w) = ((completions G i j).card : ℤ) := by simp [triangle]
    rw [cnt]
    by_cases e : i = j
    · subst j
      simp [completions, edgeSign]
    · by_cases h : G.Adj i j
      · simp only [completions, edgeSign, if_pos h, if_neg e, sub_zero, mul_one]
        linarith only [hr i j h]
      · have hc : Gᶜ.Adj i j := ⟨e, h⟩
        simp only [completions, edgeSign, if_neg h, if_pos hc, if_neg e, sub_zero, mul_one]
        linarith only [hb i j hc]
  have row (i : V) : (∑ j : V, (1 - (if i = j then (1 : ℤ) else 0))) =
      (Fintype.card V : ℤ) - 1 := by simp [Finset.sum_sub_distrib]
  calc
    2 * triples (triangle G) = ∑ i : V, ∑ j : V, 2 * (∑ w : V, triangle G i j w) := by
      simp [triples, Finset.mul_sum]
    _ ≤ ∑ i : V, ∑ j : V, ((A + B - 2) * (1 - (if i = j then (1 : ℤ) else 0)) +
        (A - B) * edgeSign G i j) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => cell i j))
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, row, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      ring

/-- An off-diagonal Ramsey avoider obeys the two-cap quadratic recurrence.
The two smaller Ramsey numbers correspond to red and blue edges respectively. -/
theorem asymmetric_avoider_order (G : SimpleGraph V) [DecidableRel G.Adj] {k l : ℕ}
    (hk : 3 ≤ k) (hl : 3 ≤ l) (hN : 0 < Fintype.card V)
    (hG : G.CliqueFree k) (hC : Gᶜ.CliqueFree l) :
    let N : ℤ := Fintype.card V
    let A : ℤ := SimpleGraph.classicalRamsey (k - 2) l
    let B : ℤ := SimpleGraph.classicalRamsey k (l - 2)
    3 * (N - 1) * (N - 1 - 2 * (A + B)) ≤ (A - B) ^ 2 := by
  dsimp only
  apply asymmetric_order _ _ _ (triples (triangle G)) (fun i : V => ∑ j : V, edgeSign G i j)
    (by exact_mod_cast hN) rfl (triangle_identity G)
  apply graph_weighted_cap G
  · intro i j hij
    have hp := classical_positive (k := k - 2) (l := l) (by omega) (by omega)
    have hc := asymmetric_pair_cap G (by omega : 2 ≤ k) hG hC hij
    have hcast : ((SimpleGraph.classicalRamsey (k - 2) l - 1 : ℕ) : ℤ) =
        (SimpleGraph.classicalRamsey (k - 2) l : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ SimpleGraph.classicalRamsey (k - 2) l), Nat.cast_one]
    rw [← hcast]
    exact_mod_cast hc
  · intro i j hij
    have hp := classical_positive (k := k) (l := l - 2) (by omega) (by omega)
    have hc := asymmetric_pair_cap Gᶜ (by omega : 2 ≤ l) hC (by simpa using hG) hij
    rw [classical_symmetry (l - 2) k] at hc
    have hcast : ((SimpleGraph.classicalRamsey k (l - 2) - 1 : ℕ) : ℤ) =
        (SimpleGraph.classicalRamsey k (l - 2) : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ SimpleGraph.classicalRamsey k (l - 2)), Nat.cast_one]
    rw [← hcast]
    exact_mod_cast hc

/-- Evaluate the graph inequality at the critical order R(k,l)-1. -/
theorem exact_asymmetric_recurrence {k l : ℕ} (hk : 3 ≤ k) (hl : 3 ≤ l) :
    let N : ℤ := (SimpleGraph.classicalRamsey k l : ℤ) - 1
    let A : ℤ := SimpleGraph.classicalRamsey (k - 2) l
    let B : ℤ := SimpleGraph.classicalRamsey k (l - 2)
    3 * (N - 1) * (N - 1 - 2 * (A + B)) ≤ (A - B) ^ 2 := by
  classical
  let R := SimpleGraph.classicalRamsey k l
  have hR : 2 ≤ R := by
    rcases classicalRamsey_attained k l (⊥ : SimpleGraph (Fin R)) with q | q
    all_goals
      have h := Fintype.card_le_of_injective q.some.toEmbedding q.some.toEmbedding.injective
      simp only [Fintype.card_fin] at h
      omega
  obtain ⟨G, hG, hC⟩ := exists_ramseyFree_of_lt (n := R - 1) (k := k) (l := l)
    (show R - 1 < R by omega)
  have h := asymmetric_avoider_order G hk hl (by rw [Fintype.card_fin]; omega) hG hC
  dsimp only at h ⊢
  rw [Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ R), Nat.cast_one] at h
  exact h

end Erdos77Asymmetric

#print axioms Erdos77Asymmetric.asymmetric_pair_cap
#print axioms Erdos77Asymmetric.graph_weighted_cap
#print axioms Erdos77Asymmetric.asymmetric_avoider_order

#print axioms Erdos77Asymmetric.exact_asymmetric_recurrence
