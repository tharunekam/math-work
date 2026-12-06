import ConferenceBound
import ConferenceEquality

namespace Erdos77Conference

open Erdos77Bounds Erdos77Moments
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The available ordered-pair budget. Diagonal pairs have no third-vertex witnesses. -/
def edgeBudget (b : ℤ) (i j : V) : ℤ := if i = j then 0 else b

def edgeDeficit (G : SimpleGraph V) [DecidableRel G.Adj] (B : ℕ) (i j : V) : ℤ :=
  edgeBudget ((B : ℤ) - 1) i j - ((completions G i j).card : ℤ)

private theorem budget_row (b : ℤ) (i : V) :
    (∑ j : V, edgeBudget b i j) = ((Fintype.card V : ℤ) - 1) * b := by
  have h (j : V) : edgeBudget b i j = b - (if i = j then b else 0) := by
    by_cases e : i = j <;> simp [edgeBudget, e]
  simp_rw [h, Finset.sum_sub_distrib]
  simp [sub_mul]

theorem edge_deficit_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] {k B : ℕ}
    (hk : 2 ≤ k) (hB : 0 < B) (hb : B = SimpleGraph.classicalRamsey (k - 2) k)
    (hG : G.CliqueFree k) (hC : Gᶜ.CliqueFree k) (i j : V) : 0 ≤ edgeDeficit G B i j := by
  by_cases e : i = j
  · subst j
    simp [edgeDeficit, edgeBudget, completions]
  · apply sub_nonneg.mpr
    have cast : (B:ℤ)-1=((B-1:ℕ):ℤ):=by omega
    rw [edgeBudget, if_neg e, cast]
    apply Int.ofNat_le.mpr
    rw [hb]
    by_cases h : G.Adj i j
    · rw [completions, if_pos h]
      exact pair_cap G hk hG hC h
    · have hc : Gᶜ.Adj i j := ⟨e, h⟩
      rw [completions, if_neg h, if_pos hc]
      exact pair_cap Gᶜ hk hC (by simpa using hG) hc

/-- Exact deficit identity for any graph and any realisable or formal cap B. -/
theorem conference_deficit_identity (G : SimpleGraph V) [DecidableRel G.Adj] (B : ℕ) :
    4 * (∑ i : V, ∑ j : V, edgeDeficit G B i j) +
      3 * (∑ i : V, (∑ j : V, edgeSign G i j) ^ 2) =
    (Fintype.card V : ℤ) * ((Fintype.card V : ℤ) - 1) *
      (4 * (B : ℤ) + 1 - (Fintype.card V : ℤ)) := by
  have cnt : (∑ i : V, ∑ j : V, ((completions G i j).card : ℤ)) = triples (triangle G) := by
    simp [triples, triangle]
  have summed : (∑ i : V, ∑ j : V, edgeDeficit G B i j) =
      (Fintype.card V : ℤ) * (((Fintype.card V : ℤ) - 1) * ((B : ℤ) - 1)) -
      triples (triangle G) := by
    simp only [edgeDeficit, Finset.sum_sub_distrib, budget_row, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, cnt]
  rw [summed]
  nlinarith only [triangle_identity G]

/-- Equality in the order bound forces every signed row sum to vanish and every
distinct pair to attain its same-color common-neighbor cap. -/
theorem saturation_at_equality (G : SimpleGraph V) [DecidableRel G.Adj] {k B : ℕ}
    (hk : 2 ≤ k) (hB : 0 < B) (hb : B = SimpleGraph.classicalRamsey (k - 2) k)
    (horder : Fintype.card V = 4 * B + 1) (hG : G.CliqueFree k) (hC : Gᶜ.CliqueFree k) :
    (∀ i : V, (∑ j : V, edgeSign G i j) = 0) ∧
      ∀ i j : V, i ≠ j → (completions G i j).card = B - 1 := by
  have hd := edge_deficit_nonneg G hk hB hb hG hC
  have hr (i : V) : 0 ≤ ∑ j : V, edgeDeficit G B i j :=
    Finset.sum_nonneg (fun j _ => hd i j)
  have ha : 0 ≤ ∑ i : V, ∑ j : V, edgeDeficit G B i j := Finset.sum_nonneg (fun i _ => hr i)
  have hs : 0 ≤ ∑ i : V, (∑ j : V, edgeSign G i j) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have he := conference_deficit_identity G B
  have hcast : (Fintype.card V : ℤ) = 4 * (B : ℤ) + 1 := by exact_mod_cast horder
  rw [hcast, sub_self, mul_zero] at he
  have hds : (∑ i : V, ∑ j : V, edgeDeficit G B i j) = 0 := by omega
  have hss : (∑ i : V, (∑ j : V, edgeSign G i j) ^ 2) = 0 := by omega
  constructor
  · intro i
    have hu := Finset.single_le_sum (f := fun z : V => (∑ j : V, edgeSign G z j) ^ 2)
      (fun z _ => sq_nonneg _) (Finset.mem_univ i)
    rw [hss] at hu
    exact sq_eq_zero_iff.mp (le_antisymm hu (sq_nonneg _))
  · intro i j hij
    have hr0 := Finset.single_le_sum (f := fun z : V => ∑ w : V, edgeDeficit G B z w)
      (fun z _ => hr z) (Finset.mem_univ i)
    have hp := Finset.single_le_sum (f := fun w : V => edgeDeficit G B i w) (fun z _ => hd i z)
      (Finset.mem_univ j)
    rw [hds] at hr0
    have hz := le_antisymm (hp.trans hr0) (hd i j)
    simp only [edgeDeficit, edgeBudget, if_neg hij, sub_eq_zero] at hz
    omega

theorem signed_degree (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    (∑ j : V, edgeSign G i j) = 2 * (G.degree i : ℤ) - ((Fintype.card V : ℤ) - 1) := by
  have term (j : V) : edgeSign G i j =
      2 * (if G.Adj i j then (1 : ℤ) else 0) - edgeBudget 1 i j := by
    by_cases e : i = j
    · subst j
      simp [edgeSign, edgeBudget]
    · by_cases h : G.Adj i j <;> simp [edgeSign, edgeBudget, e, h]
  have hf : Finset.univ.filter (G.Adj i) = G.neighborFinset i := by
    ext j
    simp
  simp_rw [term]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, hf,
    SimpleGraph.card_neighborFinset_eq_degree, budget_row, mul_one]

private theorem common_card (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    (commonFinset G {i, j}).card = Fintype.card (G.commonNeighbors i j) := by
  have hf : commonFinset G {i, j} = (G.commonNeighbors i j).toFinset := by
    ext z
    rw [Set.mem_toFinset]
    simp [SimpleGraph.commonNeighbors]
  rw [hf, Set.toFinset_card]

/-- An actual avoider attaining the triangle bound is a strongly regular
conference graph, specified using Mathlib's standard predicate. -/
theorem srg_of_extremal_avoider (G : SimpleGraph V) [DecidableRel G.Adj] {k B : ℕ}
    (hk : 2 ≤ k) (hB : 0 < B) (hb : B = SimpleGraph.classicalRamsey (k - 2) k)
    (horder : Fintype.card V = 4 * B + 1) (hG : G.CliqueFree k) (hC : Gᶜ.CliqueFree k) :
    G.IsSRGWith (4 * B + 1) (2 * B) (B - 1) B := by
  obtain ⟨hs, hc⟩ := saturation_at_equality G hk hB hb horder hG hC
  apply conference_of_saturated_edges B hB horder
  · intro i
    have hz := signed_degree G i
    rw [hs i] at hz
    omega
  · intro i j h
    have he := hc i j h.ne
    rw [completions, if_pos h, common_card] at he
    exact he
  · intro i j h
    have he := hc i j h.ne
    rw [completions, if_neg h.2, if_pos h, common_card] at he
    exact he

end Erdos77Conference

#print axioms Erdos77Conference.edge_deficit_nonneg
#print axioms Erdos77Conference.conference_deficit_identity
#print axioms Erdos77Conference.saturation_at_equality
#print axioms Erdos77Conference.signed_degree
#print axioms Erdos77Conference.srg_of_extremal_avoider
