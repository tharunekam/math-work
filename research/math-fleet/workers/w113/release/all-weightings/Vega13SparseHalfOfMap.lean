import Vega13AllWeightsOfCases
import Batteries.Tactic.OpenPrivate

namespace Vega13Weighted
open scoped Classical
open private vega13Adj vega13_match_eq_ite from OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1

/-- Original adjacency on the five core and eight exterior vertices. -/
def OriginalAdj (x y : Fin 5 ⊕ Fin 8) : Prop := vega13Adj x y

/-- For every nonempty finite graph mapping by an edge-preserving map into the
fixed Vega graph there is a sparse half in the original Erdős cardinality convention. -/
theorem sparseHalfOfMap (hAll : AllWeightings) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 0 < Fintype.card V)
    (φ : V → Fin 5 ⊕ Fin 8) (hφ : ∀ x y, G.Adj x y → OriginalAdj (φ x) (φ y)) :
    ∃ S : Set V, 2*S.ncard+1 ≥ Fintype.card V ∧
      50*(G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  have hnR : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hn
  let w : Fin 5 ⊕ Fin 8 → ℝ :=
    fun z => ((Finset.univ.filter (fun x : V => φ x = z)).card : ℝ) / (Fintype.card V : ℝ)
  have hw0 : ∀ z, 0 ≤ w z := fun z => div_nonneg (Nat.cast_nonneg _) (le_of_lt hnR)
  have hwsum : (∑ z : Fin 5 ⊕ Fin 8, w z) = 1 := by
    dsimp only [w]
    rw [← Finset.sum_div]
    have hcard : (∑ z : Fin 5 ⊕ Fin 8, (Finset.univ.filter (fun x : V => φ x = z)).card) =
        Fintype.card V := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := φ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
    have hcardR : (∑ z : Fin 5 ⊕ Fin 8,
        ((Finset.univ.filter (fun x : V => φ x = z)).card : ℝ)) = (Fintype.card V : ℝ) := by
      rw [← Nat.cast_sum, hcard]
    rw [hcardR, div_self (ne_of_gt hnR)]
  obtain ⟨s, hs, hm, he⟩ := hAll w hw0 hwsum
  apply OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1.hom_lift_fractional G vega13Adj hn φ hφ s hs hm
  convert he using 2
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    (vega13_match_eq_ite s x y).symm

end Vega13Weighted

#print axioms Vega13Weighted.sparseHalfOfMap
