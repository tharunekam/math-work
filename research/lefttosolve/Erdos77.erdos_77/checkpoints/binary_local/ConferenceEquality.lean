import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

namespace Erdos77Conference

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- When the endpoints form an edge, their common neighbors in the opposite
color are exactly the complement of the union of their two neighbor sets. -/
theorem opposite_common_count {v w : V} (h : G.Adj v w) :
    Fintype.card (Gᶜ.commonNeighbors v w) =
      Fintype.card V - (G.neighborFinset v ∪ G.neighborFinset w).card := by
  simp only [← Set.toFinset_card, commonNeighbors, Set.toFinset_inter, neighborSet_compl,
    Set.toFinset_sdiff, Set.toFinset_singleton, Set.toFinset_compl, ← neighborFinset_def]
  simp_rw [compl_neighborFinset_sdiff_inter_eq, sdiff_compl_neighborFinset_inter_eq h]
  rw [← Finset.compl_union, Finset.card_compl]

/-- At order 4B+1, uniform degrees and saturation of the same-color
common-neighbor cap on every edge force all conference graph parameters. -/
theorem conference_of_saturated_edges (B : ℕ) (hB : 0 < B)
    (horder : Fintype.card V = 4 * B + 1) (hreg : G.IsRegularOfDegree (2 * B))
    (hred : ∀ v w, G.Adj v w → Fintype.card (G.commonNeighbors v w) = B - 1)
    (hblue : ∀ v w, Gᶜ.Adj v w → Fintype.card (Gᶜ.commonNeighbors v w) = B - 1) :
    G.IsSRGWith (4 * B + 1) (2 * B) (B - 1) B := by
  refine ⟨horder, hreg, hred, ?_⟩
  intro v w hvw hnot
  have hedge : Gᶜ.Adj v w := (compl_adj G v w).mpr ⟨hvw, hnot⟩
  have hdeg : Fintype.card V - 1 - 2 * B = 2 * B := by omega
  have hreg' := hreg.compl
  rw [hdeg] at hreg'
  have hi : ((Gᶜ).neighborFinset v ∩ (Gᶜ).neighborFinset w).card = B - 1 := by
    let vertices := Gᶜ.neighborFinset v ∩ Gᶜ.neighborFinset w
    let e : ↥vertices ≃ Gᶜ.commonNeighbors v w :=
      { toFun := fun x => ⟨x.1, by
          have hx := x.2
          change x.1 ∈ Gᶜ.neighborFinset v ∩ Gᶜ.neighborFinset w at hx
          change Gᶜ.Adj v x.1 ∧ Gᶜ.Adj w x.1
          simpa only [Finset.mem_inter, mem_neighborFinset] using hx⟩
        invFun := fun x => ⟨x.1, by
          change x.1 ∈ Gᶜ.neighborFinset v ∩ Gᶜ.neighborFinset w
          simpa only [Finset.mem_inter, mem_neighborFinset] using
            (show Gᶜ.Adj v x.1 ∧ Gᶜ.Adj w x.1 from x.2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (Fintype.card_coe vertices).symm.trans ((Fintype.card_congr e).trans (hblue v w hedge))
  have hu := Finset.card_union_add_card_inter ((Gᶜ).neighborFinset v) ((Gᶜ).neighborFinset w)
  rw [hi, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree,
    hreg'.degree_eq v, hreg'.degree_eq w] at hu
  have hcount := opposite_common_count hedge
  have hsame : Gᶜᶜ.commonNeighbors v w = G.commonNeighbors v w := by rw [compl_compl]
  have hc := Fintype.card_congr (Equiv.setCongr hsame)
  omega

#print axioms Erdos77Conference.opposite_common_count
#print axioms Erdos77Conference.conference_of_saturated_edges

end Erdos77Conference
