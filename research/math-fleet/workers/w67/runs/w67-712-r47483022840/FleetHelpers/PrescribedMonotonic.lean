import FleetHelpers.MarkedExtremalEnvelope

namespace FleetHelpers.PrescribedMonotonic
open Finset FleetHelpers.PairStarRestoration FleetHelpers.MarkedExtremalEnvelope

/-- Retain any prescribed smaller number of triples through a fixed pair. -/
theorem thinTo {n : Nat} (F : Finset (Finset (Fin n))) (a b : Fin n) (c : Nat)
    (hc : c ≤ (coedges F a b).card) (u : F.IsUniform 3)
    (safe : ¬ F.ContainsCompleteHypergraph 3 4) :
    ∃ G : Finset (Finset (Fin n)), G ⊆ F ∧ G.IsUniform 3 ∧
      ¬ G.ContainsCompleteHypergraph 3 4 ∧ (coedges G a b).card = c ∧
      G.card + (coedges F a b).card = F.card + c := by
  classical
  obtain ⟨K, hK, sizeK⟩ := Finset.exists_subset_card_eq hc
  let G := stripped F a b ∪ K
  have sub : G ⊆ F := by
    intro T hT
    rcases mem_union.mp hT with h | h
    · exact (mem_filter.mp h).1
    · exact (mem_filter.mp (hK h)).1
  have disj : Disjoint (stripped F a b) K := by
    apply Finset.disjoint_left.mpr
    intro T ht hk
    exact (mem_filter.mp ht).2 (mem_filter.mp (hK hk)).2
  have co : coedges G a b = K := by
    ext T
    constructor
    · intro ht
      obtain ⟨inG, paired⟩ := mem_filter.mp ht
      rcases mem_union.mp inG with h | h
      · exact ((mem_filter.mp h).2 paired).elim
      · exact h
    · intro hk
      exact mem_filter.mpr ⟨mem_union_right _ hk, (mem_filter.mp (hK hk)).2⟩
  refine ⟨G, sub, fun T ht => u T (sub ht), ?_, by rw [co, sizeK], ?_⟩
  · rintro ⟨Q, hQ, allFaces⟩
    exact safe ⟨Q, hQ, fun _ hT => sub (allFaces hT)⟩
  · have split := stripCard F a b
    change (stripped F a b ∪ K).card + _ = _
    rw [card_union_of_disjoint disj, sizeK]
    omega

theorem upperFromSmaller {n : Nat} (a b : Fin n) {c d : Nat} (hcd : c ≤ d) :
    prescribedAt a b d ≤ prescribedAt a b c + (d-c) := by
  classical
  conv_lhs => unfold prescribedAt Hypergraph.extremalNumber
  apply Finset.sup_le
  intro F hF
  simp only [Finset.mem_filter] at hF
  obtain ⟨within, safe, degree⟩ := hF
  have u : F.IsUniform 3 := fun _ ht => (mem_powersetCard.mp (mem_powerset.mp within ht)).2
  obtain ⟨G, _, ug, sg, degreeG, sizes⟩ := thinTo F a b c (degree ▸ hcd) u safe
  have upper := witnessBound G ug sg a b
  rw [degreeG] at upper
  omega

end FleetHelpers.PrescribedMonotonic
