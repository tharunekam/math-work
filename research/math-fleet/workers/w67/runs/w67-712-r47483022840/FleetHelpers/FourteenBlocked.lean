import FleetHelpers.MaximumDeletion
import FleetHelpers.BlowupDensity
import FleetHelpers.FourteenReduction

namespace FleetHelpers.FourteenReduction

open Finset FleetHelpers.VertexDeletion FleetHelpers.VertexLinks FleetHelpers.MaximumDeletion

/-- The finite obstruction to extending a maximizing thirteen-vertex family by 47 link pairs.
The last condition is exactly the minimum-degree cut used in the extension census. -/
def AllLinksBlocked : Prop :=
  ∀ B : Finset (Finset (Fin 13)), B.IsUniform 3 → ¬B.ContainsCompleteHypergraph 3 4 → B.card = 174 →
    ∀ L : Finset (Finset (Fin 13)), L.IsUniform 2 → L.card = 47 →
      (∀ i : Fin 13, 47-degree B i ≤ degree L i) →
      ∃ E ∈ B, E.powersetCard 2 ⊆ L

/-- A complete certificate for the thirteen-vertex obstruction proves the next two exact counts. -/
theorem fourteen_fifteen_of_blocked (h13 : Hypergraph.cliqueExtremalNumber 13 3 4 ≤ 174)
    (blocked : AllLinksBlocked) :
    Hypergraph.cliqueExtremalNumber 14 3 4 = 220 ∧
    Hypergraph.cliqueExtremalNumber 15 3 4 = 275 := by
  have answer : Hypergraph.cliqueExtremalNumber 14 3 4 = 220 := by
    rcases two_options h13 with done|exception
    · exact done
    obtain ⟨H,hu,hf,sz⟩ := FleetHelpers.exists_cliqueExtremalNumber_family 14 (by decide : 3 ≤ 4)
    have total : H.card = 221 := sz.trans exception
    have nine := nine_maximizing_deletions h13 H hu hf total
    have some : (univ.filter (fun v : Fin 14 => (eraseVertex v H 3).card = 174)).Nonempty :=
      card_pos.mp (by omega)
    obtain ⟨v,hv⟩ := some
    have old := (mem_filter.mp hv).2
    have link := card_decomposition v H hu
    have count : (edgeLink v H).card = 47 := by omega
    have largest (w : Fin 14) : (eraseVertex w H 3).card ≤ (eraseVertex v H 3).card := by
      rw [old]
      exact (FleetHelpers.Blowup.card_le_extremal_of_equiv (Equiv.refl _) _ (eraseVertex_uniform w H)
        (eraseVertex_free w H hf)).trans h13
    have degrees (i : Fin 13) : 47-degree (eraseVertex v H 3) i ≤ degree (edgeLink v H) i := by
      simpa only [count] using minimum_link_degree v i H hu largest
    obtain ⟨E,hE,full⟩ := blocked _ (eraseVertex_uniform v H) (eraseVertex_free v H hf) old
      _ (link_uniform v H) count degrees
    exact (no_complete_link v H hf hE full).elim
  exact ⟨answer,fifteen_of_fourteen answer.le⟩

end FleetHelpers.FourteenReduction
