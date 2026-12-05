import FleetHelpers.VertexDeletion

/-! The link of a vertex in a triple system and its relation to the labeled deletion. -/

namespace FleetHelpers.VertexLinks

open Finset FleetHelpers.VertexDeletion

def edgeLink {n : ℕ} (v : Fin (n+1)) (H : Finset (Finset (Fin (n+1)))) :
    Finset (Finset (Fin n)) :=
  (univ.powersetCard 2).filter fun p => insert v (p.map v.succAboveEmb) ∈ H

theorem link_uniform {n : ℕ} (v : Fin (n+1)) (H : Finset (Finset (Fin (n+1)))) :
    (edgeLink v H).IsUniform 2 := by
  intro p hp
  exact (mem_powersetCard.mp (mem_filter.mp hp).1).2

private theorem erased_subset {n : ℕ} (v : Fin (n+1)) (e : Finset (Fin (n+1))) :
    e.erase v ⊆ (univ : Finset (Fin n)).map v.succAboveEmb := by
  intro x hx
  obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq (mem_erase.mp hx).1
  exact mem_map.mpr ⟨z, mem_univ _, hz⟩

theorem image_link {n : ℕ} (v : Fin (n+1)) (H : Finset (Finset (Fin (n+1))))
    (hu : H.IsUniform 3) :
    (edgeLink v H).image (fun p => insert v (p.map v.succAboveEmb)) =
      H.filter (fun e => v ∈ e) := by
  ext e
  constructor
  · intro he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    exact mem_filter.mpr ⟨(mem_filter.mp hp).2, mem_insert_self _ _⟩
  · intro he
    obtain ⟨heH, hv⟩ := mem_filter.mp he
    obtain ⟨p, _, hp⟩ := subset_map_iff.mp (erased_subset v e)
    have hmap : p.map v.succAboveEmb = e.erase v := by first | exact hp | exact hp.symm
    have hp2 : p.card = 2 := by
      rw [← card_map (f := v.succAboveEmb), hmap, card_erase_of_mem hv, hu _ heH]
    have heq : insert v (p.map v.succAboveEmb) = e := by rw [hmap, insert_erase hv]
    exact mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hp2⟩,
      heq.symm ▸ heH⟩, heq⟩

/-- Both the absent and incident edge families reconstruct the original labeled family. -/
theorem reconstruct {n : ℕ} (v : Fin (n+1)) (H : Finset (Finset (Fin (n+1))))
    (hu : H.IsUniform 3) :
    (eraseVertex v H 3).image (·.map v.succAboveEmb) ∪
      (edgeLink v H).image (fun p => insert v (p.map v.succAboveEmb)) = H := by
  rw [eraseVertex_image v H hu, image_link v H hu]
  ext e
  simp only [mem_union, mem_filter]
  tauto

theorem card_decomposition {n : ℕ} (v : Fin (n+1)) (H : Finset (Finset (Fin (n+1))))
    (hu : H.IsUniform 3) :
    (eraseVertex v H 3).card + (edgeLink v H).card = H.card := by
  have inj : Function.Injective (fun p : Finset (Fin n) => insert v (p.map v.succAboveEmb)) := by
    intro a b hab
    have h := congrArg (fun e : Finset (Fin (n+1)) => e.erase v) hab
    simp only [erase_insert (absent_from_map v _)] at h
    exact map_injective _ h
  rw [card_eraseVertex v H hu, ← card_image_of_injective (edgeLink v H) inj, image_link v H hu]
  simpa only [add_comm] using H.card_filter_add_card_filter_not (fun e => v ∈ e)

/-- An edge in the deletion cannot have all three of its pairs in the link. -/
theorem no_complete_link {n : ℕ} (v : Fin (n+1)) (H : Finset (Finset (Fin (n+1))))
    (hf : ¬ H.ContainsCompleteHypergraph 3 4) {E : Finset (Fin n)}
    (he : E ∈ eraseVertex v H 3) : ¬ E.powersetCard 2 ⊆ edgeLink v H := by
  intro ht
  have hE := eraseVertex_uniform v H E he
  have hedge := (mem_filter.mp he).2
  apply hf
  refine ⟨insert v (E.map v.succAboveEmb), ?_, ?_⟩
  · rw [card_insert_of_notMem (absent_from_map v E), card_map, hE]
  · intro T hT
    obtain ⟨hsub, h3⟩ := mem_powersetCard.mp hT
    by_cases hv : v ∈ T
    · have hsub' : T.erase v ⊆ E.map v.succAboveEmb := by
        intro x hx
        exact (mem_insert.mp (hsub (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
      obtain ⟨p, hpE, hp⟩ := subset_map_iff.mp hsub'
      have hmap : p.map v.succAboveEmb = T.erase v := by first | exact hp | exact hp.symm
      have hp2 : p.card = 2 := by
        rw [← card_map (f := v.succAboveEmb), hmap, card_erase_of_mem hv, h3]
      have hlink := (mem_filter.mp (ht (mem_powersetCard.mpr ⟨hpE, hp2⟩))).2
      simpa only [hmap, insert_erase hv] using hlink
    · have hsub' : T ⊆ E.map v.succAboveEmb := by
        intro x hx
        exact (mem_insert.mp (hsub hx)).resolve_left (fun hxv => hv (hxv ▸ hx))
      have heq : T = E.map v.succAboveEmb := eq_of_subset_of_card_le hsub' (by rw [card_map, h3, hE])
      exact heq.symm ▸ hedge

end FleetHelpers.VertexLinks
