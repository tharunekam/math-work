import FleetHelpers.Deletion

/-! Labeled one-vertex deletion, including the exact averaging identity for a given family. -/

namespace FleetHelpers.VertexDeletion

open Finset

def eraseVertex {n : ℕ} (v : Fin (n+1)) (H : Finset (Finset (Fin (n+1)))) (r : ℕ) :
    Finset (Finset (Fin n)) :=
  (univ.powersetCard r).filter fun s => s.map v.succAboveEmb ∈ H

theorem absent_from_map {n : ℕ} (v : Fin (n+1)) (s : Finset (Fin n)) :
    v ∉ s.map v.succAboveEmb := by
  intro hv
  obtain ⟨x, _, hx⟩ := mem_map.mp hv
  exact Fin.succAbove_ne v x hx

theorem eraseVertex_image {n r : ℕ} (v : Fin (n+1)) (H : Finset (Finset (Fin (n+1))))
    (hu : H.IsUniform r) :
    (eraseVertex v H r).image (·.map v.succAboveEmb) = H.filter (fun e => v ∉ e) := by
  ext e
  constructor
  · intro h
    obtain ⟨s, hs, rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨(mem_filter.mp hs).2, absent_from_map v s⟩
  · intro h
    obtain ⟨he, hv⟩ := mem_filter.mp h
    have sub : e ⊆ (univ : Finset (Fin n)).map v.succAboveEmb := by
      intro x hx
      obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq (fun h : x = v => hv (h ▸ hx))
      exact mem_map.mpr ⟨z, mem_univ _, hz⟩
    obtain ⟨s, _, rfl⟩ := subset_map_iff.mp sub
    exact mem_image.mpr ⟨s, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
      by simpa only [card_map] using hu _ he⟩, he⟩, rfl⟩

theorem card_eraseVertex {n r : ℕ} (v : Fin (n+1)) (H : Finset (Finset (Fin (n+1))))
    (hu : H.IsUniform r) :
    (eraseVertex v H r).card = (H.filter (fun e => v ∉ e)).card := by
  rw [← eraseVertex_image v H hu, card_image_of_injective _ (map_injective _)]

theorem eraseVertex_uniform {n r : ℕ} (v : Fin (n+1)) (H : Finset (Finset (Fin (n+1)))) :
    (eraseVertex v H r).IsUniform r := by
  intro s hs
  exact (mem_powersetCard.mp (mem_filter.mp hs).1).2

theorem eraseVertex_free {n r k : ℕ} (v : Fin (n+1)) (H : Finset (Finset (Fin (n+1))))
    (hf : ¬ H.ContainsCompleteHypergraph r k) :
    ¬ (eraseVertex v H r).ContainsCompleteHypergraph r k := by
  rintro ⟨S, hS, hcl⟩
  apply hf
  refine ⟨S.map v.succAboveEmb, by rwa [card_map], ?_⟩
  intro T hT
  obtain ⟨hst, hTr⟩ := mem_powersetCard.mp hT
  obtain ⟨U, hU, rfl⟩ := subset_map_iff.mp hst
  rw [card_map] at hTr
  exact (mem_filter.mp (hcl (mem_powersetCard.mpr ⟨hU, hTr⟩))).2

theorem sum_deletions {n r : ℕ} (H : Finset (Finset (Fin (n+1)))) (hu : H.IsUniform r) :
    ∑ v : Fin (n+1), (eraseVertex v H r).card = H.card * (n+1-r) := by
  simp_rw [card_eraseVertex _ _ hu, card_filter]
  rw [sum_comm, card_eq_sum_ones, sum_mul]
  refine sum_congr rfl fun e he => ?_
  rw [← card_filter, show (univ.filter fun v : Fin (n+1) => v ∉ e) = eᶜ by ext; simp,
    card_compl, Fintype.card_fin, hu e he, one_mul]

/-- An arbitrary family above a degree threshold has a labeled deletion meeting it. -/
theorem exists_large_deletion {n r : ℕ} (H : Finset (Finset (Fin (n+1))))
    (hu : H.IsUniform r) (t : ℕ) (h : (n+1)*t < H.card*(n+1-r)) :
    ∃ v : Fin (n+1), t < (eraseVertex v H r).card := by
  by_contra! small
  have hb : (∑ v : Fin (n+1), (eraseVertex v H r).card) ≤ ∑ _v : Fin (n+1), t :=
    sum_le_sum fun v _ => small v
  rw [sum_deletions H hu] at hb
  have hle : H.card*(n+1-r) ≤ (n+1)*t := by simpa using hb
  exact (Nat.not_lt_of_ge hle) h

end FleetHelpers.VertexDeletion
