import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite

namespace FleetHelpers.DeletionExchange

open Finset

variable {α : Type*} [DecidableEq α]

/-- When the edge insertion is safe after deleting the vertex, any newly
completed tetrahedron consists of that vertex and the inserted edge. -/
theorem only_new_tetrahedron (H : Finset (Finset α)) (v : α) (e : Finset α)
    (hc : e.card = 3) (hv : v ∉ e) (hH : ¬ H.ContainsCompleteHypergraph 3 4)
    (hD : ¬ (insert e (H.filter (fun q => v ∉ q))).ContainsCompleteHypergraph 3 4)
    {S : Finset α} (h4 : S.card = 4) (hS : S.powersetCard 3 ⊆ insert e H) :
    S = insert v e := by
  classical
  have he : e ∈ S.powersetCard 3 := by
    by_contra hem
    apply hH
    refine ⟨S, h4, ?_⟩
    intro q hq
    have hne : q ≠ e := fun h => hem (h ▸ hq)
    exact (mem_insert.mp (hS hq)).resolve_left hne
  have hvS : v ∈ S := by
    by_contra hn
    apply hD
    refine ⟨S, h4, ?_⟩
    intro q hq
    rcases mem_insert.mp (hS hq) with h | h
    · exact mem_insert.mpr (Or.inl h)
    · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨h, fun hvq =>
        hn ((mem_powersetCard.mp hq).1 hvq)⟩))
  have hsub : insert v e ⊆ S := insert_subset hvS (mem_powersetCard.mp he).1
  exact (eq_of_subset_of_card_le hsub (by rw [h4, card_insert_of_notMem hv, hc])).symm

/-- Exchange one incident edge for an addable deletion edge, preserving size
and tetrahedron-freeness. When a tetrahedron is formed, any specified edge
of the new tetrahedron that contains the vertex can be removed. -/
theorem exchange (H : Finset (Finset α)) (v : α) (e : Finset α)
    (hc : e.card = 3) (hv : v ∉ e) (he : e ∉ H)
    (hH : ¬ H.ContainsCompleteHypergraph 3 4)
    (hD : ¬ (insert e (H.filter (fun q => v ∉ q))).ContainsCompleteHypergraph 3 4)
    (hlink : ∃ f ∈ H, v ∈ f)
    (x : α) (hx : x ∈ e) :
    ∃ f ∈ H, v ∈ f ∧
      (¬ (insert e (H.erase f)).ContainsCompleteHypergraph 3 4) ∧
      (insert e (H.erase f)).card = H.card ∧
      (insert e (H.erase f)).filter (fun q => v ∉ q) =
        insert e (H.filter (fun q => v ∉ q)) ∧
      ((insert e H).ContainsCompleteHypergraph 3 4 → f = (insert v e).erase x) := by
  classical
  have hvx : v ≠ x := fun h => hv (h ▸ hx)
  have aux (f : Finset α) (hf : f ∈ H) (hvf : v ∈ f)
      (hkill : (insert e H).ContainsCompleteHypergraph 3 4 → f = (insert v e).erase x) :
      ∃ f ∈ H, v ∈ f ∧
        (¬ (insert e (H.erase f)).ContainsCompleteHypergraph 3 4) ∧
        (insert e (H.erase f)).card = H.card ∧
        (insert e (H.erase f)).filter (fun q => v ∉ q) =
          insert e (H.filter (fun q => v ∉ q)) ∧
        ((insert e H).ContainsCompleteHypergraph 3 4 → f = (insert v e).erase x) := by
    have hne : f ≠ e := fun h => hv (h ▸ hvf)
    refine ⟨f, hf, hvf, ?_, ?_, ?_, hkill⟩
    · rintro ⟨S, h4, hS⟩
      have hsup : S.powersetCard 3 ⊆ insert e H := by
        intro a ha
        rcases mem_insert.mp (hS ha) with h | h
        · exact mem_insert.mpr (Or.inl h)
        · exact mem_insert.mpr (Or.inr (mem_erase.mp h).2)
      have hfS : f ∈ S.powersetCard 3 := by
        rw [only_new_tetrahedron H v e hc hv hH hD h4 hsup,
          hkill ⟨S, h4, hsup⟩]
        refine mem_powersetCard.mpr ⟨erase_subset _ _, ?_⟩
        rw [card_erase_of_mem (mem_insert_of_mem hx), card_insert_of_notMem hv, hc]
      rcases mem_insert.mp (hS hfS) with h | h
      · exact hne h
      · exact (mem_erase.mp h).1 rfl
    · rw [card_insert_of_notMem (fun h => he (mem_erase.mp h).2), card_erase_of_mem hf]
      have hp := card_pos.mpr ⟨f,hf⟩
      omega
    · ext q
      by_cases hq : q = f
      · subst q
        simp [hvf, hne]
      · by_cases hqe : q = e
        · subst q
          simp [hv]
        · simp [hq, hqe]
  by_cases hins : (insert e H).ContainsCompleteHypergraph 3 4
  · obtain ⟨S,h4,hS⟩ := hins
    have hei := only_new_tetrahedron H v e hc hv hH hD h4 hS
    subst S
    let f := (insert v e).erase x
    have hvf : v ∈ f := mem_erase.mpr ⟨hvx, mem_insert_self _ _⟩
    have hf : f ∈ (insert v e).powersetCard 3 := by
      refine mem_powersetCard.mpr ⟨erase_subset _ _, ?_⟩
      change ((insert v e).erase x).card = 3
      rw [card_erase_of_mem (mem_insert_of_mem hx), card_insert_of_notMem hv, hc]
    exact aux f ((mem_insert.mp (hS hf)).resolve_left (fun h => hv (h ▸ hvf)))
      hvf (fun _ => rfl)
  · obtain ⟨f,hf,hvf⟩ := hlink
    exact aux f hf hvf (fun h => (hins h).elim)

end FleetHelpers.DeletionExchange
