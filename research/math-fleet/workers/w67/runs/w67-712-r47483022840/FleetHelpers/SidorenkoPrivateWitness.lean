import FleetHelpers.SidorenkoCover

/-! A private clique witness in the physical cyclic-colour construction.
The extension hypotheses describe retaining the missing core inside its window
and putting at most one vertex in every outside colour. -/

namespace FleetHelpers.SidorenkoPrivateWitness

open Finset FleetHelpers.SidorenkoCover

variable {V : Type*} [DecidableEq V] {q : ℕ} [NeZero q]

private theorem offset_shift {c j j' : Fin q}
    (h : (c-j').val + (j'-j).val < q) :
    (c-j).val = (c-j').val + (j'-j).val := by
  have hshift : c-j = (c-j') + (j'-j) := by rw [sub_add_sub_cancel]
  rw [hshift, Fin.val_add, Nat.mod_eq_of_lt h]

theorem unique_missing_of_window_extension {m : ℕ} (hm : 0 < m) (hq : m < q)
    (χ : V → Fin q) (j : Fin q) (E T F : Finset V)
    (hE : E.card = m+1) (hF : F.card = m+1) (hFT : F ⊆ T)
    (hEstrict : ∀ s : Fin (m+1), 0 < s.val → s.val < (prefixSet E χ j s.val).card)
    (hin : ∀ x ∈ T, (χ x-j).val < m → x ∈ E)
    (hout : ∀ c : Fin q, m ≤ (c-j).val →
      (T.filter fun x => χ x = c).card ≤ 1)
    (hmiss : Missing (m+1) χ F) : F = E := by
  obtain ⟨j', hstart⟩ := hmiss
  let d : ℕ := (j'-j).val
  by_cases hd0 : d = 0
  · have hz : j'-j = 0 := by
      apply Fin.ext
      simpa [d] using hd0
    have hj : j' = j := sub_eq_zero.mp hz
    subst j'
    have hs := hstart (⟨m, by omega⟩ : Fin (m+1)) hm
    change m < (prefixSet F χ j m).card at hs
    have hsub : prefixSet F χ j m ⊆ F := filter_subset _ _
    have heq : prefixSet F χ j m = F := eq_of_subset_of_card_le hsub (by omega)
    apply eq_of_subset_of_card_le ?_ (by omega)
    intro x hx
    have hx' : x ∈ prefixSet F χ j m := by rwa [heq]
    exact hin x (hFT hx) (mem_filter.mp hx').2
  · by_cases hdm : d < m
    · have hdpos : 0 < d := by omega
      have hmd : 0 < m-d := by omega
      have hs := hstart (⟨m-d, by omega⟩ : Fin (m+1)) hmd
      change m-d < (prefixSet F χ j' (m-d)).card at hs
      have he := hEstrict (⟨d, by omega⟩ : Fin (m+1)) hdpos
      change d < (prefixSet E χ j d).card at he
      have hb : prefixSet F χ j' (m-d) ⊆ E \ prefixSet E χ j d := by
        intro x hx
        have hxF := (mem_filter.mp hx).1
        have hxoff := (mem_filter.mp hx).2
        change (χ x-j').val < m-d at hxoff
        have hshift : (χ x-j).val = (χ x-j').val + d := by
          apply offset_shift
          change (χ x-j').val + d < q
          omega
        refine mem_sdiff.mpr ⟨hin x (hFT hxF) (by omega), ?_⟩
        intro hbad
        have hbad' := (mem_filter.mp hbad).2
        change (χ x-j).val < d at hbad'
        omega
      have hc := card_le_card hb
      have hsub : prefixSet E χ j d ⊆ E := filter_subset _ _
      rw [card_sdiff_of_subset hsub] at hc
      omega
    · have hs := hstart (⟨1, by omega⟩ : Fin (m+1)) (by change 0 < (1 : ℕ); omega)
      change 1 < (prefixSet F χ j' 1).card at hs
      have hb : prefixSet F χ j' 1 ⊆ T.filter (fun x => χ x = j') := by
        intro x hx
        have hxF := (mem_filter.mp hx).1
        have hxoff := (mem_filter.mp hx).2
        change (χ x-j').val < 1 at hxoff
        have hz : χ x-j' = 0 := by
          apply Fin.ext
          have hzero : (χ x-j').val = 0 := by omega
          simpa using hzero
        exact mem_filter.mpr ⟨hFT hxF, sub_eq_zero.mp hz⟩
      have hc := card_le_card hb
      have hle := hout j' (by change m ≤ d; omega)
      omega

theorem complete_of_private_extension [Fintype V] {m : ℕ}
    (hm : 0 < m) (hq : m < q) (χ : V → Fin q) (j : Fin q)
    (E T : Finset V) (G : Finset (Finset V))
    (hE : E.card = m+1) (hT : T.card = q+1)
    (hEstrict : ∀ s : Fin (m+1), 0 < s.val → s.val < (prefixSet E χ j s.val).card)
    (hin : ∀ x ∈ T, (χ x-j).val < m → x ∈ E)
    (hout : ∀ c : Fin q, m ≤ (c-j).val →
      (T.filter fun x => χ x = c).card ≤ 1)
    (hG : edges (m+1) χ ⊆ G) (hEG : E ∈ G) :
    G.ContainsCompleteHypergraph (m+1) (q+1) := by
  refine ⟨T, hT, ?_⟩
  intro F hF
  obtain ⟨hFT, hFc⟩ := mem_powersetCard.mp hF
  by_cases hmiss : Missing (m+1) χ F
  · have hFE := unique_missing_of_window_extension hm hq χ j E T F
      hE hFc hFT hEstrict hin hout hmiss
    rwa [hFE]
  · apply hG
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ F, hFc⟩, hmiss⟩

end FleetHelpers.SidorenkoPrivateWitness
