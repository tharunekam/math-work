import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1
import Batteries.Tactic.OpenPrivate

/-! Lift the registered light/heavy reduction to all normalized weights on the same graph.
The full conclusion and proof body below reproduce the original registered upstream
sources at cf897bde0934deb069a1b2205766a03c07f71a5c. The original reduction introduces
six additional hypotheses anonymously; the strengthened signature omits them. -/

namespace Vega13Weighted
open scoped Classical
open private v8Adj random_half_sparse continuous_razborov_two_fifths hom_pullback_sparse_half wagner8_sparse_half
  vega13Adj vega13Adj_symm vega13Adj_tf foldP4 foldP4_hom
  vega13Auto vega13Auto_adj vega13Auto_fix_p4 vega13_match_eq_ite from OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1

/-- The unordered edge energy of a half is at most 1/50 for every unit weighting
of the specified thirteen-vertex graph. The displayed sum counts ordered edges. -/
def AllWeightings : Prop :=
  ∀ w : Fin 5 ⊕ Fin 8 → ℝ,
    (∀ z, 0 ≤ w z) →
    (∑ z, w z) = 1 →
    ∃ s : Fin 5 ⊕ Fin 8 → ℝ,
      (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧
      (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x : Fin 5 ⊕ Fin 8, ∑ y : Fin 5 ⊕ Fin 8,
        match x, y with
        | Sum.inl p, Sum.inl q =>
            if 2 ≤ (q.val + 5 - p.val) % 5 ∧ (q.val + 5 - p.val) % 5 ≤ 3 then s x * s y else 0
        | Sum.inl p, Sum.inr t =>
            if ((t.val = 0 ∨ t.val = 3) ∧ p.val < 2) ∨
               ((t.val = 4 ∨ t.val = 1) ∧ 2 ≤ p.val ∧ p.val < 4) ∨
               ((t.val = 2 ∨ t.val = 5) ∧ 4 ≤ p.val) then s x * s y else 0
        | Sum.inr t, Sum.inl p =>
            if ((t.val = 0 ∨ t.val = 3) ∧ p.val < 2) ∨
               ((t.val = 4 ∨ t.val = 1) ∧ 2 ≤ p.val ∧ p.val < 4) ∨
               ((t.val = 2 ∨ t.val = 5) ∧ 4 ≤ p.val) then s x * s y else 0
        | Sum.inr t₁, Sum.inr t₂ =>
            if (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
               (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
               (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
               (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
               (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6)) then s x * s y else 0) ≤ 1

set_option maxHeartbeats 1600000 in
theorem allWeightsOfCases : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H1 →
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H2 → AllWeightings := by
  intro h1 h2 w hw0 hwsum
  suffices hgoal : ∃ s : Fin 5 ⊕ Fin 8 → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if vega13Adj x y then s x * s y else 0) ≤ 1 by
    obtain ⟨s, hs1, hs2, hs3⟩ := hgoal
    refine ⟨s, hs1, hs2, ?_⟩
    convert hs3 using 2
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => vega13_match_eq_ite s x y
  by_cases hp4 : w (Sum.inl 4) = 0
  · let W : Fin 8 → ℝ := fun b => ∑ x ∈ Finset.univ.filter (fun x => x ≠ Sum.inl 4 ∧ foldP4 x = b), w x
    have hW0 : ∀ b, 0 ≤ W b := fun b => Finset.sum_nonneg fun x _ => hw0 x
    have hWsum : ∑ b : Fin 8, W b = 1 := by
      have h1 : ∑ x : Fin 5 ⊕ Fin 8, w x = ∑ x ∈ Finset.univ.erase (Sum.inl 4), w x := by
        symm; refine Finset.sum_subset (Finset.erase_subset _ _) fun x _ hx => ?_
        have hx4 : x = Sum.inl 4 := by by_contra h; exact hx (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)
        rw [hx4, hp4]
      rw [← hwsum, h1, ← Finset.sum_fiberwise_of_maps_to (g := foldP4) (t := (Finset.univ : Finset (Fin 8))) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr (by ext x; simp [Finset.mem_erase]) fun _ _ => rfl
    have hsol := wagner8_sparse_half W hW0 hWsum
    exact hom_pullback_sparse_half vega13Adj (fun a b => v8Adj a b = true) w hw0 (Sum.inl 4) foldP4 foldP4_hom hsol
  have hp4_pos : 0 < w (Sum.inl 4) := lt_of_le_of_ne (hw0 (Sum.inl 4)) (Ne.symm hp4)
  have hex_k : ∃ k : Fin 8,
      w (vega13Auto k (Sum.inr 1)) ≤ w (vega13Auto k (Sum.inr 0)) ∧
      w (vega13Auto k (Sum.inr 3)) ≤ w (vega13Auto k (Sum.inr 0)) ∧
      w (vega13Auto k (Sum.inr 4)) ≤ w (vega13Auto k (Sum.inr 3)) := by
    let D : Finset (Fin 5 ⊕ Fin 8) := {Sum.inr 0, Sum.inr 1, Sum.inr 3, Sum.inr 4}
    obtain ⟨v0, hv0D, hv0max⟩ := Finset.exists_max_image D w (by simp [D])
    have hpair : ∃ k₁ k₂ : Fin 8, vega13Auto k₁ (Sum.inr 0) = v0 ∧ vega13Auto k₂ (Sum.inr 0) = v0 ∧
        vega13Auto k₁ (Sum.inr 3) = vega13Auto k₂ (Sum.inr 4) ∧ vega13Auto k₁ (Sum.inr 4) = vega13Auto k₂ (Sum.inr 3) := by
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at hv0D
      rcases hv0D with rfl | rfl | rfl | rfl
      · exact ⟨0, 1, by decide, by decide, by decide, by decide⟩
      · exact ⟨2, 3, by decide, by decide, by decide, by decide⟩
      · exact ⟨4, 5, by decide, by decide, by decide, by decide⟩
      · exact ⟨6, 7, by decide, by decide, by decide, by decide⟩
    obtain ⟨k₁, k₂, h10, h20, h13, h14⟩ := hpair
    have hmem : ∀ k : Fin 8, ∀ t : Fin 8, t = 1 ∨ t = 3 → vega13Auto k (Sum.inr t) ∈ D := by
      intro k t ht; rcases ht with rfl | rfl <;> (revert k; decide)
    by_cases hle : w (vega13Auto k₁ (Sum.inr 4)) ≤ w (vega13Auto k₁ (Sum.inr 3))
    · exact ⟨k₁, by rw [h10]; exact hv0max _ (hmem k₁ 1 (Or.inl rfl)),
                  by rw [h10]; exact hv0max _ (hmem k₁ 3 (Or.inr rfl)), hle⟩
    · exact ⟨k₂, by rw [h20]; exact hv0max _ (hmem k₂ 1 (Or.inl rfl)),
                  by rw [h20]; exact hv0max _ (hmem k₂ 3 (Or.inr rfl)), by rw [← h13, ← h14]; linarith⟩
  obtain ⟨k, hk01, hk03, hk34⟩ := hex_k
  let w' : Fin 5 ⊕ Fin 8 → ℝ := fun z => w (vega13Auto k z)
  have hw'0 : ∀ z, 0 ≤ w' z := fun z => hw0 _
  have hw'sum : ∑ z, w' z = 1 := (Equiv.sum_comp (vega13Auto k) w).trans hwsum
  have hp4' : 0 < w' (Sum.inl 4) := by dsimp only [w']; rw [vega13Auto_fix_p4]; exact hp4_pos
  suffices hsol : ∃ s' : Fin 5 ⊕ Fin 8 → ℝ, (∀ z, 0 ≤ s' z ∧ s' z ≤ w' z) ∧ (∑ z, s' z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if vega13Adj x y then s' x * s' y else 0) ≤ 1 by
    obtain ⟨s', hs'01, hs'sum, hs'quad⟩ := hsol
    refine ⟨fun z => s' ((vega13Auto k).symm z), fun z => ?_, ?_, ?_⟩
    · simpa only [w', Equiv.apply_symm_apply] using hs'01 ((vega13Auto k).symm z)
    · exact (Equiv.sum_comp (vega13Auto k).symm s').trans hs'sum
    · have hQ_eq : (∑ x, ∑ y, if vega13Adj x y then s' ((vega13Auto k).symm x) * s' ((vega13Auto k).symm y) else 0) =
          ∑ x, ∑ y, if vega13Adj x y then s' x * s' y else 0 := by
        rw [← Equiv.sum_comp (vega13Auto k)]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Equiv.sum_comp (vega13Auto k)]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [vega13Auto_adj, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rw [hQ_eq]; exact hs'quad
  by_cases hQ : 25 * (∑ x, ∑ y, if vega13Adj x y then w' x * w' y else 0) ≤ 4
  · exact random_half_sparse vega13Adj w' hw'0 hw'sum hQ
  push Not at hQ
  by_cases hI : ∃ I : Finset (Fin 5 ⊕ Fin 8), (∀ x ∈ I, ∀ y ∈ I, ¬ vega13Adj x y) ∧ 2 / 5 ≤ ∑ z ∈ I, w' z
  · obtain ⟨I, hI_indep, hI_ge⟩ := hI
    exact continuous_razborov_two_fifths vega13Adj (fun x y h => (vega13Adj_symm x y).mp h)
      vega13Adj_tf w' hw'0 hw'sum I hI_indep hI_ge
  push Not at hI
  by_cases hP : (∑ p : Fin 5, w' (Sum.inl p)) ≤ 1 / 2
  · exact h1 w' hw'0 hw'sum hp4' hk01 hk03 hk34 hP hQ hI
  · push Not at hP
    exact h2 w' hw'0 hw'sum hp4' hk01 hk03 hk34 hP hQ hI

end Vega13Weighted

#print axioms Vega13Weighted.allWeightsOfCases
