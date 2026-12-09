import Mathlib
import PaletteRefinement

namespace Erdos132.ColourWordNormalization

/-- A palette permutation numbers the colors in their order of first occurrence.
Every smaller label has therefore appeared strictly earlier in the word. -/
theorem exists_normalizing_permutation {m k : ℕ} (word : Fin m → Fin k) :
    ∃ σ : Equiv.Perm (Fin k),
      ∀ (i : Fin m) (r : Fin k),
        r.val < (σ (word i)).val →
          ∃ j : Fin m, j < i ∧ σ (word j) = r := by
  classical
  let first : Finset (Fin m) :=
    Finset.univ.filter fun i => ∀ j : Fin m, j < i → word j ≠ word i
  let positions : Fin first.card ≃o first := first.orderIsoOfFin rfl
  have position_is_first (a : Fin first.card) :
      ∀ j : Fin m, j < (positions a).val →
        word j ≠ word (positions a).val :=
    (Finset.mem_filter.mp (positions a).property).2
  have colors_injective :
      Function.Injective (fun a : Fin first.card => word (positions a).val) := by
    intro a b same
    by_contra unequal
    rcases lt_or_gt_of_ne unequal with earlier | later
    · exact position_is_first b _ (positions.strictMono earlier) same
    · exact position_is_first a _ (positions.strictMono later) same.symm
  let colors : Fin first.card ↪ Fin k :=
    ⟨fun a => word (positions a).val, colors_injective⟩
  have size_bound : first.card ≤ k := by
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective colors colors.injective
  obtain ⟨σ, agrees⟩ :=
    PaletteRefinement.exists_standardizing_permutation size_bound colors
  have represented (i : Fin m) :
      ∃ a : Fin first.card, (positions a).val ≤ i ∧ colors a = word i := by
    let occurrences : Finset (Fin m) :=
      Finset.univ.filter fun j => word j = word i
    have i_member : i ∈ occurrences :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
    have occurrences_nonempty : occurrences.Nonempty := ⟨i, i_member⟩
    let representative : Fin m := occurrences.min' occurrences_nonempty
    have representative_member : representative ∈ occurrences :=
      occurrences.min'_mem occurrences_nonempty
    have representative_value : word representative = word i :=
      (Finset.mem_filter.mp representative_member).2
    have representative_first : representative ∈ first := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro j earlier same
      have j_member : j ∈ occurrences :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, same.trans representative_value⟩
      have least : representative ≤ j := occurrences.min'_le j j_member
      exact (not_le_of_gt earlier) least
    let a : Fin first.card := positions.symm ⟨representative, representative_first⟩
    have at_a : (positions a).val = representative :=
      congrArg Subtype.val (positions.apply_symm_apply ⟨representative, representative_first⟩)
    refine ⟨a, ?_, ?_⟩
    · rw [at_a]
      exact occurrences.min'_le i i_member
    · change word (positions a).val = word i
      rw [at_a]
      exact representative_value
  refine ⟨σ, ?_⟩
  intro i r smaller
  obtain ⟨a, position_le, value⟩ := represented i
  have normalized : σ (word i) = Fin.castLE size_bound a := by
    rw [← value]
    exact agrees a
  have rank_lt : r.val < a.val := by
    rw [normalized] at smaller
    exact smaller
  let b : Fin first.card := ⟨r.val, lt_trans rank_lt a.isLt⟩
  have b_lt_a : b < a := rank_lt
  have position_lt : (positions b).val < (positions a).val :=
    positions.strictMono b_lt_a
  refine ⟨(positions b).val, lt_of_lt_of_le position_lt position_le, ?_⟩
  change σ (colors b) = r
  rw [agrees b]
  exact Fin.ext rfl

end Erdos132.ColourWordNormalization

#print axioms Erdos132.ColourWordNormalization.exists_normalizing_permutation
