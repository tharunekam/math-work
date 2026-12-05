import TriangleLists

open Finset

namespace W64.PairPalette

/-- Missing colors give distinct heavy supports, each meeting every member
of the nonempty family F. Injectivity of the heavy precoloring makes the
support for a missing color independent of which edge supplied it. -/
theorem missing_colors_transversals {n k : ℕ} (F H : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → Fin n) (nonempty : F.Nonempty)
    (inj : Set.InjOn c (H : Set (Finset (Fin n))))
    (sparse : ∀ e ∈ F, ∀ D ∈ H, (e ∩ D).card ≤ 1)
    (many : k ≤ ((univ : Finset (Fin n)) \ F.biUnion (supportList H c)).card) :
    ∃ B : Fin k → Finset (Fin n), Function.Injective B ∧ (∀ i, B i ∈ H) ∧
      (∀ e ∈ F, ∀ i, (e ∩ B i).Nonempty) ∧ (∀ e ∈ F, ∀ i, (e ∩ B i).card ≤ 1) := by
  classical
  let M := (univ : Finset (Fin n)) \ F.biUnion (supportList H c)
  have cap : Fintype.card (Fin k) ≤ Fintype.card M := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using many
  let chosen : Fin k ↪ M := (Function.Embedding.nonempty_of_card_le cap).some
  have missing (e : Finset (Fin n)) (he : e ∈ F) (i : Fin k) :
      (chosen i).val ∉ supportList H c e := by
    intro assigned
    exact (mem_sdiff.mp (chosen i).property).2 (mem_biUnion.mpr ⟨e,he,assigned⟩)
  obtain ⟨e₀,he₀⟩ := nonempty
  have representative (i : Fin k) : ∃ D ∈ H, c D = (chosen i).val := by
    obtain ⟨D,hD,_,color⟩ := not_mem_supportList_iff.mp (missing e₀ he₀ i)
    exact ⟨D,hD,color⟩
  let B (i : Fin k) := (representative i).choose
  have info (i : Fin k) : B i ∈ H ∧ c (B i) = (chosen i).val := (representative i).choose_spec
  refine ⟨B, ?_, fun i => (info i).1, ?_, fun e he i => sparse e he _ (info i).1⟩
  · intro i j eqn
    apply chosen.injective
    apply Subtype.ext
    exact (info i).2.symm.trans ((congrArg c eqn).trans (info j).2)
  · intro e he i
    obtain ⟨D,hD,hit,color⟩ := not_mem_supportList_iff.mp (missing e he i)
    have eqn : D = B i := inj hD (info i).1 (color.trans (info i).2.symm)
    exact eqn ▸ hit

end W64.PairPalette
