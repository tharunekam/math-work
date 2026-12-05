import TenDeletionTransport

namespace Erdos132.TenDeletionGeometry

open Erdos132.TenDeletionBudget Erdos132.TenDeletionTransport Erdos132.PatternRestriction

/-- The exact finite statement supplied by the classification of realized nine-site colourings. -/
abbrev NineClassification :=
  ∀ d : Colouring 9 4, Realizable d → ∃ m : Colour, Nonempty (Embedding (Model m) d)

private theorem symmLabel {n : Nat} (d : Colouring n 4) (a b : Fin n) :
    label d a b = label d b a := by
  simp only [label, min_comm a b, max_comm a b]

def first (d : Colouring 10 4) : Colouring 9 4 := fun a b => d a.castSucc b.castSucc

private theorem first_label (d : Colouring 10 4) (a b : Vertex) :
    label (first d) a b = label d a.castSucc b.castSucc := by
  by_cases h : a ≤ b
  · have h' : a.castSucc ≤ b.castSucc := h
    simp only [label, first, min_eq_left h, max_eq_right h, min_eq_left h', max_eq_right h']
  · have rev : b ≤ a := le_of_lt (lt_of_not_ge h)
    have rev' : b.castSucc ≤ a.castSucc := rev
    simp only [label, first, min_eq_right rev, max_eq_left rev, min_eq_right rev', max_eq_left rev']

def firstEmbedding (d : Colouring 10 4) : Embedding (first d) d where
  site := ⟨Fin.castSucc, fun _ _ e => Fin.castSucc_inj.mp e⟩
  colour := Function.Embedding.refl _
  edges a b _ := (first_label d a b).symm

private def replacementSite (v : Vertex ↪ Vertex) (i a : Vertex) : Fin 10 :=
  if a = i then Fin.last 9 else (v a).castSucc

private theorem replacement_injective (v : Vertex ↪ Vertex) (i : Vertex) :
    Function.Injective (replacementSite v i) := by
  intro a b e
  by_cases ha : a = i <;> by_cases hb : b = i
  · exact ha.trans hb.symm
  · exact ((v b).castSucc_lt_last.ne' (by simpa only [replacementSite, if_pos ha, if_neg hb] using e)).elim
  · exact ((v a).castSucc_lt_last.ne (by simpa only [replacementSite, if_neg ha, if_pos hb] using e)).elim
  · apply v.injective
    exact Fin.castSucc_inj.mp (by simpa only [replacementSite, if_neg ha, if_neg hb] using e)

private noncomputable def colourPerm {m : Colour} {d : Colouring 10 4} (e : Embedding (Model m) (first d)) :
    Equiv.Perm Colour := Equiv.ofBijective e.colour (Finite.injective_iff_bijective.mp e.colour.injective)

private noncomputable def newColour {m : Colour} {d : Colouring 10 4} (e : Embedding (Model m) (first d))
    (a : Vertex) : Colour := (colourPerm e).symm (label d (e.site a).castSucc (Fin.last 9))

/-- The colour labels of the new spokes use the inverse of the first model's colour permutation. -/
noncomputable def replacementEmbedding {m : Colour} {d : Colouring 10 4}
    (e : Embedding (Model m) (first d)) (i : Vertex) : Embedding (replaced m (newColour e) i) d where
  site := ⟨replacementSite e.site i, replacement_injective e.site i⟩
  colour := e.colour
  edges := by
    intro a b ab
    change label d (replacementSite e.site i a) (replacementSite e.site i b) =
      colourPerm e (label (replaced m (newColour e) i) a b)
    rw [replaced_label]
    by_cases ha : a = i
    · subst a
      have hb : b ≠ i := ab.symm
      simp only [replacementSite, replaced, if_pos rfl, if_neg hb, newColour, Equiv.apply_symm_apply]
      exact symmLabel d _ _
    · by_cases hb : b = i
      · subst b
        simp only [replacementSite, replaced, if_pos rfl, if_neg ha, newColour, Equiv.apply_symm_apply]
      · simp only [replacementSite, replaced, if_neg ha, if_neg hb]
        exact (first_label d (e.site a) (e.site b)).symm.trans (e.edges a b ab)

/-- Every ten-site four-colour realization would have a nine-site deletion whose frequency statistic is forbidden. -/
theorem no_realization (classify : NineClassification) (d : Colouring 10 4) : ¬Realizable d := by
  intro rd
  obtain ⟨m, ⟨e⟩⟩ := classify (first d) (restrict_realization (firstEmbedding d) rd)
  let f := newColour e
  obtain ⟨i, bad⟩ := some_bad_deletion m f
  have realized : Realizable (replaced m f i) := restrict_realization (replacementEmbedding e i) rd
  obtain ⟨m', ⟨e'⟩⟩ := classify (replaced m f i) realized
  have good := embedding_allowed m' (replaced m f i) e'
  rw [deletion_frequency, bad] at good
  contradiction

end Erdos132.TenDeletionGeometry

#print axioms Erdos132.TenDeletionGeometry.replacementEmbedding
#print axioms Erdos132.TenDeletionGeometry.no_realization
