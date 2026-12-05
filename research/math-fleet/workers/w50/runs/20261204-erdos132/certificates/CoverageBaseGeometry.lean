import CoverageBaseEncode
import CoverageEmbedding
import CoverageInduction

namespace Erdos132.Coverage
open Erdos132.PatternRestriction

/-- The packed row of an arbitrary four-site colouring agrees on every edge. -/
def fourRowEmbedding (d : Colouring 4 4) : Embedding (packed 4 (fourRow d).val) d where
  site := Function.Embedding.refl _
  colour := Function.Embedding.refl _
  edges i j ne := by
    change label d i j = label (packed 4 (fourRow d).val) i j
    rcases lt_or_gt_of_ne ne with h | h
    · simpa only [label,min_eq_left h.le,max_eq_right h.le] using (fourRow_edges d i j h).symm
    · simpa only [label,min_eq_right h.le,max_eq_left h.le] using (fourRow_edges d j i h).symm

/-- The root case of the orbit induction, for the 22 four-site patterns. -/
theorem base_of_checked {keep : ℕ → ℕ → Prop} (model : Fin 22 → ℕ)
    (covered : ∀ i : Fin 4096, ∃ j : Fin 22, ∃ w : ℕ, Valid 4 4 (by decide) (model j) i.val w)
    (split : ∀ j, (¬ Realizable (packed 4 (model j))) ∨ keep 4 (model j))
    (d : Colouring 4 4) (hd : Realizable d) : HasRepresentative keep d := by
  obtain ⟨j, w, h⟩ := covered (fourRow d)
  let e := (fourRowEmbedding d).comp (embeddingOfValid h)
  rcases split j with bad | good
  · exact (bad (restrict_realization e hd)).elim
  · exact ⟨model j, good, ⟨e⟩⟩

end Erdos132.Coverage

#print axioms Erdos132.Coverage.base_of_checked
