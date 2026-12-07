prelude
import W868Draft.NineteenFaceWitness
import W868Draft.NineteenDeletionData

namespace W868.SmallestNonfold.Nineteen

open W868.SmallestNonfold.Data (face)
open W868.SmallestNonfold.DeletionData (afterDeletion)

private theorem face_agreement : ∀ i : Fin 19, face (chosen i) = DeletionData.face i := by decide

theorem all_deletions_fold (k i : Fin 19) (h : i ≠ k) :
    afterDeletion k (face (chosen i)).1 ≠ afterDeletion k (face (chosen i)).2.1 ∧
    afterDeletion k (face (chosen i)).2.1 ≠ afterDeletion k (face (chosen i)).2.2 ∧
    afterDeletion k (face (chosen i)).2.2 ≠ afterDeletion k (face (chosen i)).1 := by
  rw [face_agreement]
  exact DeletionData.checked k i h

/-- Every proper subfamily folds, with the explicit witness for any omitted face. -/
theorem folds_if_omits (keep : Fin 19 → Prop) {k : Fin 19} (missing : ¬ keep k) :
    ∃ f : Fin 29 → Fin 3, ∀ i : Fin 19, keep i →
      f (face (chosen i)).1 ≠ f (face (chosen i)).2.1 ∧
      f (face (chosen i)).2.1 ≠ f (face (chosen i)).2.2 ∧
      f (face (chosen i)).2.2 ≠ f (face (chosen i)).1 := by
  refine ⟨afterDeletion k,?_⟩
  intro i included
  exact all_deletions_fold k i (fun eq => missing (eq ▸ included))

end W868.SmallestNonfold.Nineteen

#print axioms W868.SmallestNonfold.Nineteen.all_deletions_fold
#print axioms W868.SmallestNonfold.Nineteen.folds_if_omits
