import ProjectionSweepCut
import Mathlib.Data.Finset.Card

namespace Erdos132.ProjectionSweepCut
open Finset
open scoped Classical

/-- Both sets of transferred sites lie on a single physical event level. Thus
one event always has at least twice its cut depth many sites on that line. -/
theorem double_depth_witness {α β : Type*} [LinearOrder β] {n : ℕ} (P Q : Fin n ≃ α)
    (key : α → β)
    (before : Monotone (fun i => key (P i))) (after : Monotone (fun i => key (Q i)))
    (m : ℕ) (positive : 0 < (exits P Q m).card) :
    ∃ (b : β) (F : Finset α), F.card = 2*(exits P Q m).card ∧ ∀ x∈F,key x=b := by
  obtain ⟨b,left,right⟩ := common_key before after (card_pos.mp positive)
  refine ⟨b,exits P Q m ∪ exits Q P m,changed_card P Q m,?_⟩
  intro x hx
  rcases mem_union.mp hx with h|h
  · exact left x h
  · exact right x h

end Erdos132.ProjectionSweepCut

#print axioms Erdos132.ProjectionSweepCut.double_depth_witness
