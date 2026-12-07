prelude
import Init.Classical

namespace Erdos711.QuotientMatching

universe u v w

/-- Lift distinct quotient values to row representatives, keeping the chosen value for each row. -/
theorem liftRepresentatives {ι : Type u} {α : Type v} {β : Type w}
    (φ : α → β) (N : ι → α → Prop) (g : ι → β)
    (hg : ∀ i j, g i = g j → i = j)
    (rowLift : ∀ i, ∃ x, N i x ∧ φ x = g i) :
    ∃ f : ι → α, (∀ i j, f i = f j → i = j) ∧ ∀ i, N i (f i) ∧ φ (f i) = g i :=
  let f : ι → α := fun i => Classical.choose (rowLift i)
  let hf : ∀ i, N i (f i) ∧ φ (f i) = g i := fun i => Classical.choose_spec (rowLift i)
  ⟨f, fun i j h => hg i j (((hf i).2.symm.trans (congrArg φ h)).trans (hf j).2), hf⟩

end Erdos711.QuotientMatching

#print axioms Erdos711.QuotientMatching.liftRepresentatives
