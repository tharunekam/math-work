import Lean
namespace W163.QuotientColorResilience
def MonoOn {α : Type} (f : α → Bool) (U : α → Prop) (c : Bool) : Prop :=
  ∀ x, U x → f x = c
theorem commonColor {α : Type} {f : α → Bool} {U W : α → Prop}
    {c d : Bool} {v : α} (hu : MonoOn f U c) (hw : MonoOn f W d)
    (hvu : U v) (hvw : W v) : c = d :=
  (hu v hvu).symm.trans (hw v hvw)
theorem unionMono {α : Type} {f : α → Bool} {U W : α → Prop}
    {c : Bool} (hu : MonoOn f U c) (hw : MonoOn f W c) :
    MonoOn f (fun x => U x ∨ W x) c := by
  intro x hx
  cases hx with
  | inl h => exact hu x h
  | inr h => exact hw x h
theorem survivesEdit {α : Type} {f g : α → Bool} {U : α → Prop} {c : Bool}
    (hm : MonoOn f U c) (ha : ∀ x, U x → f x = g x) :
    MonoOn g U c := by
  intro x hx
  exact (ha x hx).symm.trans (hm x hx)
theorem lostHitsEdit {α : Type} {f g : α → Bool} {U : α → Prop} {c : Bool}
    (hm : MonoOn f U c) (hl : ¬ MonoOn g U c) :
    ∃ x, U x ∧ f x ≠ g x := by
  apply Classical.byContradiction
  intro hn
  apply hl
  apply survivesEdit hm
  intro x hx
  exact Classical.byContradiction (fun he => hn ⟨x, hx, he⟩)
#print axioms commonColor
#print axioms unionMono
#print axioms survivesEdit
#print axioms lostHitsEdit
end W163.QuotientColorResilience
