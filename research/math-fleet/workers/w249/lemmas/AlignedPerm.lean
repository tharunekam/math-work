import Mathlib.Logic.Equiv.Basic

namespace TableauFleet

/-- Split a permutation that carries one predicate onto another into the two
actual restrictions. The inverse joins those restrictions pointwise. -/
noncomputable def alignedPermEquiv {X : Type*} (p q : X → Prop) :
    {e : Equiv.Perm X // ∀ x, p x ↔ q (e x)} ≃
      ({x // p x} ≃ {x // q x}) × ({x // ¬ p x} ≃ {x // ¬ q x}) := by
  classical
  let join (f : {x // p x} ≃ {x // q x}) (g : {x // ¬ p x} ≃ {x // ¬ q x}) :=
    Equiv.subtypeCongr f g
  have pos (f : {x // p x} ≃ {x // q x}) (g : {x // ¬ p x} ≃ {x // ¬ q x})
      (x : X) (h : p x) : join f g x = (f ⟨x,h⟩).val := by
    simp [join, Equiv.subtypeCongr, h]
  have neg (f : {x // p x} ≃ {x // q x}) (g : {x // ¬ p x} ≃ {x // ¬ q x})
      (x : X) (h : ¬ p x) : join f g x = (g ⟨x,h⟩).val := by
    simp [join, Equiv.subtypeCongr, h]
  refine
    { toFun := fun e => (e.val.subtypeEquiv e.property,
        e.val.subtypeEquiv (fun x => not_congr (e.property x)))
      invFun := fun w => ⟨join w.1 w.2, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    by_cases h : p x
    · exact iff_of_true h ((pos w.1 w.2 x h).symm ▸ (w.1 ⟨x,h⟩).property)
    · exact iff_of_false h ((neg w.1 w.2 x h).symm ▸ (w.2 ⟨x,h⟩).property)
  · intro e
    apply Subtype.ext
    apply Equiv.ext
    intro x
    by_cases h : p x
    · exact pos _ _ x h
    · exact neg _ _ x h
  · rintro ⟨f,g⟩
    apply Prod.ext
    · apply Equiv.ext
      intro x
      apply Subtype.ext
      exact pos f g x.val x.property
    · apply Equiv.ext
      intro x
      apply Subtype.ext
      exact neg f g x.val x.property

end TableauFleet
