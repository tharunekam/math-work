import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Function.Basic

/-! A one-digit change from a private point identifies a unique congruence
cylinder. Counting such changes gives the simultaneous private-digit bound. -/
namespace A154258.PrivateDigit

variable {ι β α : Type*} [DecidableEq ι]

def Contains (axes : Set ι) (value point : ι → β) : Prop :=
  ∀ j ∈ axes, point j = value j

/-- Any cylinder meeting a single-coordinate edit while missing the original
point must prescribe this exact coordinate and its new value. -/
theorem changed_axis {axes : Set ι} {value base : ι → β} {i : ι} {u : β}
    (outside : ¬ Contains axes value base)
    (hit : Contains axes value (Function.update base i u)) :
    i ∈ axes ∧ base i ≠ value i ∧ u = value i := by
  classical
  have hbad : ∃ j ∈ axes, base j ≠ value j := by
    by_contra! h
    exact outside h
  obtain ⟨j, hj, hne⟩ := hbad
  have hji : j = i := by
    by_contra h
    exact hne (by simpa only [Function.update_of_ne h] using hit j hj)
  subst j
  exact ⟨hj, hne, by simpa only [Function.update_self] using hit i hj⟩

theorem unique_edit {axes : Set ι} {value base : ι → β} {i j : ι} {u v : β}
    (outside : ¬ Contains axes value base)
    (first : Contains axes value (Function.update base i u))
    (second : Contains axes value (Function.update base j v)) :
    i = j ∧ u = v := by
  obtain ⟨hi, hbad, hu⟩ := changed_axis outside first
  have hij : i = j := by
    by_contra h
    exact hbad (by simpa only [Function.update_of_ne h] using second i hi)
  subst j
  exact ⟨rfl, hu.trans (changed_axis outside second).2.2.symm⟩

/-- The selected edits inject into the chosen covering cylinders. The caller
may restrict the collection to cylinders fixing one of the tested axes. -/
theorem marked_card_le (marks : Finset (ι × β)) (boxes : Finset α)
    (base : ι → β) (axes : α → Set ι) (value : α → ι → β)
    (outside : ∀ c ∈ boxes, ¬ Contains (axes c) (value c) base)
    (cover : ∀ m ∈ marks, ∃ c ∈ boxes,
      Contains (axes c) (value c) (Function.update base m.1 m.2)) :
    marks.card ≤ boxes.card := by
  classical
  let f (m : marks) : boxes :=
    ⟨(cover m.val m.property).choose, (cover m.val m.property).choose_spec.1⟩
  have hit (m : marks) :
      Contains (axes (f m).val) (value (f m).val) (Function.update base m.val.1 m.val.2) :=
    (cover m.val m.property).choose_spec.2
  have inj : Function.Injective f := by
    intro a b hab
    have ha := hit a
    rw [hab] at ha
    obtain ⟨h₁, h₂⟩ := unique_edit (outside (f b).val (f b).property) ha (hit b)
    exact Subtype.ext (Prod.ext h₁ h₂)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

#print axioms changed_axis
#print axioms unique_edit
#print axioms marked_card_le

end A154258.PrivateDigit
