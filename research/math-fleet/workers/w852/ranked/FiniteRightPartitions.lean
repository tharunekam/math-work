import LabeledFiniteRectangles
import Mathlib.SetTheory.Cardinal.Regular

/-! Full-size fibers for an arbitrary index set no larger than the right vertex set. -/

namespace OrdinalRay

open Cardinal Set
open scoped Cardinal

universe u

/-- Every infinite right side admits a partition into |J| pieces of its own
cardinality when J is nonempty and has cardinality at most the right side. -/
theorem label_with_full_fibers {Y J : Type u} (j₀ : J) (inf : ℵ₀ ≤ #Y) (few : #J ≤ #Y) :
    ∃ label : Y → J, ∀ j, #Y ≤ #(label ⁻¹' {j}) := by
  classical
  let put (y : Y) := (j₀, y)
  have inj : Function.Injective put := fun _ _ h => congrArg Prod.snd h
  have down : #(J × Y) ≤ #Y := by
    simpa only [Cardinal.mk_prod, Cardinal.lift_id] using Cardinal.mul_le_of_le inf few le_rfl
  let e := (Cardinal.eq.mp (le_antisymm (Cardinal.mk_le_of_injective inj) down)).some
  let label (y : Y) := (e y).1
  refine ⟨label, ?_⟩
  intro j
  let fiber (y : Y) : label ⁻¹' ({j} : Set J) :=
    ⟨e.symm (j,y), by change (e (e.symm (j,y))).1 = j; rw [e.apply_symm_apply]⟩
  have injection : Function.Injective fiber := by
    intro x y h
    have eq : e.symm (j,x) = e.symm (j,y) := congrArg Subtype.val h
    exact congrArg Prod.snd (e.symm.injective eq)
  exact Cardinal.mk_le_of_injective injection

/-- Every finite-valued one-sided map from an uncountable-cofinality left side
has a full empty rectangle with any infinite right side, even a larger one. -/
theorem one_sided_rectangle_at_uncountable_cofinality {X Y : Type}
    (nbr : X → Finset Y) (cof : ℵ₀ < (#X).ord.cof) (inf : ℵ₀ ≤ #Y) :
    ∃ A : Set X, ∃ B : Set Y, #X ≤ #A ∧ #Y ≤ #B ∧
      ∀ x ∈ A, ∀ y ∈ B, y ∉ nbr x := by
  obtain ⟨tag, size⟩ := label_with_full_fibers (Y := Y) (J := ℕ) 0 inf (by simpa using inf)
  exact full_rectangle_of_labeled_right nbr tag (Function.Embedding.refl ℕ) size cof

/-- An uncountable right side also gives a full rectangle with a left side
having only a countable sequence of cardinal bounds. -/
theorem one_sided_rectangle_at_countable_cofinality {X Y : Type}
    (nbr : X → Finset Y) (left : ℵ₀ < #X) (right : ℵ₀ < #Y)
    (bounds : ℕ → Cardinal) (below : ∀ n, bounds n < #X)
    (cofinal : ∀ c < #X, ∃ n, c ≤ bounds n) :
    ∃ A : Set X, ∃ B : Set Y, #X ≤ #A ∧ #Y ≤ #B ∧
      ∀ x ∈ A, ∀ y ∈ B, y ∉ nbr x := by
  classical
  let J := (ℵ₁ : Cardinal.{0}).ord.ToType
  have size : #J = ℵ₁ := by simp [J]
  have infJ : ℵ₀ ≤ #J := by rw [size]; exact Cardinal.aleph0_lt_aleph_one.le
  letI : Infinite J := Cardinal.aleph0_le_mk_iff.mp infJ
  have few : #J ≤ #Y := by rw [size]; exact Cardinal.aleph_one_le_iff.mpr right
  have reg : ℵ₀ < (#J).ord.cof := by
    rw [size, Cardinal.isRegular_aleph_one.cof_ord]
    exact Cardinal.aleph0_lt_aleph_one
  obtain ⟨tag, full⟩ := label_with_full_fibers (Y := Y) (Classical.arbitrary J) right.le few
  exact full_rectangle_of_countably_bounded_left nbr tag full left reg bounds below cofinal

end OrdinalRay

#print axioms OrdinalRay.label_with_full_fibers
#print axioms OrdinalRay.one_sided_rectangle_at_uncountable_cofinality
#print axioms OrdinalRay.one_sided_rectangle_at_countable_cofinality
