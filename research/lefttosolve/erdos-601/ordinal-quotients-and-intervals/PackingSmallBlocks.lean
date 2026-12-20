import CardinalBlockSchedule

/-! # Disjoint packing outside small forbidden sets -/

namespace OrdinalRay

open Cardinal Set
open scoped Cardinal

/-- Simultaneous disjoint realization of arbitrary structures, each of
which fits outside any set of size below κ. The blocks need only be
individually smaller than κ, even at singular cardinalities. -/
theorem pack_robust_small_blocks {I V : Type} {κ : Cardinal.{0}} (infinite : ℵ₀ ≤ κ)
    (indices : #I ≤ κ) (B : I → Type) (small : ∀ i, #(B i) < κ)
    (P : ∀ i, (B i → V) → Prop)
    (robust : ∀ i (F : Set V), #F < κ → ∃ f : B i → V,
      Function.Injective f ∧ P i f ∧ ∀ x, f x ∉ F) (D : Set V) (forbid : #D < κ) :
    ∃ f : (Σ i, B i) → V, Function.Injective f ∧ (∀ x, f x ∉ D) ∧
      ∀ i, P i (fun x => f ⟨i,x⟩) := by
  classical
  obtain ⟨key,inj,prior⟩ := schedule_small_blocks_at_infinite_cardinal infinite indices B small
  let _ : LinearOrder I := LinearOrder.lift' key inj
  let _ : WellFoundedLT I := ⟨InvImage.wf key wellFounded_lt⟩
  have available (i : I) (prev : ∀ j, j < i → B j → V) :
      ∃ f : B i → V, Function.Injective f ∧ P i f ∧ (∀ x, f x ∉ D) ∧
        ∀ x j (h : j < i) y, f x ≠ prev j h y := by
    let past := Set.range (fun z : (Σ j : Set.Iio i, B j.val) => prev z.1.val z.1.property z.2)
    have smallPast : #past < κ := Cardinal.mk_range_le.trans_lt (prior i)
    have tiny : #(D ∪ past : Set V) < κ := (Cardinal.mk_union_le _ _).trans_lt
      (Cardinal.add_lt_of_lt infinite forbid smallPast)
    obtain ⟨f,unique,ok,out⟩ := robust i (D ∪ past) tiny
    refine ⟨f,unique,ok,fun x h => out x (Or.inl h),?_⟩
    intro x j h y eq
    exact out x (Or.inr ⟨⟨⟨j,h⟩,y⟩,eq.symm⟩)
  let next (i : I) (prev : ∀ j, j < i → B j → V) := (available i prev).choose
  let f : ∀ i, B i → V := wellFounded_lt.fix next
  have spec (i : I) : Function.Injective (f i) ∧ P i (f i) ∧ (∀ x, f i x ∉ D) ∧
      ∀ x j, j < i → ∀ y, f i x ≠ f j y := by
    let Q (g : B i → V) := Function.Injective g ∧ P i g ∧ (∀ x, g x ∉ D) ∧
      ∀ x j, j < i → ∀ y, g x ≠ f j y
    change Q (f i)
    have eq : f i = next i (fun j _ => f j) := WellFounded.fix_eq _ _ _
    exact (congrArg Q eq).mpr (available i (fun j _ => f j)).choose_spec
  refine ⟨fun z => f z.1 z.2,?_,fun z => (spec z.1).2.2.1 z.2,fun i => (spec i).2.1⟩
  rintro ⟨i,x⟩ ⟨j,y⟩ eq
  rcases lt_trichotomy i j with lt | same | gt
  · exact ((spec j).2.2.2 y i lt x eq.symm).elim
  · subst j
    exact congrArg (Sigma.mk i) ((spec i).1 eq)
  · exact ((spec i).2.2.2 x j gt y eq).elim

end OrdinalRay

#print axioms OrdinalRay.pack_robust_small_blocks
