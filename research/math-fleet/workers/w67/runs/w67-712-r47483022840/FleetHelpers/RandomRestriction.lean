import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace FleetHelpers.RandomRestriction

open Finset

/-- Separate the values at an injected list of coordinates from all other independent labels. -/
noncomputable def split {I J : Type*} (f : I ↪ J) (A : Type*) :
    (J → A) ≃ ((I → A) × ({j : J // j ∉ Set.range f} → A)) := by
  classical
  let e : I ≃ Set.range f := Equiv.ofInjective f f.injective
  refine
    { toFun := fun g => (fun i => g (f i),fun j => g j)
      invFun := fun p j => if h : j ∈ Set.range f then p.1 (e.symm ⟨j,h⟩) else p.2 ⟨j,h⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro g
    funext j
    by_cases h : j ∈ Set.range f
    · simp only [dif_pos h]
      exact congrArg g (congrArg Subtype.val (e.apply_symm_apply ⟨j,h⟩))
    · simp [h]
  · rintro ⟨u,v⟩
    apply Prod.ext
    · funext i
      have hi : f i ∈ Set.range f := ⟨i,rfl⟩
      simp only [dif_pos hi]
      exact congrArg u (e.symm_apply_apply i)
    · funext j
      simp [j.property]

theorem restriction_count {I J A : Type*} [Fintype I] [Fintype J] [Fintype A]
    [DecidableEq I] [DecidableEq J]
    (f : I ↪ J) (bad : (I → A) → Prop) [DecidablePred bad] :
    Fintype.card (I → A)*(univ.filter (fun χ : J → A => bad (fun i => χ (f i)))).card =
      (univ.filter bad).card*Fintype.card (J → A) := by
  classical
  let R := {j : J // j ∉ Set.range f} → A
  let e := split f A
  let localBad := univ.filter bad
  let ambientBad := univ.filter (fun χ : J → A => bad (fun i => χ (f i)))
  have eq : ambientBad.map e.toEmbedding = localBad ×ˢ (univ : Finset R) := by
    ext p
    constructor
    · intro hp
      obtain ⟨χ,hχ,rfl⟩ := mem_map.mp hp
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hχ).2⟩,mem_univ _⟩
    · intro hp
      refine mem_map.mpr ⟨e.symm p,mem_filter.mpr ⟨mem_univ _,?_⟩,e.apply_symm_apply p⟩
      change bad (e (e.symm p)).1
      rw [e.apply_symm_apply]
      exact (mem_filter.mp (mem_product.mp hp).1).2
  have num : ambientBad.card = localBad.card*Fintype.card R := by
    simpa only [card_map,card_product,card_univ] using congrArg Finset.card eq
  have den : Fintype.card (J → A) = Fintype.card (I → A)*Fintype.card R := by
    simpa only [Fintype.card_prod] using Fintype.card_congr e
  change _*ambientBad.card = localBad.card*_
  rw [num,den]
  ac_rfl

end FleetHelpers.RandomRestriction
