import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Erdos132.RadialQuotientRigidity

open Finset
open scoped Classical

/-- The quotients which become the angular coefficients of a diagonal shell
after its common real scale is removed. -/
noncomputable def quotients {G : Type*} [CommGroup G] (X : Finset G) : Finset G :=
  (X ×ˢ X).image (fun p => p.1/p.2)

/-- A shell at the minimum possible diagonal signature count is a coset.
Normalization by any direction of the shell produces the entire subgroup,
with exactly as many elements as the original shell. -/
theorem normalized_of_minimum {G : Type*} [CommGroup G] (X : Finset G) {u : G} (member : u∈X)
    (minimal : (quotients X).card≤X.card) :
    ∃ T : Finset G, ∃ H : Subgroup G,
      T=X.image (fun x => x/u) ∧ T=quotients X ∧ T.card=X.card ∧
      (T : Set G)=(H : Set G) ∧ ∀ x : G, x∈X ↔ x/u∈H := by
  classical
  let T := X.image (fun x => x/u)
  have inj : Function.Injective (fun x : G => x/u) := by
    intro x y eq
    simpa using congrArg (fun z => z*u) eq
  have size : T.card=X.card := card_image_of_injective _ inj
  have within : T ⊆ quotients X := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨(v,u),mem_product.mpr ⟨hv,member⟩,rfl⟩
  have same : T=quotients X := eq_of_subset_of_card_le within (minimal.trans size.symm.le)
  have one : (1:G)∈T := mem_image.mpr ⟨u,member,by simp⟩
  have div_closed {a b : G} (ha : a∈T) (hb : b∈T) : a/b∈T := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
    rw [same]
    exact mem_image.mpr ⟨(v,w),mem_product.mpr ⟨hv,hw⟩,(div_div_div_cancel_right v w u).symm⟩
  have inv_closed {v : G} (hv : v∈T) : v⁻¹∈T := by simpa using div_closed one hv
  let H : Subgroup G := {
    carrier := (T : Set G)
    one_mem' := one
    mul_mem' := fun ha hb => by simpa using div_closed ha (inv_closed hb)
    inv_mem' := fun ha => inv_closed ha }
  refine ⟨T,H,rfl,same,size,rfl,?_⟩
  intro x
  constructor
  · intro hx
    exact mem_image_of_mem _ hx
  · intro hx
    obtain ⟨y,hy,hit⟩ := mem_image.mp (show x/u∈T from hx)
    exact inj hit ▸ hy

end Erdos132.RadialQuotientRigidity

#print axioms Erdos132.RadialQuotientRigidity.normalized_of_minimum
