import CommonRegularShells
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace Erdos132.CommonRegularShells

open Finset
open Erdos132.GenericRotationSpectrum (signatures exceptional cross)
open scoped Classical ComplexConjugate

/-- The distinct unit directions of a regular h-gon. -/
private noncomputable def finiteRoots (h : ℕ) [NeZero h] : Fintype (rootsOfUnity h ℂ) :=
  Fintype.ofFinite _
attribute [local instance] finiteRoots

private def rootEmbedding (h : ℕ) : rootsOfUnity h ℂ ↪ ℂ where
  toFun z := ((z : ℂˣ) : ℂ)
  inj' _ _ e := Subtype.ext (Units.ext e)

noncomputable def directions (h : ℕ) [NeZero h] : Finset ℂ :=
  (univ : Finset (rootsOfUnity h ℂ)).map (rootEmbedding h)

theorem directions_card (h : ℕ) [NeZero h] : (directions h).card=h := by
  unfold directions
  rw [card_map,card_univ,← Nat.card_eq_fintype_card,Complex.card_rootsOfUnity]

private theorem direction_one (h : ℕ) [NeZero h] : 1∈directions h :=
  mem_map.mpr ⟨1,mem_univ _,rfl⟩

private theorem direction_unit {h : ℕ} [NeZero h] {u : ℂ} (hu : u∈directions h) : ‖u‖=1 := by
  obtain ⟨x,_,rfl⟩ := mem_map.mp hu
  exact Complex.norm_eq_one_of_mem_rootsOfUnity x.property

private theorem direction_quot {h : ℕ} [NeZero h] {u v : ℂ}
    (hu : u∈directions h) (hv : v∈directions h) : v*conj u∈directions h := by
  obtain ⟨x,_,rfl⟩ := mem_map.mp hu
  obtain ⟨y,_,rfl⟩ := mem_map.mp hv
  refine mem_map.mpr ⟨y*x⁻¹,mem_univ _,?_⟩
  change (((y : ℂˣ)*((x : ℂˣ)⁻¹) : ℂˣ) : ℂ)=((y : ℂˣ):ℂ)*conj ((x : ℂˣ):ℂ)
  rw [Units.val_mul]
  exact congrArg (fun t : ℂ => ((y : ℂˣ):ℂ)*t) (Complex.conj_rootsOfUnity x.property).symm

/-- For every positive order h, equally spaced h-point shells achieve
exactly h times the number of unordered pairs of positive radii. -/
theorem regular_cross_card (h : ℕ) [NeZero h] (P Q : Finset ℝ)
    (posP : ∀ r∈P,0<r) (posQ : ∀ s∈Q,0<s) {u : ℂ} (unit : ‖u‖=1)
    (generic : u∉exceptional (signatures (shells P (directions h)) (shells Q (directions h)))) :
    (cross (shells P (directions h)) (shells Q (directions h)) u).card =
      (P.card*Q.card-(P∩Q).card.choose 2)*h := by
  calc
    _ = (P.card*Q.card-(P∩Q).card.choose 2)*(directions h).card :=
      generic_cross_card posP posQ (direction_one h) (fun _ => direction_unit)
        (fun _ hx _ hy => direction_quot hx hy) unit generic
    _ = _ := congrArg (fun k => (P.card*Q.card-(P∩Q).card.choose 2)*k) (directions_card h)

end Erdos132.CommonRegularShells

#print axioms Erdos132.CommonRegularShells.directions_card
#print axioms Erdos132.CommonRegularShells.regular_cross_card
