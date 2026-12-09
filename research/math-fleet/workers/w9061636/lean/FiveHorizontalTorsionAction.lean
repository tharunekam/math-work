import FivePointTransportSquares
import FiveOddTorsionTransport
import FiveHorizontalClassMap

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower LocalizedTorsion

variable {R A k κ S T : Type*}
    [CommRing R] [CommRing A] [Field k] [Field κ] [CharP κ 5]
    [CommRing S] [IsDedekindDomain S] [CommRing T] [IsDedekindDomain T]
    (P : R[X]) (q : R →+* κ) [IsLocalHom q]
    (model : P.map q = X ^ 5 - X) (f : R →+* k)
    [IsDedekindDomain (doubleCover (P.map f))]
    [IsDedekindDomain (doubleCover (P.map q))]
    (generic_affine : doubleCover (P.map f) →+* S)
    (generic_injective : Function.Injective generic_affine)
    (closed_affine : doubleCover (P.map q) →+* T)
    (closed_injective : Function.Injective closed_affine)

/-- The actual generic ordinate-open class of a horizontal affine class. -/
def horizontalGenericMap :
    goodHorizontalClasses P q model f →* ClassGroup S :=
  (classMap generic_affine generic_injective).comp
    (goodHorizontalClasses P q model f).subtype

variable (respects : ∀ first second : GoodPointFamily P,
    first.toClass f = second.toClass f → first.toClass q = second.toClass q)

/-- The actual reduced ordinate-open class, after representative
independence has been proved for geometric point reduction. -/
def horizontalClosedMap :
    goodHorizontalClasses P q model f →* ClassGroup T :=
  (classMap closed_affine closed_injective).comp
    (goodHorizontalSpecialization P q model f respects)

variable [Algebra (doubleCover P) A] [IsLocalization.Away (ycoord P) A]
    (generic : A →+* S) (reduction : A →+* T)
    (generic_square : generic.comp (algebraMap (doubleCover P) A) =
      generic_affine.comp (doubleCoverMap f P (P.map f) rfl))
    (closed_square : reduction.comp (algebraMap (doubleCover P) A) =
      closed_affine.comp (doubleCoverMap q P (P.map q) rfl))
    (σ : R ≃+* R) (χ : A ≃+* A)
    (coefficients : ∀ r,
      χ (algebraMap (doubleCover P) A (scalar P r)) =
        algebraMap (doubleCover P) A (scalar P (σ r)))
    (generic_action : S ≃+* S) (closed_action : T ≃+* T)
    (generic_action_square :
      generic.comp χ.toRingHom = generic_action.toRingHom.comp generic)
    (closed_action_square :
      reduction.comp χ.toRingHom = closed_action.toRingHom.comp reduction)

/-- The given actual integral action transports every horizontal class
with the two class images prescribed by its actual fibre squares. -/
theorem horizontal_class_transport (x : goodHorizontalClasses P q model f) :
    ∃ y : goodHorizontalClasses P q model f,
      horizontalGenericMap P q model f generic_affine generic_injective y =
        classEquiv generic_action
          (horizontalGenericMap P q model f generic_affine generic_injective x) ∧
      horizontalClosedMap P q model f closed_affine closed_injective respects y =
        classEquiv closed_action
          (horizontalClosedMap P q model f closed_affine closed_injective respects x) := by
  let family := goodHorizontalRepresentative P q model f x
  have represents : family.toClass f = x.val :=
    good_horizontal_representative_class P q model f x
  obtain ⟨moved, generic_image, closed_image⟩ :=
    good_family_transport_squares P f q generic reduction
      generic_affine closed_affine generic_injective closed_injective
      generic_square closed_square σ χ coefficients generic_action closed_action
      generic_action_square closed_action_square family
  let y := goodHorizontalClassOfFamily P q model f moved
  refine ⟨y, ?_, ?_⟩
  · change classMap generic_affine generic_injective (moved.toClass f) =
      classEquiv generic_action (classMap generic_affine generic_injective x.val)
    rw [← represents]
    exact generic_image.symm
  · change classMap closed_affine closed_injective
        (goodHorizontalSpecialization P q model f respects y) =
      classEquiv closed_action (classMap closed_affine closed_injective
        (goodHorizontalSpecialization P q model f respects x))
    rw [good_horizontal_specialization_family]
    rw [good_horizontal_specialization_apply P q model f respects x family represents]
    exact closed_image.symm

/-- The generic-open map on the actual horizontal subgroup has only
the same two-torsion kernel as the full affine ordinate localization. -/
theorem horizontal_generic_kernel_square
    (roots : Fin 5 → k) (distinct : Function.Injective roots)
    (factor : P.map f = ∏ j : Fin 5, X - C (roots j))
    (localization :
      letI : Algebra (doubleCover (P.map f)) S := generic_affine.toAlgebra
      IsLocalization.Away (ycoord (P.map f)) S)
    (x : goodHorizontalClasses P q model f)
    (zero : horizontalGenericMap P q model f generic_affine generic_injective x = 1) :
    x ^ 2 = 1 := by
  let : Algebra (doubleCover (P.map f)) S := generic_affine.toAlgebra
  have : Module.IsTorsionFree (doubleCover (P.map f)) S :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr generic_injective
  have : IsLocalization.Away (ycoord (P.map f)) S := localization
  apply Subtype.ext
  exact split_curve_kernel_square (P.map f) roots distinct factor S x.val zero

variable (roots : Fin 5 → k) (distinct : Function.Injective roots)
    (factor : P.map f = ∏ j : Fin 5, X - C (roots j))
    (localization :
      letI : Algebra (doubleCover (P.map f)) S := generic_affine.toAlgebra
      IsLocalization.Away (ycoord (P.map f)) S)
    (p : ℕ) (odd : Odd p)

/-- The actual common-open action induces an action on the actual
odd horizontal torsion subgroup through its constructed point transport. -/
def horizontalTorsionAction :
    powerTorsion (goodHorizontalClasses P q model f) p →*
      powerTorsion (goodHorizontalClasses P q model f) p :=
  oddTorsionTransport
    (horizontalGenericMap P q model f generic_affine generic_injective)
    (horizontalClosedMap P q model f closed_affine closed_injective respects)
    (horizontal_generic_kernel_square P q model f generic_affine generic_injective
      roots distinct factor localization)
    p odd (classEquiv generic_action).toMonoidHom (classEquiv closed_action).toMonoidHom
    (horizontal_class_transport P q model f generic_affine generic_injective
      closed_affine closed_injective respects generic reduction generic_square closed_square
      σ χ coefficients generic_action closed_action generic_action_square closed_action_square)

/-- The constructed torsion action is the restriction of the actual
generic common-open ideal-class action. -/
theorem horizontal_torsion_action_generic
    (x : powerTorsion (goodHorizontalClasses P q model f) p) :
    horizontalGenericMap P q model f generic_affine generic_injective
        (horizontalTorsionAction P q model f generic_affine generic_injective
          closed_affine closed_injective respects generic reduction generic_square closed_square
          σ χ coefficients generic_action closed_action
          generic_action_square closed_action_square roots distinct factor localization
          p odd x).val =
      classEquiv generic_action
        (horizontalGenericMap P q model f generic_affine generic_injective x.val) :=
  odd_torsion_transport_generic _ _ _ _ _ _ _ _ x

/-- The actual reduced class map intertwines the constructed action
with the actual closed common-open action. -/
theorem horizontal_torsion_action_specialization
    (x : powerTorsion (goodHorizontalClasses P q model f) p) :
    torsionMap (horizontalClosedMap P q model f closed_affine closed_injective respects) p
        (horizontalTorsionAction P q model f generic_affine generic_injective
          closed_affine closed_injective respects generic reduction generic_square closed_square
          σ χ coefficients generic_action closed_action
          generic_action_square closed_action_square roots distinct factor localization
          p odd x) =
      torsionMap (classEquiv closed_action).toMonoidHom p
        (torsionMap (horizontalClosedMap P q model f closed_affine closed_injective respects) p x) :=
  odd_torsion_transport_specialization _ _ _ _ _ _ _ _ x

#print axioms horizontalGenericMap
#print axioms horizontalClosedMap
#print axioms horizontal_class_transport
#print axioms horizontal_generic_kernel_square
#print axioms horizontalTorsionAction
#print axioms horizontal_torsion_action_generic
#print axioms horizontal_torsion_action_specialization

end
end BealCM.FiveFibre.GeometricOdd
