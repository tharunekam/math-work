import FiveLocalizedPointTransport
import FiveGoodPointFamily
import FivePointProductBaseChange
import FiveClassMapFunctor

open Polynomial
open scoped BigOperators nonZeroDivisors
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower

/-- An actual commuting ring square transports the class of a finite
good point family. The coefficient reduction may have a nonzero kernel. -/
theorem point_family_class_transport
    {R A k S : Type*} [CommRing R] [CommRing A] [Field k]
    [CommRing S] [IsDedekindDomain S]
    (P : R[X]) (f : R →+* k)
    [IsDedekindDomain (doubleCover (P.map f))]
    (integral : doubleCover P →+* A) (fibre : A →+* S)
    (affine : doubleCover (P.map f) →+* S)
    (injective : Function.Injective affine)
    (base_square : fibre.comp integral =
      affine.comp (doubleCoverMap f P (P.map f) rfl))
    (χ : A ≃+* A) (action : S ≃+* S)
    (action_square : fibre.comp χ.toRingHom = action.toRingHom.comp fibre)
    (family moved : GoodPointFamily P)
    (transport :
      ((∏ j, pointIdeal P (family.abscissae j) (family.ordinates j)).map integral).map
          χ.toRingHom =
        (∏ j, pointIdeal P (moved.abscissae j) (moved.ordinates j)).map integral) :
    classEquiv action (classMap affine injective (family.toClass f)) =
      classMap affine injective (moved.toClass f) := by
  have mapped := congrArg (fun I : Ideal A => I.map fibre) transport
  simp only [Ideal.map_map] at mapped
  rw [← RingHom.comp_assoc, action_square, RingHom.comp_assoc] at mapped
  simp only [base_square] at mapped
  have ideals :
      ((∏ j, pointIdeal (P.map f) (f (family.abscissae j))
        (f (family.ordinates j))).map affine).map action.toRingHom =
      (∏ j, pointIdeal (P.map f) (f (moved.abscissae j))
        (f (moved.ordinates j))).map affine := by
    simpa only [← Ideal.map_map, point_product_basechange] using mapped
  change classMap action.toRingHom action.injective
      (classMap affine injective (family.toClass f)) =
    classMap affine injective (moved.toClass f)
  rw [classMap_comp]
  unfold GoodPointFamily.toClass pointProductClass
  rw [classMap_integral, classMap_integral]
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  simpa only [Ideal.map_map] using ideals

/-- Semilinear transport on the integral ordinate open constructs one
actual good family whose classes satisfy both the generic and reduced
action squares. -/
theorem good_family_transport_squares
    {R A k κ S T : Type*} [CommRing R] [CommRing A] [Field k] [Field κ]
    [CommRing S] [IsDedekindDomain S] [CommRing T] [IsDedekindDomain T]
    (P : R[X]) [Algebra (doubleCover P) A]
    [IsLocalization.Away (ycoord P) A]
    (f : R →+* k) (q : R →+* κ)
    [IsDedekindDomain (doubleCover (P.map f))]
    [IsDedekindDomain (doubleCover (P.map q))]
    (generic : A →+* S) (reduction : A →+* T)
    (generic_affine : doubleCover (P.map f) →+* S)
    (closed_affine : doubleCover (P.map q) →+* T)
    (generic_injective : Function.Injective generic_affine)
    (closed_injective : Function.Injective closed_affine)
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
    (family : GoodPointFamily P) :
    ∃ moved : GoodPointFamily P,
      classEquiv generic_action
          (classMap generic_affine generic_injective (family.toClass f)) =
        classMap generic_affine generic_injective (moved.toClass f) ∧
      classEquiv closed_action
          (classMap closed_affine closed_injective (family.toClass q)) =
        classMap closed_affine closed_injective (moved.toClass q) := by
  obtain ⟨u, v, relations, units, transport⟩ :=
    localized_point_product_transport P σ χ coefficients
      family.abscissae family.ordinates family.onCurve family.ordinateUnit
  let moved : GoodPointFamily P :=
    { count := family.count
      abscissae := u
      ordinates := v
      onCurve := relations
      ordinateUnit := units }
  exact ⟨moved,
    point_family_class_transport P f (algebraMap (doubleCover P) A)
      generic generic_affine generic_injective generic_square
      χ generic_action generic_action_square family moved transport,
    point_family_class_transport P q (algebraMap (doubleCover P) A)
      reduction closed_affine closed_injective closed_square
      χ closed_action closed_action_square family moved transport⟩

#print axioms point_family_class_transport
#print axioms good_family_transport_squares

end
end BealCM.FiveFibre.GeometricOdd
