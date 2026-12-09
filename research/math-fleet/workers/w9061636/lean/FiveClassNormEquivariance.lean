import FiveClassNorm
import FiveClassMapFunctor
import Mathlib.RingTheory.Norm.Basic

open scoped nonZeroDivisors
namespace BealCM.FiveFibre
noncomputable section

attribute [local instance] FractionRing.liftAlgebra

variable {R S : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S]
    [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
    (α : R ≃+* R) (β : S ≃+* S)
    (coefficients : ∀ r, β (algebraMap R S r) = algebraMap R S (α r))

/-- The genuine integral norm commutes with a semilinear square of
ring automorphisms. The field-norm square is derived on the actual
fraction fields from the integral coefficient square. -/
theorem integral_norm_semilinear (x : S) :
    α (Algebra.intNorm R S x) = Algebra.intNorm R S (β x) := by
  let K := FractionRing R
  let L := FractionRing S
  let αK : K ≃+* K := IsFractionRing.ringEquivOfRingEquiv α
  let βL : L ≃+* L := IsFractionRing.ringEquivOfRingEquiv β
  have base (r : R) : αK (algebraMap R K r) = algebraMap R K (α r) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap α r
  have total (s : S) : βL (algebraMap S L s) = algebraMap S L (β s) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap β s
  have square :
      (algebraMap K L).comp αK.toRingHom =
        βL.toRingHom.comp (algebraMap K L) := by
    apply IsFractionRing.ringHom_ext (A := R)
    intro r
    change algebraMap K L (αK (algebraMap R K r)) =
      βL (algebraMap K L (algebraMap R K r))
    calc
      _ = algebraMap S L (algebraMap R S (α r)) := by
        rw [base, ← IsScalarTower.algebraMap_apply R K L,
          IsScalarTower.algebraMap_apply R S L]
      _ = algebraMap S L (β (algebraMap R S r)) :=
        congrArg (algebraMap S L) (coefficients r).symm
      _ = βL (algebraMap S L (algebraMap R S r)) :=
        (total (algebraMap R S r)).symm
      _ = _ := by
        rw [← IsScalarTower.algebraMap_apply R S L,
          IsScalarTower.algebraMap_apply R K L]
  have norm_square (z : L) :
      αK (Algebra.norm K z) = Algebra.norm K (βL z) := by
    simpa only [RingEquiv.apply_symm_apply] using
      congrArg αK (Algebra.norm_eq_of_equiv_equiv αK βL square z)
  apply IsFractionRing.injective R K
  calc
    algebraMap R K (α (Algebra.intNorm R S x)) =
        αK (algebraMap R K (Algebra.intNorm R S x)) :=
      (base (Algebra.intNorm R S x)).symm
    _ = αK (Algebra.norm K (algebraMap S L x)) := by
      rw [Algebra.algebraMap_intNorm_fractionRing]
    _ = Algebra.norm K (algebraMap S L (β x)) := by
      rw [norm_square, total]
    _ = algebraMap R K (Algebra.intNorm R S (β x)) :=
      (Algebra.algebraMap_intNorm_fractionRing (β x)).symm

/-- The actual relative ideal norm commutes with the same semilinear
coefficient square. -/
theorem ideal_norm_semilinear (I : Ideal S) :
    Ideal.relNorm R (I.map β.toRingHom) = (Ideal.relNorm R I).map α.toRingHom := by
  rw [Ideal.relNorm_apply, Ideal.map_relNorm]
  apply congrArg Ideal.span
  ext z
  constructor
  · rintro ⟨x, membership, rfl⟩
    refine ⟨β.symm x, ?_, ?_⟩
    · rwa [SetLike.mem_coe, Ideal.symm_apply_mem_of_equiv_iff]
    · simpa only [Function.comp_apply, RingEquiv.apply_symm_apply] using
        integral_norm_semilinear α β coefficients (β.symm x)
  · rintro ⟨x, membership, rfl⟩
    refine ⟨β x, Ideal.mem_map_of_mem β.toRingHom membership, ?_⟩
    exact (integral_norm_semilinear α β coefficients x).symm

/-- Genuine class-group pushforward is equivariant for compatible
semilinear automorphisms of the source and target curves. -/
theorem class_norm_semilinear (D : ClassGroup S) :
    classNorm R S (classEquiv β D) = classEquiv α (classNorm R S D) := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective D
  change classNorm R S (classMap β.toRingHom β.injective (ClassGroup.mk0 I)) =
    classMap α.toRingHom α.injective (classNorm R S (ClassGroup.mk0 I))
  rw [classMap_integral, classNorm_integral, classNorm_integral, classMap_integral]
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  exact ideal_norm_semilinear α β coefficients I.val

/-- Actual pullback along one projection followed by the genuine norm
along the other commutes with coefficient automorphisms when both
projection squares commute. -/
theorem correspondence_class_semilinear
    (projection : R →+* S) (injective : Function.Injective projection)
    (projection_square :
      β.toRingHom.comp projection = projection.comp α.toRingHom)
    (D : ClassGroup R) :
    classNorm R S (classMap projection injective (classEquiv α D)) =
      classEquiv α (classNorm R S (classMap projection injective D)) := by
  have pullback :
      classEquiv β (classMap projection injective D) =
        classMap projection injective (classEquiv α D) := by
    exact classMap_intertwines projection injective
      α.toRingHom α.injective β.toRingHom β.injective projection_square D
  rw [← pullback]
  exact class_norm_semilinear α β coefficients (classMap projection injective D)

#print axioms integral_norm_semilinear
#print axioms ideal_norm_semilinear
#print axioms class_norm_semilinear
#print axioms correspondence_class_semilinear

end
end BealCM.FiveFibre
