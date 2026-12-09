import Mathlib.RingTheory.ClassGroup.ExtendedHom

open scoped nonZeroDivisors

namespace BealCM.FiveFibre

noncomputable def classEnd {R : Type*} [CommRing R] [IsDomain R] (f : R→+*R)
    (hf : Function.Injective f) : ClassGroup R→*ClassGroup R :=
  letI : Algebra R R := f.toAlgebra
  letI : Module R R := @Algebra.toModule R R _ _ f.toAlgebra
  letI : Module.IsTorsionFree R R := Module.isTorsionFree_iff_algebraMap_injective.mpr hf
  ClassGroup.extendedHom R R

def mappedIdeal {R : Type*} [CommRing R] [IsDomain R] (f : R→+*R)
    (hf : Function.Injective f) (I : (Ideal R)⁰) : (Ideal R)⁰ :=
  ⟨I.1.map f,mem_nonZeroDivisors_iff_ne_zero.mpr
    ((Ideal.map_eq_bot_iff_of_injective hf).not.mpr (mem_nonZeroDivisors_iff_ne_zero.mp I.2))⟩

theorem classEnd_integral {R : Type*} [CommRing R] [IsDedekindDomain R]
    (f : R→+*R) (hf : Function.Injective f) (I : (Ideal R)⁰) :
    classEnd f hf (ClassGroup.mk0 I)=ClassGroup.mk0 (mappedIdeal f hf I) := by
  let : Algebra R R := f.toAlgebra
  let : Module R R := @Algebra.toModule R R _ _ f.toAlgebra
  have : Module.IsTorsionFree R R := Module.isTorsionFree_iff_algebraMap_injective.mpr hf
  exact ClassGroup.extendedHom_mk0 R R I

#print axioms classEnd_integral

end BealCM.FiveFibre
