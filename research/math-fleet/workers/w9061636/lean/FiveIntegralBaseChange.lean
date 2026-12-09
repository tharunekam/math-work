import FiveBinaryGalois
import FreyBranchAlgebra

open Polynomial
namespace BealCM.FiveFibre.IntegralTower
noncomputable section

/-- Completion of a finite free monogenic algebra. The principal ideal
of five on the algebra is the image of the ideal of five in its base. -/
theorem complete_adjoin {R : Type*} [CommRing R]
    [IsAdicComplete (Ideal.span ({5}:Set R)) R] (P : R[X]) (hP : P.Monic) :
    IsAdicComplete (Ideal.span ({5}:Set (AdjoinRoot P))) (AdjoinRoot P) := by
  let I := Ideal.span ({5}:Set R)
  have h : IsAdicComplete I (AdjoinRoot P) :=
    BealCM.complete_of_coordinate_basis I (AdjoinRoot.powerBasis' hP).basis
  have h' := (IsAdicComplete.map_algebraMap_iff (I:=I) (S:=AdjoinRoot P) (M:=AdjoinRoot P)).2 h
  simpa [I,Ideal.map_span,Set.image_singleton] using h'

theorem cyclo_monic {R : Type*} [CommRing R] : (fifthCycloPoly R).Monic := by
  unfold fifthCycloPoly
  monicity!

theorem binary_complete {R : Type*} [CommRing R] [IsAdicComplete (Ideal.span ({5}:Set R)) R]
    (a : R) : IsAdicComplete (Ideal.span ({5}:Set (BinaryRing a))) (BinaryRing a) := by
  haveI : IsAdicComplete (Ideal.span ({5}:Set (Cyclo R))) (Cyclo R) :=
    complete_adjoin _ cyclo_monic
  haveI : IsAdicComplete (Ideal.span ({5}:Set (KummerRing a))) (KummerRing a) :=
    complete_adjoin _ (monic_X_pow_sub_C _ (by decide : 5≠0))
  exact complete_adjoin _ (monic_X_pow_sub_C _ (by decide : 2≠0))

/-- Base change for a monic defining polynomial preserves injectivity of
coefficient maps, without factoriality or integral closedness assumptions. -/
def adjoinMap {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S) (P : R[X]) (Q : S[X])
    (hq : P.map f=Q) : AdjoinRoot P→+*AdjoinRoot Q :=
  AdjoinRoot.map f P Q (by rw [hq])

theorem adjoinMap_mk {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S) (P : R[X]) (Q : S[X])
    (hq : P.map f=Q) (u : R[X]) : adjoinMap f P Q hq (AdjoinRoot.mk P u)=AdjoinRoot.mk Q (u.map f) := by
  induction u using Polynomial.induction_on' with
  | add g h hg hh => simp only [map_add,Polynomial.map_add,hg,hh]
  | monomial n r =>
    rw [←C_mul_X_pow_eq_monomial]
    simp [adjoinMap]

theorem adjoinMap_injective {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S) (hf : Function.Injective f)
    (P : R[X]) (hm : P.Monic) (Q : S[X]) (hq : P.map f=Q) : Function.Injective (adjoinMap f P Q hq) := by
  rw [injective_iff_map_eq_zero]
  intro x
  refine AdjoinRoot.induction_on x ?_
  intro u hu
  rw [adjoinMap_mk,AdjoinRoot.mk_eq_zero,←hq] at hu
  exact AdjoinRoot.mk_eq_zero.mpr ((Polynomial.map_dvd_map f hf hm).mp hu)

variable {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S) (a : R)
def mapCyclo : Cyclo R→+*Cyclo S := adjoinMap f _ _ (by simp [fifthCycloPoly])
def mapKummer : KummerRing a→+*KummerRing (f a) :=
  adjoinMap (mapCyclo f) _ _ (by simp [radicalPoly,mapCyclo,baseMap,adjoinMap])
def mapBinary : BinaryRing a→+*BinaryRing (f a) :=
  adjoinMap (mapKummer f a) _ _ (by simp [radicalPoly,mapKummer,mapCyclo,adjoinMap,zetaK,cycloMap,zeta])

theorem mapBinary_injective (hf : Function.Injective f) : Function.Injective (mapBinary f a) := by
  have h₁ : Function.Injective (mapCyclo f) := adjoinMap_injective _ hf _ cyclo_monic _ _
  have h₂ : Function.Injective (mapKummer f a) :=
    adjoinMap_injective _ h₁ _ (monic_X_pow_sub_C _ (by decide : 5≠0)) _ _
  exact adjoinMap_injective _ h₂ _ (monic_X_pow_sub_C _ (by decide : 2≠0)) _ _

#print axioms binary_complete
#print axioms mapBinary_injective
end
end BealCM.FiveFibre.IntegralTower
