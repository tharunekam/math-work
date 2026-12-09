import FiveHorizontalDenominators
import FiveValuativeExtension
import Mathlib.RingTheory.Finiteness.Basic

open Polynomial
namespace BealCM.FiveFibre.FormalPicard
noncomputable section

/-- Any ideal in the double cover containing a monic horizontal denominator
has quotient finite over the base ring. Explicitly the two power-basis
copies of R[X]/(P) span the quotient via 1 and the ordinate. -/
theorem horizontal_quotient_finite {R : Type*} [CommRing R] (F P : R[X]) (hm : P.Monic)
    (J : Ideal (IntegralTower.doubleCover F))
    (hj : algebraMap R[X] (IntegralTower.doubleCover F) P∈J) :
    Module.Finite R (IntegralTower.doubleCover F⧸J) := by
  let A := IntegralTower.doubleCover F
  let Q := A⧸J
  let U := AdjoinRoot P
  let j : R[X]→ₐ[R]Q := (Ideal.Quotient.mkₐ R J).comp (IsScalarTower.toAlgHom R R[X] A)
  have jP : j P=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hj
  have poly (f:R[X]) : f.eval₂ (algebraMap R Q) (j X)=j f := by
    induction f using Polynomial.induction_on' with
    | add f g hf hg => simp [hf,hg]
    | monomial n r =>
      rw [←C_mul_X_pow_eq_monomial]
      simp [j]
  let h : U→ₐ[R]Q := AdjoinRoot.liftAlgHom P (Algebra.ofId R Q) (j X) (by
    change P.eval₂ (algebraMap R Q) (j X)=0
    rw [poly,jP])
  have hmk (f:R[X]) : h (AdjoinRoot.mk P f)=j f := by
    change AdjoinRoot.liftAlgHom P _ _ _ (AdjoinRoot.mk P f)=_
    rw [AdjoinRoot.liftAlgHom_mk]
    exact poly f
  let y : A := ⟨0,1⟩
  let yq : Q := Ideal.Quotient.mk J y
  let L : U×U→ₗ[R]Q := h.toLinearMap.comp (LinearMap.fst R U U)+
    yq • (h.toLinearMap.comp (LinearMap.snd R U U))
  have sur : Function.Surjective L := by
    intro z
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨(AdjoinRoot.mk P v.re,AdjoinRoot.mk P v.im),?_⟩
    change h (AdjoinRoot.mk P v.re)+yq*h (AdjoinRoot.mk P v.im)=Ideal.Quotient.mk J v
    rw [hmk,hmk]
    change Ideal.Quotient.mk J (algebraMap R[X] A v.re)+
      Ideal.Quotient.mk J y*Ideal.Quotient.mk J (algebraMap R[X] A v.im)=_
    rw [←map_mul,←map_add]
    apply congrArg (Ideal.Quotient.mk J)
    ext <;> simp [y,QuadraticAlgebra.algebraMap_eq,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  haveI : Module.Finite R U := hm.finite_adjoinRoot
  exact Module.Finite.of_surjective L sur

/-- The n-th power of a point ideal contains the n-th power of its
monic linear horizontal coordinate; all of its finite-order section
conditions therefore satisfy Krull intersection over the DVR. -/
theorem section_jet_finite {R : Type*} [CommRing R] (F : R[X]) (u : R) (n : ℕ)
    (J : Ideal (IntegralTower.doubleCover F))
    (hx : algebraMap R[X] (IntegralTower.doubleCover F) (X-C u)∈J) :
    Module.Finite R (IntegralTower.doubleCover F⧸J^n) := by
  apply horizontal_quotient_finite F ((X-C u)^n) ((monic_X_sub_C u).pow n)
  rw [map_pow]
  exact Ideal.pow_mem_pow hx n


theorem multisection_jet_finite {R ι : Type*} [CommRing R] [Fintype ι]
    (F : R[X]) (u : ι→R) (J : ι→Ideal (IntegralTower.doubleCover F))
    (hx : ∀i,algebraMap R[X] (IntegralTower.doubleCover F) (X-C (u i))∈J i) :
    Module.Finite R (IntegralTower.doubleCover F⧸(∏i,J i)) := by
  classical
  let P := ∏i:ι, X-C (u i)
  have hm : P.Monic := monic_prod_X_sub_C u Finset.univ
  apply horizontal_quotient_finite F P hm
  simp only [P,map_prod]
  exact horizontal_denominator J _ hx

theorem horizontal_membership_from_all_thickenings {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I:Ideal R) (hj:I≤Ring.jacobson R) (F P:R[X]) (hm:P.Monic)
    (J:Ideal (IntegralTower.doubleCover F))
    (hor:algebraMap R[X] (IntegralTower.doubleCover F) P∈J)
    (v:IntegralTower.doubleCover F)
    (zero_at_each_level : ∀n,Ideal.Quotient.mk J v∈I^n • (⊤:Submodule R (IntegralTower.doubleCover F⧸J))) :
    v∈J := by
  haveI := horizontal_quotient_finite F P hm J hor
  exact Ideal.Quotient.eq_zero_iff_mem.mp (finite_conditions_closed I hj _ zero_at_each_level)

#print axioms multisection_jet_finite
#print axioms horizontal_membership_from_all_thickenings

#print axioms horizontal_quotient_finite
#print axioms section_jet_finite
end
end BealCM.FiveFibre.FormalPicard
