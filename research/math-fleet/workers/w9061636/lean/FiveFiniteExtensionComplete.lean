import FiveCompleteDomainLocal
import FiveCompleteFiniteOrder
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

namespace BealCM.FiveFibre.Normalization
noncomputable section

/-- A finite domain over a complete noetherian local ring is local.
Finite-dimensionality makes the closed algebra Artinian, and lifting
idempotents rules out multiple local factors. -/
theorem finite_complete_domain_local {R C:Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [CommRing C] [IsDomain C] [Algebra R C] [Module.Finite R C]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] : IsLocalRing C := by
  let m:=IsLocalRing.maximalIdeal R
  let J:=m.map (algebraMap R C)
  have:IsAdicComplete m C:=complete_finite_module m
  have:IsAdicComplete J C:=(IsAdicComplete.map_algebraMap_iff (I:=m) (S:=C) (M:=C)).2 inferInstance
  let:Field (R⧸m):=Ideal.Quotient.field m
  have:Module.Finite (R⧸m) (C⧸J):=Module.Finite.of_restrictScalars_finite R (R⧸m) (C⧸J)
  have:IsArtinianRing (C⧸J):=IsArtinianRing.of_finite (R⧸m) (C⧸J)
  exact complete_domain_local J

/-- Every finite faithful Dedekind extension of a complete DVR is again
a complete DVR. Completeness is transferred from the old maximal ideal
to its positive power of the new maximal ideal. -/
theorem finite_complete_dvr {R C:Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing C] [IsDedekindDomain C] [Algebra R C] [FaithfulSMul R C] [Module.Finite R C]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] :
    ∃dvr:IsDiscreteValuationRing C, letI:=dvr
      IsAdicComplete (IsLocalRing.maximalIdeal C) C := by
  let m:=IsLocalRing.maximalIdeal R
  let J:=m.map (algebraMap R C)
  have:IsAdicComplete m C:=complete_finite_module m
  have:IsAdicComplete J C:=(IsAdicComplete.map_algebraMap_iff (I:=m) (S:=C) (M:=C)).2 inferInstance
  have:IsLocalRing C:=finite_complete_domain_local (R:=R)
  have nz:J≠⊥:=(Ideal.map_eq_bot_iff_of_injective
    (FaithfulSMul.algebraMap_injective R C)).not.mpr
      (IsLocalRing.isField_iff_maximalIdeal_eq.not.mp (IsDiscreteValuationRing.not_isField R))
  have proper:J≠⊤:=by
    have hj:=IsAdicComplete.le_jacobson_bot J (R:=C)
    intro top
    exact bot_ne_top (Ideal.jacobson_eq_top_iff.mp (top_le_iff.mp (top ▸ hj)))
  have nf:¬IsField C:=IsLocalRing.isField_iff_maximalIdeal_eq.not.mpr (by
    intro eq
    apply nz
    apply le_antisymm _ bot_le
    rw [←eq]
    exact IsLocalRing.le_maximalIdeal proper)
  have : IsDiscreteValuationRing C :=
    ((IsDiscreteValuationRing.TFAE C nf).out 2 0).mp
      (inferInstance : IsDedekindDomain C)
  obtain ⟨n,hn⟩:=exists_maximalIdeal_pow_eq_of_principal C
    (inferInstance:(IsLocalRing.maximalIdeal C).IsPrincipal) J nz
  have pos:0<n:=by
    by_contra! h
    have n0:n=0:=by omega
    rw [n0,pow_zero,Ideal.one_eq_top] at hn
    exact proper hn
  have:IsAdicComplete ((IsLocalRing.maximalIdeal C)^n) C:=by rw [←hn];infer_instance
  exact ⟨inferInstance,complete_of_power (IsLocalRing.maximalIdeal C) n pos⟩

/-- The required coefficient ring exists for every finite separable
extension of the fraction field of a complete DVR. It is the concrete
integral closure and has that extension as its actual fraction field. -/
theorem finite_extension_complete_order (R K L:Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] :
    let C:=integralClosure R L
    ∃dvr:IsDiscreteValuationRing C, letI:=dvr
      IsFractionRing C L ∧ IsAdicComplete (IsLocalRing.maximalIdeal C) C ∧ Module.Finite R C := by
  let C:=integralClosure R L
  have : Module.IsTorsionFree R L := Module.IsTorsionFree.trans_faithfulSMul R K L
  have:Module.Finite R C:=IsIntegralClosure.finite R K L C
  have:IsDedekindDomain C:=integralClosure.isDedekindDomain R K L
  have:IsFractionRing C L:=IsIntegralClosure.isFractionRing_of_finite_extension R K L C
  have:Module.IsTorsionFree R C:=IsIntegralClosure.isTorsionFree R L
  obtain ⟨dvr,complete⟩:=finite_complete_dvr (R:=R) (C:=C)
  exact ⟨dvr,inferInstance,complete,inferInstance⟩

#print axioms finite_complete_domain_local
#print axioms finite_complete_dvr
#print axioms finite_extension_complete_order
end
end BealCM.FiveFibre.Normalization
