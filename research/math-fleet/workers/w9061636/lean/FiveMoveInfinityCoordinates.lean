import FiveMoveInfinityPolynomial
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

open Polynomial
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section

/-- A nonintegral x-coordinate has an integral reciprocal and an
integral rescaled ordinate. Integrality of the ordinate follows from
its monic square equation, so no valuation normalization is needed. -/
theorem integral_inverse_coordinates {R K k:Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field k] (q:R→+*k) [IsLocalHom q]
    (P:R[X]) (deg:P.natDegree≤5) (x y:K) (point:y^2=(P.map (algebraMap R K)).eval x)
    (outside:¬IsLocalization.IsInteger R x) :
    ∃u t:R,algebraMap R K u=x⁻¹ ∧ algebraMap R K t=y*(x⁻¹)^3 ∧
      q u=0 ∧ q t=0 ∧ t^2=u*quinticLead P u := by
  let f:=algebraMap R K
  have hx:x≠0:=by intro e;apply outside;exact ⟨0,by simp [e]⟩
  obtain ⟨u,hu⟩:=(ValuationRing.isInteger_or_isInteger (R:=R) x).resolve_left outside
  have inv:x*f u=1:=by rw [hu,mul_inv_cancel₀ hx]
  have fu:f u≠0:=by rw [hu];exact inv_ne_zero hx
  have un:¬IsUnit u:=by
    rintro ⟨v,hv⟩
    apply outside
    refine ⟨(↑v⁻¹:R),?_⟩
    apply mul_right_cancel₀ fu
    rw [inv,←hv,←map_mul,Units.inv_mul,map_one]
  have zero:q u=0:=by
    by_contra hn
    exact un ((isUnit_map_iff q u).mp (isUnit_iff_ne_zero.mpr hn))
  have sq:(y*(f u)^3)^2=f (u*quinticLead P u):=by
    have h:=point_tail_relation (P.map f) (natDegree_map_le.trans deg) x y (f u) inv point
    simpa [quinticLead,coeff_map] using h
  obtain ⟨t,ht⟩:=IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R:=R) (K:=K)
    (x:=y*(f u)^3) (n:=2) (by decide) (by rw [sq];exact isIntegral_algebraMap)
  have eq:t^2=u*quinticLead P u:=by
    apply IsFractionRing.injective R K
    rw [map_pow,ht,sq]
  have zt:q t=0:=by
    have h:=congrArg q eq
    rw [map_pow,map_mul,zero,zero_mul] at h
    by_contra nonzero
    exact (pow_ne_zero 2 nonzero) h
  exact ⟨u,t,hu,by rw [ht,hu],zero,zt,eq⟩

#print axioms integral_inverse_coordinates
end
end BealCM.FiveFibre.GeometricOdd
