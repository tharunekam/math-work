import FiveVerticalContent
import Mathlib.RingTheory.Localization.Integral

open Polynomial
namespace BealCM.FiveFibre.Normalization
noncomputable section

private theorem cleared_polynomial {R K:Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (P:K[X]) :
    ∃ (d:R) (U:R[X]),d≠0 ∧ U.map (algebraMap R K)=C (algebraMap R K d)*P := by
  let M:=nonZeroDivisors R
  obtain ⟨d,hd,he⟩ := IsLocalization.integerNormalization_spec M P
  refine ⟨d,IsLocalization.integerNormalization M P,mem_nonZeroDivisors_iff_ne_zero.mp hd,?_⟩
  rw [he]
  ext n
  simp only [coeff_smul,coeff_C_mul,Algebra.smul_def]

/-- Every actual nonzero generic coordinate A(x)+yB(x), including those
with fractional coefficients, has a primitive integral representative after
a single common scalar adjustment. No polynomial coefficient is discarded. -/
theorem primitive_generic_pair {R K:Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (π:R) (hπ:¬IsUnit π) (A B:K[X]) (h:A≠0 ∨ B≠0) :
    let f:=algebraMap R K
    let q:=Ideal.Quotient.mk (Ideal.span ({π}:Set R))
    ∃ (D d:R) (U V:R[X]),D≠0 ∧ d≠0 ∧ C (f D)*A=C (f d)*U.map f ∧
      C (f D)*B=C (f d)*V.map f ∧ (U.map q≠0 ∨ V.map q≠0) := by
  let f:=algebraMap R K
  obtain ⟨m,P,hm,hP⟩ := cleared_polynomial (R:=R) A
  obtain ⟨n,Q,hn,hQ⟩ := cleared_polynomial (R:=R) B
  let U₀:=C n*P
  let V₀:=C m*Q
  let D:=m*n
  have hD:D≠0 := mul_ne_zero hm hn
  have hc:C (f D)≠0 := C_ne_zero.mpr (by simpa only [map_zero] using (IsFractionRing.injective R K).ne hD)
  have eu:U₀.map f=C (f D)*A := by
    simp only [U₀,D,Polynomial.map_mul,map_C,map_mul,hP,C_mul]
    ring
  have ev:V₀.map f=C (f D)*B := by
    simp only [V₀,D,Polynomial.map_mul,map_C,map_mul,hQ,C_mul]
    ring
  have nonzero : U₀≠0 ∨ V₀≠0 := by
    rcases h with ha|hb
    · left; intro he; rw [he,Polynomial.map_zero] at eu; exact (mul_ne_zero hc ha) eu.symm
    · right; intro he; rw [he,Polynomial.map_zero] at ev; exact (mul_ne_zero hc hb) ev.symm
  obtain ⟨d,U,V,hd,hu,hv,primitive⟩ := common_vertical_content π hπ U₀ V₀ nonzero
  refine ⟨D,d,U,V,hD,hd,?_,?_,primitive⟩
  · rw [←eu,hu,Polynomial.map_mul,map_C]
  · rw [←ev,hv,Polynomial.map_mul,map_C]

/-- Two primitive pairs related by a fraction have associated numerator
and denominator. Thus every scalar ambiguity in their reduction is a unit,
which has trivial divisor in the special fibre. -/
theorem primitive_scalar_associated {R:Type*} [CommRing R] [IsDomain R] {ι:Type*}
    (U V:ι→R) (d e:R) (eq:∀i,d*U i=e*V i)
    (hu:∃i,IsUnit (U i)) (hv:∃i,IsUnit (V i)) : Associated d e := by
  obtain ⟨i,ui⟩ := hu
  obtain ⟨j,vj⟩ := hv
  apply dvd_dvd_iff_associated.mp
  constructor
  · exact (vj.dvd_mul_right).mp ⟨U j,(eq j).symm⟩
  · exact (ui.dvd_mul_right).mp ⟨V i,eq i⟩

#print axioms primitive_generic_pair
#print axioms primitive_scalar_associated
end
end BealCM.FiveFibre.Normalization
