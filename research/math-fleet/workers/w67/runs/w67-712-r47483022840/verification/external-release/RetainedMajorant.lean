import LeanFlagAlgebras.Core.Examples.FullSevenConverged.TetrahedronDifferential

namespace FlagAlgebras.Core.Tetrahedron.FullSevenConverged.W67
open FlagAlgebras.Core
open FlagAlgebras.Core.Tetrahedron.FullSevenConverged
open Classical

abbrev Class7 := FlagWithSize TetraFree emptyType 7

noncomputable def weight (φ : PositiveHom TetraFree emptyType) (H : Class7) : ℝ :=
  φ ⟦basisVector (⟨7,H⟩ : FinFlag TetraFree emptyType)⟧

noncomputable def coefficient (H : Class7) : ℝ :=
  ((columnValue (boundedRep H) : ℤ) : ℝ) / (columnDenom : ℝ)

theorem weight_nonneg (φ : PositiveHom TetraFree emptyType) (H : Class7) : 0 ≤ weight φ H :=
  positiveHom_basisVector_nonneg φ ⟨7,H⟩

theorem weight_sum (φ : PositiveHom TetraFree emptyType) : ∑ H : Class7, weight φ H = 1 :=
  sum_positiveHom_basisVector_eq_one φ 7 (by decide)

theorem slack_eq (H : Class7) : slack7 H = (certBound : ℝ)-coefficient H := by
  unfold slack7 certBound coefficient
  push_cast
  ring

/-- Keep the released certificate remainder in the stationary inequality. -/
theorem retain (φ : PositiveHom TetraFree emptyType) (hφ : IsDegreeStationary φ) :
    φ edgeElt + φ remainder7 ≤ (certBound : ℝ) := by
  have rep : (certBound : ℝ) • (1 : FlagAlgebra TetraFree emptyType) =
      edgeElt+(blockElt6+rootElt)+((3*tau7 : ℚ) : ℝ) • degreeStationarity+remainder7 :=
    isCertDecomp_pieces statElt6_eq
  have eval := congrArg (fun x => φ x) rep
  have hs : φ degreeStationarity = 0 := hφ
  simp only [PositiveHom.map_add,PositiveHom.map_smul,PositiveHom.map_one,mul_one,hs,mul_zero,add_zero] at eval
  have good := blockElt6_add_rootElt_nonneg' φ
  rw [sub_zero,PositiveHom.map_add] at good
  linarith only [good,eval]

theorem evaluated_remainder (φ : PositiveHom TetraFree emptyType) :
    φ remainder7 = (certBound : ℝ) - ∑ H : Class7, coefficient H*weight φ H := by
  change φ (∑ H : Class7, slack7 H • ⟦basisVector (⟨7,H⟩ : FinFlag TetraFree emptyType)⟧) = _
  rw [PositiveHom.map_sum]
  simp only [PositiveHom.map_smul,slack_eq]
  change (∑ H : Class7, ((certBound:ℝ)-coefficient H)*weight φ H) = _
  simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,weight_sum,mul_one]

/-- The actual released coefficients majorize the density at each stationary homomorphism. -/
theorem published_majorant (φ : PositiveHom TetraFree emptyType) (hφ : IsDegreeStationary φ) :
    φ edgeElt ≤ ∑ H : Class7, coefficient H*weight φ H := by
  have h := retain φ hφ
  rw [evaluated_remainder] at h
  linarith

#print axioms published_majorant
end FlagAlgebras.Core.Tetrahedron.FullSevenConverged.W67
