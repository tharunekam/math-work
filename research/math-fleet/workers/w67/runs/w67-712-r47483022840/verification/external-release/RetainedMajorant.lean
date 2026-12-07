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

/-- Edge, disjoint-edge-pair and one-common-vertex densities on the same seven-point classes. -/
noncomputable def edge7 (H : Class7) : ℝ := (subflagDensity edgeFin.2 H : ℚ)
noncomputable def disjoint7 (H : Class7) : ℝ :=
  (subflagPairDensity (edgeGraph.toFlag edgeGraph_mem) (edgeGraph.toFlag edgeGraph_mem) H : ℚ)
noncomputable def oneVertex7 (H : Class7) : ℝ :=
  ∑ F : FlagWithSize TetraFree emptyType 5, degGamma5 F * ((subflagDensity F H : ℚ) : ℝ)

theorem edge_mean (φ : PositiveHom TetraFree emptyType) :
    φ edgeElt = ∑ H : Class7, edge7 H * weight φ H := by
  rw [edgeElt_eq_basis,basisVector_quot_eq_sum edgeFin 7 (by decide),PositiveHom.map_sum]
  simp only [PositiveHom.map_smul,edge7,weight]

theorem disjoint_mean (φ : PositiveHom TetraFree emptyType) :
    (φ edgeElt)^2 = ∑ H : Class7, disjoint7 H * weight φ H := by
  have expr : edgeElt * edgeElt =
      ∑ H : Class7, disjoint7 H • ⟦basisVector (⟨7,H⟩ : FinFlag TetraFree emptyType)⟧ := by
    rw [edgeElt_eq_basis,basisVector_quot_mul_eq_flagMulWithSize_quot edgeFin edgeFin 7 (by decide)]
    change ⟦∑ H : Class7, disjoint7 H • basisVector (⟨7,H⟩ : FinFlag TetraFree emptyType)⟧ = _
    rw [sum_quot]
    exact Finset.sum_congr rfl fun H _ => smul_quot _ _
  rw [pow_two,← PositiveHom.map_mul,expr,PositiveHom.map_sum]
  simp only [PositiveHom.map_smul,weight]

theorem common_mean (φ : PositiveHom TetraFree emptyType) (hs : IsDegreeStationary φ) :
    (φ edgeElt)^2 = ∑ H : Class7, oneVertex7 H * weight φ H := by
  have stationary : φ degreeStationarity = 0 := hs
  rw [degreeStationarity_eq,PositiveHom.map_sub,PositiveHom.map_mul] at stationary
  have eq : (φ edgeElt)^2 = φ (downward (degreeFlag * degreeFlag)) := by
    rw [pow_two]
    exact sub_eq_zero.mp stationary
  have expand : downward (degreeFlag * degreeFlag) =
      ∑ F : FlagWithSize TetraFree emptyType 5, degGamma5 F •
        (⟦basisVector (⟨5,F⟩ : FinFlag TetraFree emptyType)⟧ : FlagAlgebra TetraFree emptyType) :=
    downward_degree_sq
  have lift (F : FlagWithSize TetraFree emptyType 5) :
      φ ⟦basisVector (⟨5,F⟩ : FinFlag TetraFree emptyType)⟧ =
        ∑ H : Class7, ((subflagDensity F H : ℚ) : ℝ) * weight φ H := by
    rw [basisVector_quot_eq_sum (⟨5,F⟩ : FinFlag TetraFree emptyType) 7 (by decide),PositiveHom.map_sum]
    simp only [PositiveHom.map_smul,weight]
  rw [eq,expand,PositiveHom.map_sum]
  simp only [PositiveHom.map_smul,lift,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro H _
  simp only [oneVertex7,Finset.sum_mul,mul_assoc]

#print axioms published_majorant
#print axioms edge_mean
#print axioms disjoint_mean
#print axioms common_mean
end FlagAlgebras.Core.Tetrahedron.FullSevenConverged.W67
