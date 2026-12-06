import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic.Ring

/-! Homogeneous coordinates on the complex points of scheme-theoretic projective space.
The coordinate map and its affine chart formulas are those of the HodgeConjecture library. -/

open CategoryTheory Topology

namespace AlgebraicGeometry.ComplexProjectiveSpace

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Two nonzero vectors determine the same complex scheme point exactly when they span
the same complex line. -/
theorem vectorToComplexPoint_eq_iff {n : ℕ} (v w : CoordinateSpace n)
    (hv : v ≠ 0) (hw : w ≠ 0) :
    vectorToComplexPoint v hv = vectorToComplexPoint w hw ↔
      ∃ c : ℂ, c ≠ 0 ∧ c • w = v := by
  constructor
  · intro h
    have leftEq : vectorToProjectiveSpace v hv = vectorToProjectiveSpace w hw :=
      congrArg (fun z : ComplexPoint (Over.mk
        (ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ)))) => z.left) h
    have projEq : chartIntegralProj v hv = chartIntegralProj w hw := by
      rw [← vectorToProjectiveSpace_toProj v hv, ← vectorToProjectiveSpace_toProj w hw, leftEq]
    obtain ⟨i, hi⟩ := exists_coordinate_ne_zero v hv
    have cut (a : CoordinateSpace n) (ha : a ≠ 0) :
        chartIntegralProj a ha ⁻¹ᵁ Proj.basicOpen (UniversalGrading n) (MvPolynomial.X i) =
          if a i = 0 then ⊥ else ⊤ := by
      rw [chartIntegralProj_preimage_basicOpen a ha _ zero_lt_one
        (MvPolynomial.isHomogeneous_X (ULift ℤ) i), coordinateEvaluationHom_X]
    have wi : w i ≠ 0 := by
      intro hz
      have topbot : (⊤ : (Spec (CommRingCat.of ℂ)).Opens) = ⊥ := calc
        ⊤ = chartIntegralProj v hv ⁻¹ᵁ
            Proj.basicOpen (UniversalGrading n) (MvPolynomial.X i) := by rw [cut, if_neg hi]
        _ = chartIntegralProj w hw ⁻¹ᵁ
            Proj.basicOpen (UniversalGrading n) (MvPolynomial.X i) := by rw [projEq]
        _ = ⊥ := by rw [cut, if_pos hz]
      have hempty : IsLocalRing.closedPoint ℂ ∈ (⊥ : (Spec (CommRingCat.of ℂ)).Opens) := by
        rw [← topbot]
        trivial
      exact hempty
    let u := Proj.awayι (UniversalGrading n) (MvPolynomial.X i)
      (MvPolynomial.isHomogeneous_X (ULift ℤ) i) zero_lt_one
    letI : IsOpenImmersion u := Proj.instIsOpenImmersionAwayι (UniversalGrading n)
      (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X (ULift ℤ) i) zero_lt_one
    have chartEq : Spec.map (CommRingCat.ofHom (awayCoordinateEvaluation v i hi)) ≫ u =
        Spec.map (CommRingCat.ofHom (awayCoordinateEvaluation w i wi)) ≫ u := by
      change chartIntegralProjAt v i hi = chartIntegralProjAt w i wi
      calc
        chartIntegralProjAt v i hi = chartIntegralProj v hv :=
          (chartIntegralProj_eq_chartIntegralProjAt v hv i hi).symm
        _ = chartIntegralProj w hw := projEq
        _ = chartIntegralProjAt w i wi := chartIntegralProj_eq_chartIntegralProjAt w hw i wi
    have ringEq : CommRingCat.ofHom (awayCoordinateEvaluation v i hi) =
        CommRingCat.ofHom (awayCoordinateEvaluation w i wi) :=
      Spec.map_injective ((cancel_mono u).1 chartEq)
    have ratio (j : Fin (n + 1)) : v j / v i = w j / w i := by
      have evalRatio (a : CoordinateSpace n) (ha : a i ≠ 0) :
          awayCoordinateEvaluation a i ha (chartCoordinate i j) = a j / a i := by
        unfold chartCoordinate
        rw [awayCoordinateEvaluation_mk (hr := MvPolynomial.isHomogeneous_X (ULift ℤ) j),
          coordinateEvaluationHom_X, pow_one, div_eq_mul_inv]
      have atCoord := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom ringEq)
        (chartCoordinate i j)
      exact (evalRatio v hi).symm.trans (atCoord.trans (evalRatio w wi))
    refine ⟨v i / w i, div_ne_zero hi wi, ?_⟩
    funext j
    change v i / w i * w j = v j
    calc
      v i / w i * w j = (w j / w i) * v i := by ring
      _ = (v j / v i) * v i := by rw [ratio j]
      _ = v j := div_mul_cancel₀ _ hi
  · rintro ⟨c, hc, rfl⟩
    exact vectorToComplexPoint_smul w hw c hc

theorem injective_projectivizationToComplexPoint {n : ℕ} :
    Function.Injective (projectivizationToComplexPoint (n := n)) := by
  intro p q
  induction p using Projectivization.ind with | h v hv => ?_
  induction q using Projectivization.ind with | h w hw => ?_
  intro eq
  obtain ⟨c, _, h⟩ := (vectorToComplexPoint_eq_iff v w hv hw).mp eq
  exact (Projectivization.mk_eq_mk_iff' ℂ v w hv hw).mpr ⟨c, h⟩

/-- The usual quotient topology on lines agrees with the analytic topology on the
complex points of projective space. -/
noncomputable def projectivizationHomeomorphComplexPoint (n : ℕ) :
    Projectivization ℂ (CoordinateSpace n) ≃ₜ
      ComplexPoint (Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ)))) :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨injective_projectivizationToComplexPoint,
      surjective_projectivizationToComplexPoint⟩)
    continuous_projectivizationToComplexPoint

@[simp] theorem projectivizationHomeomorphComplexPoint_mk {n : ℕ}
    (v : CoordinateSpace n) (hv : v ≠ 0) :
    projectivizationHomeomorphComplexPoint n (Projectivization.mk ℂ v hv) =
      vectorToComplexPoint v hv := rfl

end AlgebraicGeometry.ComplexProjectiveSpace
