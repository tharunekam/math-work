import W863ComplexChartLocus
import Other.Oka.AlgebraicGeometry.ProjectiveSpace.BaseChange

/-! Comparison between the integral-base-change and complex-coefficient projective schemes. -/

open CategoryTheory Limits MvPolynomial TopologicalSpace

namespace AlgebraicGeometry.ComplexSchemeLocus

open ComplexProjectiveSpace ComplexChartLocus

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable abbrev ambient (n : ℕ) : Over (Spec (CommRingCat.of ℂ)) :=
  Over.mk (_root_.ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ)))

private noncomputable def coefficients : ULift ℤ →+* ℂ :=
  (Int.castRingHom ℂ).comp (ULift.ringEquiv (R := ℤ)).toRingHom

private noncomputable abbrev integralProjection (n : ℕ) :=
  pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
    (terminal.from (Proj (UniversalGrading n)))

/-- The coefficient base-change morphism from the donor's ambient scheme to complex Proj. -/
noncomputable def comparison (n : ℕ) : (ambient n).left ⟶ OkaProjectiveSpace n ℂ :=
  (ProjectiveSpace.isPullback_map (n := n) coefficients).lift (integralProjection n)
    (ambient n).hom (specULiftZIsTerminal.hom_ext _ _)

private theorem comparison_integral (n : ℕ) :
    comparison n ≫ ProjectiveSpace.map coefficients = integralProjection n :=
  (ProjectiveSpace.isPullback_map (n := n) coefficients).lift_fst _ _ _

private theorem comparison_base (n : ℕ) :
    comparison n ≫ ProjectiveSpace.toSpec n ℂ = (ambient n).hom :=
  (ProjectiveSpace.isPullback_map (n := n) coefficients).lift_snd _ _ _

private noncomputable def comparisonInverse (n : ℕ) :
    OkaProjectiveSpace n ℂ ⟶ (ambient n).left :=
  pullback.lift (ProjectiveSpace.toSpec n ℂ) (ProjectiveSpace.map coefficients)
    (Subsingleton.elim _ _)

private theorem inverse_integral (n : ℕ) :
    comparisonInverse n ≫ integralProjection n = ProjectiveSpace.map coefficients :=
  pullback.lift_snd _ _ _

private theorem inverse_base (n : ℕ) :
    comparisonInverse n ≫ (ambient n).hom = ProjectiveSpace.toSpec n ℂ :=
  pullback.lift_fst _ _ _

/-- These two projective spaces have inverse comparison morphisms as schemes. -/
set_option backward.isDefEq.respectTransparency.types false in
noncomputable def comparisonIso (n : ℕ) : (ambient n).left ≅ OkaProjectiveSpace n ℂ where
  hom := comparison n
  inv := comparisonInverse n
  hom_inv_id := by
    apply pullback.hom_ext
    · change (comparison n ≫ comparisonInverse n) ≫ (ambient n).hom =
        𝟙 (ambient n).left ≫ (ambient n).hom
      calc
        _ = comparison n ≫ (comparisonInverse n ≫ (ambient n).hom) := Category.assoc _ _ _
        _ = comparison n ≫ ProjectiveSpace.toSpec n ℂ :=
          congrArg (fun f => comparison n ≫ f) (inverse_base n)
        _ = (ambient n).hom := comparison_base n
        _ = _ := (Category.id_comp _).symm
    · change (comparison n ≫ comparisonInverse n) ≫ integralProjection n =
        𝟙 (ambient n).left ≫ integralProjection n
      have h₁ := Category.assoc (comparison n) (comparisonInverse n) (integralProjection n)
      have h₂ := congrArg (fun f => comparison n ≫ f) (inverse_integral n)
      have h₃ := comparison_integral n
      exact h₁.trans (h₂.trans (h₃.trans (Category.id_comp _).symm))
  inv_hom_id := by
    apply (ProjectiveSpace.isPullback_map (n := n) coefficients).hom_ext
    · change (comparisonInverse n ≫ comparison n) ≫ ProjectiveSpace.map coefficients =
        𝟙 (OkaProjectiveSpace n ℂ) ≫ ProjectiveSpace.map coefficients
      calc
        _ = comparisonInverse n ≫ (comparison n ≫ ProjectiveSpace.map coefficients) :=
          Category.assoc _ _ _
        _ = comparisonInverse n ≫ integralProjection n :=
          congrArg (fun f => comparisonInverse n ≫ f) (comparison_integral n)
        _ = ProjectiveSpace.map coefficients := inverse_integral n
        _ = _ := (Category.id_comp _).symm
    · change (comparisonInverse n ≫ comparison n) ≫ ProjectiveSpace.toSpec n ℂ =
        𝟙 (OkaProjectiveSpace n ℂ) ≫ ProjectiveSpace.toSpec n ℂ
      calc
        _ = comparisonInverse n ≫ (comparison n ≫ ProjectiveSpace.toSpec n ℂ) :=
          Category.assoc _ _ _
        _ = comparisonInverse n ≫ (ambient n).hom :=
          congrArg (fun f => comparisonInverse n ≫ f) (comparison_base n)
        _ = ProjectiveSpace.toSpec n ℂ := inverse_base n
        _ = _ := (Category.id_comp _).symm

private theorem chartEval_restrict {n : ℕ}
    (v : CoordinateSpace n) (i : Fin (n + 1)) (hi : v i ≠ 0) :
    (chartEval v i hi).comp (ProjectiveSpace.awayMapHom n coefficients i) =
      awayCoordinateEvaluation v i hi := by
  apply awayRingHom_ext i
  · intro a
    let inc := HomogeneousLocalization.fromZeroRingHom (UniversalGrading n)
      (Submonoid.powers (X i : UniversalRing n))
    exact DFunLike.congr_fun (degreeZero_ringHom_unique
      (((chartEval v i hi).comp (ProjectiveSpace.awayMapHom n coefficients i)).comp inc)
      ((awayCoordinateEvaluation v i hi).comp inc)) a
  · intro j
    change chartEval v i hi (ProjectiveSpace.awayMapHom n coefficients i
      (awayXDiv (ULift ℤ) i j)) = awayCoordinateEvaluation v i hi (chartCoordinate i j)
    rw [ProjectiveSpace.awayMapHom_awayXDiv, ProjectiveSpace.awayEval_awayXDiv (RingHom.id ℂ)]
    change v j / v i = awayCoordinateEvaluation v i hi
      (HomogeneousLocalization.Away.mk (UniversalGrading n)
        (isHomogeneous_X (ULift ℤ) i) 1 (X j) _)
    rw [awayCoordinateEvaluation_mk (hr := isHomogeneous_X (ULift ℤ) j),
      coordinateEvaluationHom_X, pow_one, div_eq_mul_inv]

set_option backward.isDefEq.respectTransparency.types false in
private theorem chartPoint_toBase {n : ℕ}
    (v : CoordinateSpace n) (i : Fin (n + 1)) (hi : v i ≠ 0) :
    chartPoint v i hi ≫ ProjectiveSpace.toSpec n ℂ = 𝟙 _ := by
  have constants : (chartEval v i hi).comp (awayXBase ℂ i) = RingHom.id ℂ :=
    RingHom.ext fun r => ProjectiveSpace.awayEval_awayXBase (RingHom.id ℂ) v i (by simpa using hi) r
  let hX : (X i : MvPolynomial (Fin (n + 1)) ℂ) ∈ Grading n 1 :=
    isHomogeneous_X ℂ i
  change (Spec.map (CommRingCat.ofHom (chartEval v i hi)) ≫
    Proj.awayι (Grading n) (X i) hX Nat.one_pos) ≫ ProjectiveSpace.toSpec n ℂ = 𝟙 _
  rw [Category.assoc, ProjectiveSpace.toSpec, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom ((chartEval v i hi).comp (awayXBase ℂ i))) = 𝟙 _
  rw [constants, CommRingCat.ofHom_id, Spec.map_id]

/-- A homogeneous vector is the same complex point in both models of projective space. -/
theorem vector_comp_comparison {n : ℕ} (v : CoordinateSpace n) (hv : v ≠ 0)
    (i : Fin (n + 1)) (hi : v i ≠ 0) :
    vectorToProjectiveSpace v hv ≫ comparison n = chartPoint v i hi := by
  apply (ProjectiveSpace.isPullback_map (n := n) coefficients).hom_ext
  · rw [Category.assoc, comparison_integral, vectorToProjectiveSpace_toProj,
      chartIntegralProj_eq_chartIntegralProjAt v hv i hi, chartPoint, Category.assoc,
      ProjectiveSpace.awayι_comp_map, ← Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, chartEval_restrict]; rfl
  · rw [Category.assoc, comparison_base, chartPoint_toBase]
    exact vectorToProjectiveSpace_toBase v hv

/-- The Zariski closed subset of the actual ambient scheme cut out by complex coefficients. -/
noncomputable def polynomialLocus {n : ℕ} (P : Set (MvPolynomial (Fin (n + 1)) ℂ)) :
    Closeds (ambient n).left :=
  ⟨(comparison n) ⁻¹' ProjectiveSpectrum.zeroLocus (Grading n) P,
    (ProjectiveSpectrum.isClosed_zeroLocus (Grading n) P).preimage (comparison n).continuous⟩

theorem vector_mem_polynomialLocus {n : ℕ} (v : CoordinateSpace n) (hv : v ≠ 0)
    (P : Set (MvPolynomial (Fin (n + 1)) ℂ)) (hP : ∀ f ∈ P, ∃ d, f.IsHomogeneous d) :
    (vectorToComplexPoint v hv).underlying ∈ polynomialLocus P ↔ ∀ f ∈ P, eval v f = 0 := by
  obtain ⟨i, hi⟩ := exists_coordinate_ne_zero v hv
  change (vectorToProjectiveSpace v hv ≫ comparison n) (IsLocalRing.closedPoint ℂ) ∈
    ProjectiveSpectrum.zeroLocus (Grading n) P ↔ _
  rw [vector_comp_comparison v hv i hi]
  exact chartPoint_mem_zeroLocus v i hi _ P hP

end AlgebraicGeometry.ComplexSchemeLocus
