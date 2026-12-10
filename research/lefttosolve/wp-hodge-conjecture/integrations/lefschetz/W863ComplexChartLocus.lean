/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
The basic-open calculation adapts their integral calculation in
ComplexPoint.ProjectiveHausdorff to the complex polynomial ring.
-/
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import Other.Oka.AlgebraicGeometry.ProjectiveSpace.AwayEval

/-! A projective zero locus with arbitrary complex homogeneous equations in a coordinate chart. -/

open CategoryTheory MvPolynomial

namespace AlgebraicGeometry.ComplexChartLocus

open ComplexProjectiveSpace

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev Grading (n : ℕ) := homogeneousSubmodule (Fin (n + 1)) ℂ

noncomputable abbrev chartEval {n : ℕ} (v : CoordinateSpace n) (i : Fin (n + 1))
    (hi : v i ≠ 0) : HomogeneousLocalization.Away (Grading n) (X i) →+* ℂ :=
  ProjectiveSpace.awayEval (φ := RingHom.id ℂ) v (X i) (by simpa using hi)

/-- The scheme point over a nonzero coordinate, evaluated with complex coefficients. -/
noncomputable def chartPoint {n : ℕ} (v : CoordinateSpace n) (i : Fin (n + 1))
    (hi : v i ≠ 0) : Spec (CommRingCat.of ℂ) ⟶ OkaProjectiveSpace n ℂ :=
  Spec.map (CommRingCat.ofHom (chartEval v i hi)) ≫
    Proj.awayι (Grading n) (X i) (isHomogeneous_X ℂ i) Nat.one_pos

theorem chartEval_mk {n : ℕ} (v : CoordinateSpace n) (i : Fin (n + 1)) (hi : v i ≠ 0)
    (d : ℕ) (f : MvPolynomial (Fin (n + 1)) ℂ) (hf : f ∈ Grading n d) :
    chartEval v i hi (HomogeneousLocalization.Away.mk (Grading n)
        (isHomogeneous_X ℂ i) d f (by simpa using hf)) =
      eval v f * (v i)⁻¹ ^ d := by
  have hunit : IsUnit ((eval₂Hom (RingHom.id ℂ) v) (X i)) :=
    isUnit_iff_ne_zero.mpr (by simpa using hi)
  change Localization.awayLift (eval₂Hom (RingHom.id ℂ) v) (X i) hunit
    (Localization.mk f ⟨X i ^ d, ⟨d, rfl⟩⟩) = _
  rw [Localization.awayLift_mk (eval₂Hom (RingHom.id ℂ) v) (X i) f (v i)⁻¹]
  simpa using mul_inv_cancel₀ hi

theorem chartPoint_preimage_basicOpen {n d : ℕ}
    (v : CoordinateSpace n) (i : Fin (n + 1)) (hi : v i ≠ 0)
    (f : MvPolynomial (Fin (n + 1)) ℂ) (hd : 0 < d) (hf : f ∈ Grading n d) :
    chartPoint v i hi ⁻¹ᵁ Proj.basicOpen (Grading n) f =
      if eval v f = 0 then ⊥ else ⊤ := by
  unfold chartPoint
  rw [Scheme.Hom.comp_preimage, show Proj.awayι (Grading n) (X i)
      (isHomogeneous_X ℂ i) Nat.one_pos ⁻¹ᵁ Proj.basicOpen (Grading n) f =
      PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.isLocalizationElem
        (isHomogeneous_X ℂ i) hf) from
    Proj.awayι_preimage_basicOpen (𝒜 := Grading n) (f := X i) (g := f)
      (m := 1) (m' := d) (isHomogeneous_X ℂ i) Nat.one_pos hf hd]
  rw [SpecMap_preimage_basicOpen, show HomogeneousLocalization.Away.isLocalizationElem
      (isHomogeneous_X ℂ i) hf =
      HomogeneousLocalization.Away.mk (Grading n) (isHomogeneous_X ℂ i) d f
        (by simpa using hf) by
    apply HomogeneousLocalization.val_injective
    simp [HomogeneousLocalization.Away.isLocalizationElem]]
  simp only [CommRingCat.hom_ofHom]
  rw [chartEval_mk v i hi d f hf]
  split_ifs with h
  · rw [h, zero_mul, PrimeSpectrum.basicOpen_zero]
    rfl
  · apply top_unique
    intro x _
    change eval v f * (v i)⁻¹ ^ d ∉ x.asIdeal
    rw [Subsingleton.elim x (⊥ : PrimeSpectrum ℂ)]
    simpa using mul_ne_zero h (pow_ne_zero d (inv_ne_zero hi))

/-- A fraction computation on a nonzero coordinate detects every homogeneous polynomial,
including homogeneous constants. -/
theorem mem_point_iff {n d : ℕ} (v : CoordinateSpace n) (i : Fin (n + 1))
    (hi : v i ≠ 0) (x : Spec (CommRingCat.of ℂ)) (f : MvPolynomial (Fin (n + 1)) ℂ)
    (hf : f ∈ Grading n d) :
    f ∈ (chartPoint v i hi x).asHomogeneousIdeal ↔ eval v f = 0 := by
  have pos {m : ℕ} (p : MvPolynomial (Fin (n + 1)) ℂ) (hm : 0 < m)
      (hp : p ∈ Grading n m) :
      p ∈ (chartPoint v i hi x).asHomogeneousIdeal ↔ eval v p = 0 := by
    rw [← not_iff_not, ← Proj.mem_basicOpen]
    change x ∈ chartPoint v i hi ⁻¹ᵁ Proj.basicOpen (Grading n) p ↔ _
    rw [chartPoint_preimage_basicOpen v i hi p hm hp]
    split_ifs with h <;> simp [h]
  have hX : X i ∉ (chartPoint v i hi x).asHomogeneousIdeal := by
    rw [pos (X i) Nat.one_pos (isHomogeneous_X ℂ i), eval_X]
    exact hi
  have prod : f * X i ∈ (chartPoint v i hi x).asHomogeneousIdeal ↔
      f ∈ (chartPoint v i hi x).asHomogeneousIdeal :=
    ⟨fun h => ((chartPoint v i hi x).isPrime.mem_or_mem h).resolve_right hX,
      fun h => Ideal.mul_mem_right _ _ h⟩
  rw [← prod, pos (f * X i) (Nat.zero_lt_succ d)
    (SetLike.mul_mem_graded hf (isHomogeneous_X ℂ i))]
  simp [hi]

theorem chartPoint_mem_zeroLocus {n : ℕ} (v : CoordinateSpace n) (i : Fin (n + 1))
    (hi : v i ≠ 0) (x : Spec (CommRingCat.of ℂ))
    (P : Set (MvPolynomial (Fin (n + 1)) ℂ))
    (hP : ∀ f ∈ P, ∃ d, f.IsHomogeneous d) :
    chartPoint v i hi x ∈ ProjectiveSpectrum.zeroLocus (Grading n) P ↔
      ∀ f ∈ P, eval v f = 0 := by
  change (∀ ⦃f⦄, f ∈ P → f ∈ (chartPoint v i hi x).asHomogeneousIdeal) ↔ _
  constructor
  · intro h f hf
    obtain ⟨d, hd⟩ := hP f hf
    exact (mem_point_iff v i hi x f hd).mp (h hf)
  · intro h f hf
    obtain ⟨d, hd⟩ := hP f hf
    exact (mem_point_iff v i hi x f hd).mpr (h f hf)

end AlgebraicGeometry.ComplexChartLocus
