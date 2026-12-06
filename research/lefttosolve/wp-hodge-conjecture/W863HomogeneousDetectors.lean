import W863ConeLines
import W863ConeVertex
import W863LinearSections

/-! A base-point-free family of k+1 positive-degree homogeneous forms on
a complex projective algebraic set yields k+1 linear detecting forms.
The height bound is applied in the coordinate ring of the cone. A missed
nonzero point would supply a smaller prime containing every selected row. -/

namespace W863HomogeneousDetectors

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1
open W863Macaulay W863LinearPlanes W863ConeLines
open scoped BigOperators

variable {n k : ℕ}

noncomputable def rows (n : ℕ) : Coordinates n →ₗ[ℂ] Poly n :=
  ∑ i : Fin (n+1), (LinearMap.proj i : Coordinates n →ₗ[ℂ] ℂ).smulRight (MvPolynomial.X i)

theorem rows_apply (v : Coordinates n) : rows n v = linearForm v := by
  simp only [rows, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    MvPolynomial.smul_eq_C_mul, linearForm]

noncomputable def quotientRows (I : Ideal (Poly n)) : Coordinates n →ₗ[ℂ] (Poly n ⧸ I) :=
  (Ideal.Quotient.mkₐ ℂ I).toLinearMap.comp (rows n)

theorem quotientRows_apply (I : Ideal (Poly n)) (v : Coordinates n) :
    quotientRows I v = Ideal.Quotient.mk I (linearForm v) := by
  change Ideal.Quotient.mk I (rows n v) = _
  rw [rows_apply]

theorem span_rows (I : Ideal (Poly n)) :
    Ideal.span (Set.range (quotientRows I)) = W863ConeVertex.vertex I := by
  classical
  rw [W863ConeVertex.vertex_eq_span]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨v,rfl⟩
    rw [quotientRows_apply, linearForm, map_sum]
    apply Ideal.sum_mem
    intro i _
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i,rfl⟩)
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply Ideal.subset_span
    refine ⟨Pi.single i 1, ?_⟩
    simp [quotientRows_apply, linearForm, Pi.single_apply, apply_ite]

private theorem vanishing_at {P : Set (Poly n)} {Y : Set (HSpace n)}
    (hom : ∀ f ∈ P, ∃ d, f.IsHomogeneous d)
    (locus : ∀ x, x ∈ Y ↔ ∃ z : Coordinates n, z ≠ 0 ∧ projPt z = x ∧
      ∀ f ∈ P, MvPolynomial.eval z f = 0)
    {z : Coordinates n} (hz : z ≠ 0) (hy : projPt z ∈ Y) :
    ∀ f ∈ P, MvPolynomial.eval z f = 0 := by
  obtain ⟨w, hw, eqn, zero⟩ := (locus _).mp hy
  obtain ⟨a, _, scale⟩ := (projPt_eq_iff hz hw).mp eqn.symm
  have same : z = a • w := funext scale
  intro f hf
  obtain ⟨d, hd⟩ := hom f hf
  rw [same, W863SegreClosed.eval_smul hd, zero f hf, mul_zero]

/-- The polynomial detecting family may have different degrees. It suffices
that each vanishes at the vertex, so in particular positive homogeneous
degrees suffice. -/
theorem smallSupport_of_detectors {Y : Set (HSpace n)} (alg : ProjAlg n Y)
    (Q : Fin (k+1) → Poly n) (originQ : ∀ i, MvPolynomial.eval 0 (Q i) = 0)
    (detect : ∀ z : Coordinates n, z ≠ 0 → projPt z ∈ Y → ∃ i, MvPolynomial.eval z (Q i) ≠ 0) :
    SmallSupport n k Y := by
  classical
  refine ⟨alg, ?_⟩
  by_cases nonempty : Y.Nonempty
  · obtain ⟨P,hom,locus⟩ := alg
    let I := Ideal.span P
    obtain ⟨x,hx⟩ := nonempty
    obtain ⟨z0,_,_,atPoint⟩ := (locus x).mp hx
    have origin : ∀ f ∈ I, MvPolynomial.eval 0 f = 0 := by
      intro f hf
      have value : restrictLine z0 f = 0 := span_on_line P hom z0 atPoint hf
      simpa only [zero_smul, value, Polynomial.eval_zero] using (eval_line z0 0 f).symm
    have cuts (z : Coordinates n) (pzero : ∀ f ∈ I, MvPolynomial.eval z f = 0)
        (qzero : ∀ i, MvPolynomial.eval z (Q i) = 0) : z = 0 := by
      by_contra nz
      have hy := (locus (projPt z)).mpr ⟨z,nz,rfl, fun f hf => pzero f (Ideal.subset_span hf)⟩
      obtain ⟨i,hi⟩ := detect z nz hy
      exact hi (qzero i)
    let m := W863ConeVertex.vertex I
    obtain ⟨v, sections⟩ := W863LinearSections.exists_sections (quotientRows I) m
      (W863ConeVertex.vertex_prime I origin) (span_rows I) (k+1)
      (W863ConeVertex.height_le I Q origin originQ cuts)
    refine ⟨v, ?_⟩
    intro z nz hy
    have along : I ≤ RingHom.ker (restrictLine z) :=
      span_on_line P hom z (vanishing_at hom locus nz hy)
    let p := linePrime I z along
    have below : p < m := linePrime_lt I z nz along m (W863ConeVertex.vertex_mk_mem_iff I origin)
    obtain ⟨i, hi⟩ := sections p (linePrime_isPrime I z along) below
    refine ⟨i, fun h => hi ?_⟩
    rw [quotientRows_apply]
    exact row_mem_linePrime I z along (v i) h
  · exact ⟨0, fun z _ hz => (nonempty ⟨projPt z,hz⟩).elim⟩

theorem smallSupport_of_homogeneous {Y : Set (HSpace n)} (alg : ProjAlg n Y)
    (Q : Fin (k+1) → Poly n) (hQ : ∀ i, ∃ d : ℕ, (Q i).IsHomogeneous (d+1))
    (detect : ∀ z : Coordinates n, z ≠ 0 → projPt z ∈ Y → ∃ i, MvPolynomial.eval z (Q i) ≠ 0) :
    SmallSupport n k Y := by
  apply smallSupport_of_detectors alg Q _ detect
  intro i
  obtain ⟨d, hd⟩ := hQ i
  simpa using W863SegreClosed.eval_smul hd (0 : ℂ) (0 : Coordinates n)

end W863HomogeneousDetectors
