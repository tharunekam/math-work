import FiveSmoothDivisorDegree

open Polynomial
namespace BealCM.FiveFibre.ProjectiveCorrespondence
open IntegralTower GeometricOdd
noncomputable section

/-- Equality of principal polynomial ideals in the quadratic
coordinate algebra preserves their polynomial degrees. -/
theorem polynomial_principal_degree
    {k : Type*} [Field k] (P U V : k[X])
    (nonzeroU : U ≠ 0) (nonzeroV : V ≠ 0)
    (same : Ideal.span {algebraMap k[X] (doubleCover P) U} =
      Ideal.span {algebraMap k[X] (doubleCover P) V}) :
    U.natDegree = V.natDegree := by
  have reflect {F G : k[X]}
      (divides : algebraMap k[X] (doubleCover P) F ∣
        algebraMap k[X] (doubleCover P) G) : F ∣ G := by
    obtain ⟨a, relation⟩ := divides
    exact ⟨a.re, by simpa [QuadraticAlgebra.re_mul] using
      congrArg QuadraticAlgebra.re relation⟩
  have forward : U ∣ V := by
    apply reflect
    apply Ideal.mem_span_singleton.mp
    rw [same]
    exact Ideal.subset_span rfl
  have backward : V ∣ U := by
    apply reflect
    apply Ideal.mem_span_singleton.mp
    rw [← same]
    exact Ideal.subset_span rfl
  exact le_antisymm (natDegree_le_of_dvd forward nonzeroV)
    (natDegree_le_of_dvd backward nonzeroU)

/-- Smooth point-pair multiplication computes the actual polynomial
norm of any finite point divisor. -/
theorem point_product_norm_polynomial
    {k : Type*} [Field k] (P : k[X])
    (smooth : ∀ u v : k, v ^ 2 = P.eval u →
      P.derivative.eval u ≠ 0 ∨ 2 * v ≠ 0)
    {ι : Type*} (s : Finset ι) (u v : ι → k)
    (points : ∀ i, (v i) ^ 2 = P.eval (u i)) :
    ∃ H : k[X], H.Monic ∧ H.natDegree = s.card ∧
      affineConjugateNorm P (∏ i ∈ s, pointIdeal P (u i) (v i)) =
        Ideal.span {algebraMap k[X] (doubleCover P) H} := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, monic_one, by simp, by simp⟩
  | @insert i s absent ih =>
      obtain ⟨H, monic, degree, norm⟩ := ih
      refine ⟨(X - C (u i)) * H, (monic_X_sub_C _).mul monic, ?_, ?_⟩
      · rw [natDegree_mul (monic_X_sub_C _).ne_zero monic.ne_zero,
          natDegree_X_sub_C, degree, Finset.card_insert_of_notMem absent]
        omega
      · rw [Finset.prod_insert absent, map_mul, norm]
        change (pointIdeal P (u i) (v i) *
          (pointIdeal P (u i) (v i)).map (starRingEnd (doubleCover P))) *
          Ideal.span {algebraMap k[X] (doubleCover P) H} = _
        rw [smooth_point_conjugate_pair P (u i) (v i) (points i)
            (smooth _ _ (points i)),
          Ideal.span_singleton_mul_span_singleton, map_mul]

/-- A nonzero principal point divisor has degree equal to the number
of its geometric points, counted with the displayed multiplicities. -/
theorem principal_point_product_norm_degree
    {k : Type*} [Field k] (P : k[X]) [IsDomain (doubleCover P)]
    (smooth : ∀ u v : k, v ^ 2 = P.eval u →
      P.derivative.eval u ≠ 0 ∨ 2 * v ≠ 0)
    {ι : Type*} [Fintype ι] (u v : ι → k)
    (points : ∀ i, (v i) ^ 2 = P.eval (u i))
    (a : doubleCover P) (nonzero : a ≠ 0)
    (principal : (∏ i, pointIdeal P (u i) (v i)) = Ideal.span {a}) :
    (QuadraticAlgebra.norm a).natDegree = Fintype.card ι := by
  obtain ⟨H, monic, degree, norm⟩ := point_product_norm_polynomial P smooth
    Finset.univ u v points
  rw [principal] at norm
  have actual :
      affineConjugateNorm P (Ideal.span {a}) =
        Ideal.span {algebraMap k[X] (doubleCover P) (QuadraticAlgebra.norm a)} := by
    change Ideal.span {a} * (Ideal.span {a}).map (starRingEnd (doubleCover P)) = _
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_mul_span_singleton,
      QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    rfl
  have norm_nonzero : QuadraticAlgebra.norm a ≠ 0 :=
    nonZeroDivisors.ne_zero (QuadraticAlgebra.norm_mem_nonZeroDivisors_iff.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mpr nonzero))
  exact (polynomial_principal_degree P _ H norm_nonzero monic.ne_zero
    (actual.symm.trans norm)).trans (by simpa using degree)

#print axioms polynomial_principal_degree
#print axioms point_product_norm_polynomial
#print axioms principal_point_product_norm_degree

end
end BealCM.FiveFibre.ProjectiveCorrespondence
