import BSDResearch.RegisteredPeriodIndex

open scoped Classical
open WeierstrassCurve
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture

namespace BSDResearch

variable {K : Type*} [Field K] [NumberField K] (E : Affine K)

/-- A splitting extension may be given as an independently presented finite extension with
an embedding into the registered algebraic closure. Its degree is unchanged on passing
to its image intermediate field. -/
theorem degree_mem_shaSplittingDegrees_of_embedded_extension (c : locallyTrivialCocycles E)
    {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L] (j : L →ₐ[K] AlgebraicClosure K)
    (h : ∃ P : Affine.Point (E⁄(AlgebraicClosure K)), ∀ σ : Field.absoluteGaloisGroup K,
      (∀ x : L, σ (j x) = j x) → c.val σ = pointAction E σ P - P) :
    Module.finrank K L ∈ shaSplittingDegrees E (Quot.mk _ c) := by
  let F := j.fieldRange
  let hf : FiniteDimensional K F := j.equivFieldRange.toLinearEquiv.finiteDimensional
  obtain ⟨P, hP⟩ := h
  refine ⟨F, hf, j.equivFieldRange.toLinearEquiv.finrank_eq, c, rfl, P, ?_⟩
  intro σ hσ
  apply hP σ
  intro x
  exact (F.mem_fixingSubgroup_iff σ).mp hσ (j x) ⟨x, rfl⟩

/-- The class index, hence the period, divides the degree of every finite splitting
extension presented with an embedding. The extension need not be normal. -/
theorem shaSplittingIndex_dvd_embedded_extension (c : locallyTrivialCocycles E)
    {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L] (j : L →ₐ[K] AlgebraicClosure K)
    (h : ∃ P : Affine.Point (E⁄(AlgebraicClosure K)), ∀ σ : Field.absoluteGaloisGroup K,
      (∀ x : L, σ (j x) = j x) → c.val σ = pointAction E σ P - P) :
    shaSplittingIndex E (Quot.mk _ c) ∣ Module.finrank K L :=
  shaSplittingIndex_dvd E _ (degree_mem_shaSplittingDegrees_of_embedded_extension E c j h)

end BSDResearch

#print axioms BSDResearch.degree_mem_shaSplittingDegrees_of_embedded_extension
#print axioms BSDResearch.shaSplittingIndex_dvd_embedded_extension
