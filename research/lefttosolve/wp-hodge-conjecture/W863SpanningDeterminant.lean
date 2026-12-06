import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# A determinant for persistence of a finite-dimensional spanning certificate

The rows are finite. The family of polynomial columns can be infinite:
each right-inverse column is a finitely supported linear combination.
At the original parameter the determinant is one. At all parameters where
it stays nonzero, the evaluated columns still span the full coordinate space.
-/

namespace W863SpanningDeterminant

variable {K P I J : Type*} [Field K]

/-- Evaluate a family of polynomial columns and take their finite linear combinations. -/
noncomputable def specialize (columns : J → I → MvPolynomial P K) (x : P → K) :
    (J →₀ K) →ₗ[K] (I → K) :=
  Finsupp.linearCombination K (fun j i => MvPolynomial.eval x (columns j i))

/-- Columns obtained by applying a linear map to a proposed right inverse on a basis. -/
def valueMatrix {M : Type*} [AddCommGroup M] [Module K M]
    (φ : M →ₗ[K] (I → K)) (w : I → M) : Matrix I I K :=
  Matrix.of fun i j => φ (w j) i

/-- Each entry combines polynomial columns with the fixed finite coefficients
of one witness from the good parameter. -/
noncomputable def witnessMatrix (columns : J → I → MvPolynomial P K) (w : I → (J →₀ K)) :
    Matrix I I (MvPolynomial P K) :=
  Matrix.of fun i j => (w j).sum (fun a c => MvPolynomial.C c * columns a i)

variable [Fintype I] [DecidableEq I]

theorem eval_witnessMatrix (columns : J → I → MvPolynomial P K)
    (w : I → (J →₀ K)) (x : P → K) :
    (MvPolynomial.eval x).mapMatrix (witnessMatrix columns w) =
      valueMatrix (specialize columns x) w := by
  ext i j
  change MvPolynomial.eval x ((w j).sum fun a c => MvPolynomial.C c * columns a i) =
    specialize columns x (w j) i
  simp [specialize, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, smul_eq_mul]

/-- Determinant polynomial attached to the given finite combinations. -/
noncomputable def certificate (columns : J → I → MvPolynomial P K) (w : I → (J →₀ K)) :
    MvPolynomial P K :=
  (witnessMatrix columns w).det

theorem eval_certificate (columns : J → I → MvPolynomial P K) (w : I → (J →₀ K)) (x : P → K) :
    MvPolynomial.eval x (certificate columns w) = (valueMatrix (specialize columns x) w).det :=
  ((MvPolynomial.eval x).map_det (witnessMatrix columns w)).trans
    (congrArg Matrix.det (eval_witnessMatrix columns w x))

/-- Invertibility of a square matrix of elements of the image implies surjectivity. -/
theorem surjective_of_value_det {M : Type*} [AddCommGroup M] [Module K M]
    (φ : M →ₗ[K] (I → K)) (w : I → M) (hd : (valueMatrix φ w).det ≠ 0) :
    Function.Surjective φ := by
  let A := valueMatrix φ w
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hd
  have hr : LinearMap.range A.mulVecLin ≤ LinearMap.range φ := by
    rw [Matrix.range_mulVecLin, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨w j, rfl⟩
  intro v
  have hv : v ∈ LinearMap.range A.mulVecLin := by
    refine ⟨(A⁻¹).mulVec v, ?_⟩
    change A.mulVec ((A⁻¹).mulVec v) = v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hu, Matrix.one_mulVec]
  exact hr hv

/-- The explicit determinant equals one at the certified tuple, is nonzero as a polynomial,
and enforces spanning throughout its nonvanishing locus. -/
theorem certificate_spans (columns : J → I → MvPolynomial P K) (w : I → (J →₀ K))
    (good : P → K) (hgood : valueMatrix (specialize columns good) w = 1) :
    MvPolynomial.eval good (certificate columns w) = 1 ∧ certificate columns w ≠ 0 ∧
      ∀ x : P → K, MvPolynomial.eval x (certificate columns w) ≠ 0 →
        Function.Surjective (specialize columns x) := by
  have h1 : MvPolynomial.eval good (certificate columns w) = 1 := by
    rw [eval_certificate, hgood, Matrix.det_one]
  refine ⟨h1, ?_, ?_⟩
  · intro hzero
    rw [hzero, map_zero] at h1
    exact zero_ne_one h1
  · intro x hx
    apply surjective_of_value_det (specialize columns x) w
    rwa [← eval_certificate]

/-- A spanning family at one tuple admits a polynomial certificate without specifying a minor. -/
theorem exists_spanning_polynomial (columns : J → I → MvPolynomial P K)
    (good : P → K) (hgood : Function.Surjective (specialize columns good)) :
    ∃ p : MvPolynomial P K, MvPolynomial.eval good p = 1 ∧ p ≠ 0 ∧
      ∀ x : P → K, MvPolynomial.eval x p ≠ 0 → Function.Surjective (specialize columns x) := by
  let w : I → (J →₀ K) := fun j => Classical.choose (hgood ((1 : Matrix I I K).col j))
  refine ⟨certificate columns w, certificate_spans columns w good ?_⟩
  ext i j
  exact congrFun (Classical.choose_spec (hgood ((1 : Matrix I I K).col j))) i

end W863SpanningDeterminant
