import W863CircleWeights
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic

/-! A real alternating form of top degree is unchanged when all inputs are
rotated by a unit complex scalar. A form above top degree is zero. Together
these facts annihilate every off-diagonal character in degree at least the
real dimension of a complex chart. -/
namespace W863TopWeight

open scoped BigOperators Matrix

noncomputable def planeMul (z : ℂ) : ℂ →ₗ[ℝ] ℂ :=
  (z • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).restrictScalars ℝ

theorem planeMul_det (z : ℂ) : (planeMul z).det = Complex.normSq z := by
  have matrix : (planeMul z).toMatrix Complex.basisOneI Complex.basisOneI =
      !![z.re, -z.im; z.im, z.re] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change Complex.basisOneI.repr (z * Complex.basisOneI j) i = _
    fin_cases i <;> fin_cases j <;>
      simp [Complex.coe_basisOneI_repr, Complex.coe_basisOneI, Complex.mul_re, Complex.mul_im]
  rw [← LinearMap.det_toMatrix Complex.basisOneI, matrix, Matrix.det_fin_two_of,
    Complex.normSq_apply]
  ring

noncomputable def rotation (h : ℕ) (z : ℂ) : (Fin h → ℂ) →ₗ[ℝ] (Fin h → ℂ) :=
  LinearMap.pi (fun i => (planeMul z).comp (LinearMap.proj i))

theorem rotation_apply (h : ℕ) (z : ℂ) (x : Fin h → ℂ) : rotation h z x = z • x := rfl

theorem rotation_det (h : ℕ) (z : ℂ) : (rotation h z).det = ‖z‖ ^ (2*h) := by
  rw [rotation, LinearMap.det_pi]
  simp only [planeMul_det, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Complex.normSq_eq_norm_sq, pow_mul]

theorem realDimension (h : ℕ) : Module.finrank ℝ (Fin h → ℂ) = 2*h := by
  simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, Nat.mul_comm]

private theorem real_preserved {U : Type*} [AddCommGroup U] [Module ℝ U] {j : ℕ}
    (B : Module.Basis (Fin j) ℝ U) (T : U →ₗ[ℝ] U) (det : T.det = 1)
    (L : U [⋀^Fin j]→ₗ[ℝ] ℝ) (v : Fin j → U) : L (T ∘ v) = L v := by
  have value (w : Fin j → U) : L w = L B * B.det w :=
    congrArg (fun f : U [⋀^Fin j]→ₗ[ℝ] ℝ => f w) (L.eq_smul_basis_det B)
  calc
    L (T ∘ v) = L B * B.det (T ∘ v) := value _
    _ = L B * B.det v := by rw [B.det_comp, det, one_mul]
    _ = L v := (value _).symm

theorem top_invariant {h : ℕ} (A : (Fin h → ℂ) [⋀^Fin (2*h)]→L[ℝ] ℂ)
    (z : ℂ) (hz : ‖z‖ = 1) (v : Fin (2*h) → (Fin h → ℂ)) :
    A (fun i => z • v i) = A v := by
  let B := Module.finBasisOfFinrankEq ℝ (Fin h → ℂ) (realDimension h)
  have det : (rotation h z).det = 1 := by rw [rotation_det, hz, one_pow]
  apply Complex.ext
  · exact real_preserved B (rotation h z) det
      (Complex.reCLM.toLinearMap.compAlternatingMap A.toAlternatingMap) v
  · exact real_preserved B (rotation h z) det
      (Complex.imCLM.toLinearMap.compAlternatingMap A.toAlternatingMap) v

theorem vanishes {h k a b : ℕ} (A : (Fin h → ℂ) [⋀^Fin (2*k)]→L[ℝ] ℂ)
    (dim : h ≤ k) (unequal : a ≠ b)
    (law : ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → (Fin h → ℂ),
      A (fun i => z • v i) = (z^a * (star z)^b) * A v) : A = 0 := by
  apply DFunLike.ext
  intro v
  change A v = 0
  by_cases same : h = k
  · subst h
    exact W863CircleWeights.fixed_zero unequal (A v)
      (fun z hz => (law z hz v).symm.trans (top_invariant A z hz v))
  · apply A.toAlternatingMap.map_linearDependent v
    intro independent
    have card := independent.fintype_card_le_finrank
    rw [Fintype.card_fin, realDimension] at card
    omega

end W863TopWeight
