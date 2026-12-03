import TensorGrowth

namespace MO387302

open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

/-- Left multiplication by the identity minus a real skew matrix expands every vector. -/
theorem skew_expands {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (ha : A.transpose = -A) (v : EuclideanSpace ℝ I) :
    ‖v‖ ≤ ‖toEuclideanCLM (𝕜 := ℝ) (1-A) v‖ := by
  have hx : ⟪v, toEuclideanCLM (𝕜 := ℝ) A v⟫ = 0 := by
    rw [inner_toEuclideanCLM]
    have he := congrArg (fun M : Matrix I I ℝ ↦ v.ofLp ⬝ᵥ M *ᵥ v.ofLp) ha
    simp only [mulVec_transpose, neg_mulVec, dotProduct_neg] at he
    rw [dotProduct_comm v.ofLp (v.ofLp ᵥ* A), ← dotProduct_mulVec] at he
    linarith
  rw [map_sub, map_one, _root_.sub_apply, one_apply_eq_self]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    rw [norm_sub_sq_real, hx]
    nlinarith [sq_nonneg ‖(toEuclideanCLM (𝕜 := ℝ) A) v‖]

theorem matrix_skew_mul_expands {I : Type*} [Fintype I] [DecidableEq I]
    (A H : Matrix I I ℝ) (ha : A.transpose = -A) : ‖H‖ ≤ ‖(1-A)*H‖ := by
  rw [cstar_norm_def H]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  apply (skew_expands A ha (toEuclideanCLM (𝕜 := ℝ) H v)).trans
  have he := (toEuclideanCLM (𝕜 := ℝ) ((1-A)*H)).le_opNorm v
  change ‖toEuclideanCLM (𝕜 := ℝ) ((1-A)*H) v‖ ≤ ‖(1-A)*H‖ * ‖v‖ at he
  rw [map_mul, mul_apply_eq_comp] at he
  exact he

/-- The quotient of the two coupled lower factors has norm at least that of the symmetric
form before triangular whitening. -/
theorem distortion_lower {n : ℕ} (B G T A : Matrix (Fin n) (Fin n) ℝ)
    (ht : IsUnit T) (hw : T*G*T.transpose=1) (hminus : 1-A=T*B*T.transpose)
    (ha : A.transpose=-A) : ‖G‖ ≤ ‖T*B*T⁻¹‖ := by
  have ht' := (isUnit_iff_isUnit_det _).mp ht
  have hi : T⁻¹*T = 1 := T.nonsing_inv_mul ht'
  have hit : T.transpose*T⁻¹.transpose=1 := by
    rw [← transpose_mul, hi, transpose_one]
  have hG : G = T⁻¹*T⁻¹.transpose := calc
    G = (T⁻¹*T)*G*(T.transpose*T⁻¹.transpose) := by rw [hi, hit, one_mul, mul_one]
    _ = T⁻¹*(T*G*T.transpose)*T⁻¹.transpose := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hw, mul_one]
  have hq : (1-A)*(T⁻¹.transpose*T⁻¹) = T*B*T⁻¹ := by
    rw [hminus, ← Matrix.mul_assoc, Matrix.mul_assoc (T*B), hit, mul_one]
  have hnorm : ‖T⁻¹*T⁻¹.transpose‖ = ‖T⁻¹.transpose*T⁻¹‖ := by
    let D := T⁻¹
    have h := l2_opNorm_conjTranspose_mul_self D.transpose
    have h' := l2_opNorm_conjTranspose_mul_self D
    have hT : ‖D.transpose‖ = ‖D‖ := l2_opNorm_conjTranspose D
    simp only [conjTranspose_eq_transpose_of_trivial, transpose_transpose, hT] at h h'
    exact h.trans h'.symm
  rw [hG, hnorm, ← hq]
  exact matrix_skew_mul_expands A _ ha

end MO387302
