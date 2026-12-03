import Whitening
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order

namespace MO387302

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

private theorem realStar {ι : Type*} (X : Matrix ι ι ℝ) : star X = X.transpose := rfl

theorem norm_transp {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℝ) :
    ‖X.transpose‖ = ‖X‖ := by rw [← realStar, norm_star]

theorem norm_of_gram_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (X : Matrix ι ι ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hg : X.transpose * X ≤ a^2 • 1) : ‖X‖ ≤ a := by
  rw [← l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ ha
  intro x
  let f := WithLp.ofLp x
  have quad := (Matrix.le_iff.mp hg).dotProduct_mulVec_nonneg f
  have ht : f ⬝ᵥ ((X.transpose*X)*ᵥ f) = (X*ᵥ f) ⬝ᵥ (X*ᵥ f) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hstar : star f = f := by ext; rfl
  rw [hstar,sub_mulVec,dotProduct_sub,ht,smul_mulVec,one_mulVec,dotProduct_smul,
    smul_eq_mul] at quad
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ha (norm_nonneg _))).mp
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ofLp_toEuclideanCLM]
  simpa only [dotProduct, Real.norm_eq_abs,sq_abs, ← sq, sub_nonneg, f] using quad

theorem congr_mono {ι : Type*} [Fintype ι] (X : Matrix ι ι ℝ)
    {A B : Matrix ι ι ℝ} (h : A ≤ B) :
    X*A*X.transpose ≤ X*B*X.transpose := by
  rw [Matrix.le_iff, ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact (Matrix.le_iff.mp h).mul_mul_conjTranspose_same X

theorem whiten_small_skew {n : ℕ} [NeZero n] {H K : Matrix (Fin n) (Fin n) ℝ}
    (hH : (63/64 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ H)
    (hK : ‖K‖ ≤ 1/32) :
    H.PosDef ∧ ∃ S : Matrix (Fin n) (Fin n) ℝ,
      IsUnit S ∧ S*H*S.transpose = 1 ∧ ‖S*K*S.transpose‖ ≤ 1/31 := by
  have hp : ((63/64 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
    PosDef.one.smul (by norm_num)
  have hpd := hp.add_posSemidef (Matrix.le_iff.mp hH)
  rw [add_sub_cancel] at hpd
  obtain ⟨S, _, hu, hw⟩ := exists_lower_whitening hpd
  refine ⟨hpd,S,hu,hw,?_⟩
  have hs := congr_mono S hH
  rw [hw,Matrix.mul_smul,mul_one,Matrix.smul_mul,← realStar] at hs
  have hs' : S*star S ≤ (64/63 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have h := ((Matrix.le_iff.mp hs).smul (by norm_num : (0:ℝ) ≤ 64/63)).nonneg
    rw [smul_sub,smul_smul] at h
    norm_num at h
    exact h
  have hh := norm_of_gram_bound S.transpose (Real.sqrt (64/63)) (Real.sqrt_nonneg _) (by
    rw [transpose_transpose,Real.sq_sqrt (by norm_num)]
    exact hs')
  rw [norm_transp] at hh
  have hn := sq_le_sq₀ (norm_nonneg S) (Real.sqrt_nonneg _) |>.mpr hh
  rw [Real.sq_sqrt (by norm_num)] at hn
  calc
    ‖S*K*S.transpose‖ ≤ ‖S*K‖ * ‖S.transpose‖ := norm_mul_le _ _
    _ ≤ (‖S‖ * ‖K‖) * ‖S‖ := by
      rw [norm_transp]
      exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (‖S‖ * (1/32)) * ‖S‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK (norm_nonneg _)) (norm_nonneg _)
    _ ≤ 1/31 := by nlinarith

end MO387302
