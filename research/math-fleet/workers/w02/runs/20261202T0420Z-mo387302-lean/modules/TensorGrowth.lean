import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

namespace MO387302

open Matrix WithLp
open scoped Matrix.Norms.L2Operator Kronecker BigOperators

theorem exists_growth_index (C : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧
      C * Real.log (2 * (2:ℝ) ^ (3*k^2)) <
        (87/200:ℝ) * (1 + (k:ℝ)/64)^3 - 6/25 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (100000000 * (|C| + 1))
  have hc := abs_nonneg C
  have hk1 : 1 ≤ k := by
    by_contra! h
    have : k = 0 := by omega
    subst k
    norm_num at hk
    linarith
  refine ⟨k, hk1, ?_⟩
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk1
  have h2 : (1:ℝ) ≤ (k:ℝ)^2 := by nlinarith [sq_nonneg ((k:ℝ)-1)]
  have hp := mul_lt_mul_of_pos_right hk (show 0 < (k:ℝ)^2 by positivity)
  have ht : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have ht' : Real.log 2 ≤ 1 := by
    convert Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num) using 1
    norm_num
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast
  have hb : C * ((1 + 3*(k:ℝ)^2) * Real.log 2) ≤ |C| * (1 + 3*(k:ℝ)^2) := calc
    _ ≤ |C| * ((1 + 3*(k:ℝ)^2) * Real.log 2) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) ht') hc
  nlinarith [mul_nonneg hc (sub_nonneg.mpr h2)]

private theorem euclidean_sq (I : Type*) [Fintype I] (f : I → ℝ) :
    ‖(toLp 2 f : EuclideanSpace ℝ I)‖ ^ 2 = ∑ i, (f i) ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]

theorem mulVec_sq_bound {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (f : I → ℝ) :
    ∑ i, ((A *ᵥ f) i)^2 ≤ ‖A‖^2 * ∑ i, (f i)^2 := by
  have h := (toEuclideanCLM (𝕜 := ℝ) A).le_opNorm (toLp 2 f)
  rw [toEuclideanCLM_toLp] at h
  have h2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 h
  simpa only [mul_pow, euclidean_sq, Matrix.cstar_norm_def] using h2

private theorem norm_le_of_sq_bound {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ f : I → ℝ, ∑ i, ((A *ᵥ f) i)^2 ≤ r^2 * ∑ i, (f i)^2) : ‖A‖ ≤ r := by
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro x
  change ‖(toLp 2 (A *ᵥ ofLp x) : EuclideanSpace ℝ I)‖ ≤ r * ‖x‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).1
  rw [mul_pow, euclidean_sq, ← toLp_ofLp 2 x, euclidean_sq]
  exact h _

theorem norm_kronecker_one_le {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (A : Matrix I I ℝ) :
    ‖A ⊗ₖ (1 : Matrix J J ℝ)‖ ≤ ‖A‖ := by
  apply norm_le_of_sq_bound _ _ (norm_nonneg _)
  intro x
  have hs (i : I) (j : J) :
      ((A ⊗ₖ (1 : Matrix J J ℝ)) *ᵥ x) (i,j) = (A *ᵥ fun k ↦ x (k,j)) i := by
    simp [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, one_apply,
      mul_ite, ite_mul]
  simp only [Fintype.sum_prod_type, hs]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun (i:I) (j:J) ↦ (x (i,j))^2),
    Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ mulVec_sq_bound A _

theorem norm_one_kronecker_le {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (B : Matrix J J ℝ) :
    ‖(1 : Matrix I I ℝ) ⊗ₖ B‖ ≤ ‖B‖ := by
  apply norm_le_of_sq_bound _ _ (norm_nonneg _)
  intro x
  have hs (i : I) (j : J) :
      (((1 : Matrix I I ℝ) ⊗ₖ B) *ᵥ x) (i,j) = (B *ᵥ fun k ↦ x (i,k)) j := by
    simp [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, one_apply,
      ite_mul, Finset.sum_ite_irrel]
  simp only [Fintype.sum_prod_type, hs, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by
    simpa only [Finset.mul_sum] using mulVec_sq_bound B (fun j ↦ x (i,j))

theorem norm_kronecker_le {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (A : Matrix I I ℝ) (B : Matrix J J ℝ) :
    ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  have he : A ⊗ₖ B = (A ⊗ₖ (1 : Matrix J J ℝ)) * ((1 : Matrix I I ℝ) ⊗ₖ B) := by
    simpa using mul_kronecker_mul A (1 : Matrix I I ℝ) (1 : Matrix J J ℝ) B
  rw [he]
  exact (norm_mul_le _ _).trans <| mul_le_mul (norm_kronecker_one_le A)
    (norm_one_kronecker_le B) (norm_nonneg _) (norm_nonneg _)


theorem norm_kronecker_sub_one_le {I J : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype J] [DecidableEq J] [Nonempty J]
    (A : Matrix I I ℝ) (B : Matrix J J ℝ) {a b : ℝ} (hA : ‖A-1‖ ≤ a) (hB : ‖B-1‖ ≤ b) :
    ‖A ⊗ₖ B - 1‖ ≤ (1+a)*(1+b)-1 := by
  have he : A ⊗ₖ B - 1 = (A-1) ⊗ₖ B + (1 : Matrix I I ℝ) ⊗ₖ (B-1) := by
    ext i j
    simp [kroneckerMap_apply, one_apply, Prod.ext_iff]
    split_ifs <;> simp_all <;> ring
  have hbn : ‖B‖ ≤ 1+b := calc
    ‖B‖ = ‖1+(B-1)‖ := by rw [add_sub_cancel]
    _ ≤ ‖(1 : Matrix J J ℝ)‖+‖B-1‖ := norm_add_le _ _
    _ ≤ _ := by simpa using hB
  rw [he]
  calc
    _ ≤ ‖(A-1) ⊗ₖ B‖ + ‖(1:Matrix I I ℝ) ⊗ₖ (B-1)‖ := norm_add_le _ _
    _ ≤ ‖A-1‖*‖B‖+‖B-1‖ :=
      add_le_add (norm_kronecker_le _ _) (norm_one_kronecker_le _)
    _ ≤ a*(1+b)+b := add_le_add
      (mul_le_mul hA hbn (norm_nonneg _) ((norm_nonneg _).trans hA)) hB
    _ = _ := by ring

theorem tensor_cube_close_to_one {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : Matrix I I ℝ) (h : ‖A-1‖ ≤ 1/31) :
    ‖(A ⊗ₖ A) ⊗ₖ A - 1‖ ≤ 2977/29791 := by
  have hi := norm_kronecker_sub_one_le (A ⊗ₖ A) A (norm_kronecker_sub_one_le A A h h) h
  norm_num at hi ⊢
  exact hi

theorem transpose_kronecker_real {I J : Type*}
    (A : Matrix I I ℝ) (B : Matrix J J ℝ) :
    (A ⊗ₖ B).transpose = A.transpose ⊗ₖ B.transpose := rfl

theorem kronecker_congruence {I J : Type*} [Fintype I] [Fintype J]
    (A S : Matrix I I ℝ) (B T : Matrix J J ℝ) :
    (S ⊗ₖ T)*(A ⊗ₖ B)*(S ⊗ₖ T).transpose =
      (S*A*S.transpose) ⊗ₖ (T*B*T.transpose) := by
  rw [transpose_kronecker_real, ← mul_kronecker_mul, ← mul_kronecker_mul]

theorem normalized_tensor_cube {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (C S : Matrix I I ℝ) (h : ‖S*C*S.transpose-1‖ ≤ 1/31) :
    let R := (S ⊗ₖ S) ⊗ₖ S
    let B := (C ⊗ₖ C) ⊗ₖ C
    ‖R * B * R.transpose - 1‖ ≤ 2977/29791 := by
  dsimp only
  rw [kronecker_congruence, kronecker_congruence]
  exact tensor_cube_close_to_one _ h

/-- A product matrix acting on a decomposable vector acts separately on each factor. -/
theorem tensor_mulVec {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I I ℝ) (B : Matrix J J ℝ) (x : I → ℝ) (y : J → ℝ)
    (i : I) (j : J) :
    ((A ⊗ₖ B) *ᵥ (fun ij ↦ x ij.1 * y ij.2)) (i,j) = (A *ᵥ x) i * (B *ᵥ y) j := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- The quadratic value of a Kronecker product on a decomposable vector factors. -/
theorem tensor_dot_mulVec {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I I ℝ) (B : Matrix J J ℝ) (x : I → ℝ) (y : J → ℝ) :
    let z : I × J → ℝ := fun ij ↦ x ij.1 * y ij.2
    z ⬝ᵥ (A ⊗ₖ B) *ᵥ z = (x ⬝ᵥ A *ᵥ x) * (y ⬝ᵥ B *ᵥ y) := by
  dsimp only
  simp only [dotProduct, Fintype.sum_prod_type, tensor_mulVec]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Symmetric and alternating parts, with the Euclidean transpose convention. -/
noncomputable def symM {I : Type*} (B : Matrix I I ℝ) := (1/2:ℝ) • (B+B.transpose)
noncomputable def skewM {I : Type*} (B : Matrix I I ℝ) := (1/2:ℝ) • (B-B.transpose)

theorem symM_congr {I : Type*} [Fintype I] (R B : Matrix I I ℝ) :
    symM (R*B*R.transpose) = R * symM B * R.transpose := by
  simp only [symM, transpose_mul, transpose_transpose, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

theorem skewM_congr {I : Type*} [Fintype I] (R B : Matrix I I ℝ) :
    skewM (R*B*R.transpose) = R * skewM B * R.transpose := by
  simp only [skewM, transpose_mul, transpose_transpose, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

theorem norm_symM_skewM_le {I : Type*} [Fintype I] [DecidableEq I] (B : Matrix I I ℝ) :
    ‖symM B‖ ≤ ‖B‖ ∧ ‖skewM B‖ ≤ ‖B‖ := by
  have hT : ‖B.transpose‖ = ‖B‖ := l2_opNorm_conjTranspose B
  have hp := norm_add_le B B.transpose
  have hm := norm_sub_le B B.transpose
  rw [hT] at hp hm
  simp only [symM, skewM, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  constructor <;> linarith

theorem parts_sub_one {I : Type*} [DecidableEq I] (B : Matrix I I ℝ) :
    symM (B-1) = symM B - 1 ∧ skewM (B-1) = skewM B := by
  constructor <;> simp only [symM, skewM, transpose_sub, transpose_one] <;> module

theorem quadratic_le_norm {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (x : I → ℝ) : |x ⬝ᵥ A *ᵥ x| ≤ ‖A‖ * (x ⬝ᵥ x) := by
  let v : EuclideanSpace ℝ I := toLp 2 x
  let f := toEuclideanCLM (𝕜 := ℝ) A
  have hi := abs_real_inner_le_norm v (f v)
  have hh := f.le_opNorm v
  have hd : ‖v‖^2 = x ⬝ᵥ x := by
    simpa only [v, dotProduct, pow_two] using euclidean_sq I x
  change |x ⬝ᵥ A *ᵥ x| ≤ ‖f‖ * (x ⬝ᵥ x)
  calc
    _ ≤ ‖v‖ * ‖f v‖ := by simpa only [f, inner_toEuclideanCLM] using hi
    _ ≤ ‖v‖ * (‖f‖*‖v‖) := mul_le_mul_of_nonneg_left hh (norm_nonneg _)
    _ = _ := by rw [← hd]; ring

theorem quadratic_symM {I : Type*} [Fintype I] (B : Matrix I I ℝ) (x : I → ℝ) :
    x ⬝ᵥ (symM B) *ᵥ x = x ⬝ᵥ B *ᵥ x := by
  simp only [symM, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul,
    mulVec_transpose]
  have h : x ⬝ᵥ (x ᵥ* B) = x ⬝ᵥ B *ᵥ x := by rw [dotProduct_mulVec, dotProduct_comm]
  rw [h]
  ring

theorem symM_posDef_of_close {I : Type*} [Fintype I] [DecidableEq I] (B : Matrix I I ℝ)
    (h : ‖B-1‖ < 1) : (symM B).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · change (symM B).conjTranspose = symM B
    simp [symM, conjTranspose_eq_transpose_of_trivial, add_comm]
  · intro x hx
    simp only [star_trivial, quadratic_symM]
    have hb := quadratic_le_norm (B-1) x
    rw [sub_mulVec, one_mulVec, dotProduct_sub] at hb
    have hp : 0 < x ⬝ᵥ x := by simpa using (dotProduct_self_star_pos_iff (v := x)).2 hx
    have hlt := mul_lt_mul_of_pos_right h hp
    have hlow := neg_le_of_abs_le hb
    linarith

theorem whitening_skew_bound {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (B Z : Matrix I I ℝ) (h : ‖B-1‖ ≤ 1/8) (hw : Z * symM B * Z.transpose = 1) :
    ‖Z * skewM B * Z.transpose‖ < 1/2 := by
  have hs := norm_symM_skewM_le (B-1)
  rw [(parts_sub_one B).1,(parts_sub_one B).2] at hs
  have ht : ‖Z.transpose‖ = ‖Z‖ := l2_opNorm_conjTranspose Z
  have hnorm (Q : Matrix I I ℝ) : ‖Z*Q*Z.transpose‖ ≤ ‖Z‖^2 * ‖Q‖ := by
    calc
      _ ≤ (‖Z‖*‖Q‖)*‖Z.transpose‖ := (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = _ := by rw [ht]; ring
  have hz : ‖Z*Z.transpose‖ = ‖Z‖^2 := by
    have hh := l2_opNorm_conjTranspose_mul_self Z.transpose
    simpa [conjTranspose_eq_transpose_of_trivial, ht, pow_two] using hh
  have he : Z*Z.transpose = (1 : Matrix I I ℝ) - Z*(symM B-1)*Z.transpose := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hw, Matrix.mul_one]
    abel
  have hzn : ‖Z‖^2 ≤ 1 + ‖Z‖^2 * (1/8:ℝ) := calc
    _ = ‖Z*Z.transpose‖ := hz.symm
    _ ≤ ‖(1 : Matrix I I ℝ)‖+‖Z*(symM B-1)*Z.transpose‖ := by
      rw [he]; exact norm_sub_le _ _
    _ ≤ _ := by simpa using add_le_add_left ((hnorm _).trans
      (mul_le_mul_of_nonneg_left (hs.1.trans h) (sq_nonneg _))) 1
  have hsk := (hnorm (skewM B)).trans
    (mul_le_mul_of_nonneg_left (hs.2.trans h) (sq_nonneg _))
  linarith


theorem norm_submatrix_equiv_le {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (e : J ≃ I) (A : Matrix I I ℝ) : ‖A.submatrix e e‖ ≤ ‖A‖ := by
  apply norm_le_of_sq_bound _ _ (norm_nonneg _)
  intro f
  have h := mulVec_sq_bound A (f ∘ e.symm)
  rw [submatrix_mulVec_equiv]
  simp only [Function.comp_apply] at h ⊢
  rw [e.sum_comp (fun i ↦ ((A *ᵥ (f ∘ e.symm)) i)^2)]
  rw [e.symm.sum_comp (fun j ↦ (f j)^2)] at h
  exact h

theorem norm_submatrix_equiv_eq {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (e : J ≃ I) (A : Matrix I I ℝ) : ‖A.submatrix e e‖ = ‖A‖ := by
  apply le_antisymm (norm_submatrix_equiv_le e A)
  simpa using norm_submatrix_equiv_le e.symm (A.submatrix e e)

theorem symM_posDef_of_congruence_close {I : Type*} [Fintype I] [DecidableEq I]
    (B R : Matrix I I ℝ) (hR : IsUnit R) (h : ‖R*B*R.transpose-1‖ < 1) :
    (symM B).PosDef := by
  have he := symM_posDef_of_close _ h
  rw [symM_congr] at he
  have hi := (isUnit_nonsing_inv_iff.mpr hR)
  have hp := he.mul_mul_conjTranspose_same
    (vecMul_injective_of_isUnit hi)
  have hU := (isUnit_iff_isUnit_det _).mp hR
  have hr : R.transpose * R⁻¹.transpose = 1 := by
    rw [← Matrix.transpose_mul, R.nonsing_inv_mul hU, Matrix.transpose_one]
  rw [conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    R.nonsing_inv_mul hU, Matrix.one_mul, Matrix.mul_assoc, hr, Matrix.mul_one] at hp
  exact hp

theorem skew_bound_of_congruence_close {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (B R T : Matrix I I ℝ) (hR : IsUnit R) (h : ‖R*B*R.transpose-1‖ ≤ 1/8)
    (hT : T*symM B*T.transpose = 1) : ‖T*skewM B*T.transpose‖ < 1/2 := by
  have hi : T*R⁻¹*R = T := nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).mp hR)
  have he (A : Matrix I I ℝ) :
      T*R⁻¹*(R*A*R.transpose)*(T*R⁻¹).transpose = T*A*T.transpose := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hi, Matrix.mul_assoc (T*A),
      ← Matrix.transpose_mul, hi]
  have hw : T*R⁻¹*symM (R*B*R.transpose)*(T*R⁻¹).transpose = 1 := by
    rw [symM_congr, he, hT]
  have hh := whitening_skew_bound (R*B*R.transpose) (T*R⁻¹) h hw
  rwa [skewM_congr, he] at hh

theorem cubic_rayleigh_bound {I : Type*} [Fintype I] [DecidableEq I]
    (C : Matrix I I ℝ) (x : I → ℝ) (hx : x ≠ 0) (v : ℝ) (hv : 0 ≤ v)
    (hq : v*(x ⬝ᵥ x) ≤ x ⬝ᵥ C *ᵥ x) :
    v^3 ≤ ‖symM ((C ⊗ₖ C) ⊗ₖ C)‖ := by
  let y : I×I → ℝ := fun ij ↦ x ij.1*x ij.2
  let z : (I×I)×I → ℝ := fun ij ↦ y ij.1*x ij.2
  have hq3 (A : Matrix I I ℝ) : z ⬝ᵥ ((A ⊗ₖ A) ⊗ₖ A) *ᵥ z = (x ⬝ᵥ A *ᵥ x)^3 := by
    rw [show z ⬝ᵥ ((A ⊗ₖ A) ⊗ₖ A) *ᵥ z = (y ⬝ᵥ (A ⊗ₖ A) *ᵥ y)*(x ⬝ᵥ A *ᵥ x) from
      tensor_dot_mulVec _ _ _ _, show y ⬝ᵥ (A ⊗ₖ A) *ᵥ y = (x ⬝ᵥ A *ᵥ x)*(x ⬝ᵥ A *ᵥ x)
        from tensor_dot_mulVec _ _ _ _]
    ring
  have hself : z ⬝ᵥ z = (x ⬝ᵥ x)^3 := by simpa using hq3 1
  have hp : 0 < x ⬝ᵥ x := by simpa using (dotProduct_self_star_pos_iff (v := x)).2 hx
  have hnorm := quadratic_le_norm (symM ((C ⊗ₖ C) ⊗ₖ C)) z
  rw [quadratic_symM, hq3, hself] at hnorm
  have hpos := mul_nonneg hv hp.le
  have hcube := pow_le_pow_left₀ hpos hq 3
  rw [mul_pow] at hcube
  exact le_of_mul_le_mul_right (hcube.trans ((le_abs_self _).trans hnorm)) (pow_pos hp 3)


theorem matrix_eq_symM_add_skewM {I : Type*} (C : Matrix I I ℝ) : C = symM C + skewM C := by
  ext i j
  simp [symM, skewM]
  ring

theorem seed_normalized_close {I : Type*} [Fintype I] [DecidableEq I] (C S : Matrix I I ℝ)
    (hS : S*symM C*S.transpose = 1) (hK : ‖S*skewM C*S.transpose‖ ≤ 1/31) :
    ‖S*C*S.transpose-1‖ ≤ 1/31 := by
  conv_lhs => congr; lhs; lhs; rhs; rw [matrix_eq_symM_add_skewM C]
  rw [Matrix.mul_add, Matrix.add_mul, hS, add_sub_cancel_left]
  exact hK

/-- A cube tensor is a large positive quadratic form with a uniformly small normalized
alternating part. This theorem applies in the original arbitrary index type. -/
theorem tensor_cube_certificate {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (C S : Matrix I I ℝ) (hS : IsUnit S) (hH : S*symM C*S.transpose = 1)
    (hK : ‖S*skewM C*S.transpose‖ ≤ 1/31)
    (x : I → ℝ) (hx : x ≠ 0) (v : ℝ) (hv : 0 ≤ v) (hq : v*(x ⬝ᵥ x) ≤ x ⬝ᵥ C *ᵥ x) :
    let B := (C ⊗ₖ C) ⊗ₖ C
    (symM B).PosDef ∧
    (∀ T : Matrix ((I×I)×I) ((I×I)×I) ℝ, T*symM B*T.transpose = 1 →
      ‖T*skewM B*T.transpose‖ < 1/2) ∧
    v^3 ≤ ‖symM B‖ := by
  let R := (S ⊗ₖ S) ⊗ₖ S
  let B := (C ⊗ₖ C) ⊗ₖ C
  have hR : IsUnit R := (Matrix.IsUnit.kronecker hS hS).kronecker hS
  have hclose : ‖R*B*R.transpose-1‖ ≤ 2977/29791 :=
    normalized_tensor_cube C S (seed_normalized_close C S hH hK)
  exact ⟨symM_posDef_of_congruence_close B R hR (lt_of_le_of_lt hclose (by norm_num)),
    fun T hT ↦ skew_bound_of_congruence_close B R T hR (hclose.trans (by norm_num)) hT,
    cubic_rayleigh_bound C x hx v hv hq⟩

end MO387302
