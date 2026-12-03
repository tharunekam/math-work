import DyadicFin
import SeedNorm

namespace MO387302.Dyadic

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

/-- A real strictly triangular perturbation of the identity whose symmetric
part has large Rayleigh quotient and whose whitened skew part has small norm. -/
theorem exists_seed (k : ℕ) (hk : 1 ≤ k) :
    let n := 2 ^ (k^2)
    ∃ C : Mat (Fin n), C.IsLowerTriangular ∧ (∀ i, C i i = 1) ∧
      ((1/2 : ℝ) • (C+C.transpose)).PosDef ∧
      (∃ S : Mat (Fin n), IsUnit S ∧ S*((1/2 : ℝ) • (C+C.transpose))*S.transpose = 1 ∧
        ‖S*((1/2 : ℝ) • (C-C.transpose))*S.transpose‖ ≤ 1/31) ∧
      ∃ x : Fin n → ℝ, x ≠ 0 ∧
        (1+(k:ℝ)/64) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (C *ᵥ x) := by
  let n := 2 ^ (k^2)
  have : NeZero n := ⟨by dsimp [n]; positivity⟩
  let A := finData (k^2)
  let t : ℝ := 1 / (32 * k)
  let C : Mat (Fin n) := 1 + t • A.T
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht2 : 0 ≤ 1/64 - t/2 := by
    dsimp [t]
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 32*k)).mpr
    linarith
  have hs : (1/2 : ℝ) • (C+C.transpose) = 1+(t/2) • (A.T+A.T.transpose) := by
    simp only [C,transpose_add,transpose_one,transpose_smul]
    module
  have hv : (1/2 : ℝ) • (C-C.transpose) = (t/2) • (A.D.transpose-A.D) := by
    rw [← A.skew]
    simp only [C,transpose_add,transpose_one,transpose_smul]
    module
  have lb : (63/64:ℝ) • (1 : Mat (Fin n)) ≤ (1/2:ℝ) • (C+C.transpose) := by
    rw [hs, ← sub_nonneg]
    have h1 : 0 ≤ A.T + A.T.transpose + 1 := by
      rw [← neg_le_iff_add_nonneg]
      exact A.sym
    have h2 := (h1.posSemidef.smul (div_nonneg ht (by norm_num : (0:ℝ) ≤ 2))).nonneg
    have h3 := ((PosSemidef.one : (1 : Mat (Fin n)).PosSemidef).smul ht2).nonneg
    convert add_nonneg h2 h3 using 1
    module
  have hg := A.gram
  rw [Nat.cast_pow] at hg
  have hD := MO387302.norm_of_gram_bound A.D (k:ℝ) hk0.le hg
  have ub : ‖(1/2:ℝ) • (C-C.transpose)‖ ≤ 1/32 := by
    rw [hv,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg ht (by norm_num))]
    calc
      (t/2) * ‖A.D.transpose-A.D‖ ≤ (t/2)*(‖A.D.transpose‖+‖A.D‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ ≤ (t/2)*((k:ℝ)+k) := by
        rw [MO387302.norm_transp]
        exact mul_le_mul_of_nonneg_left (add_le_add hD hD) (by positivity)
      _ = 1/32 := by dsimp [t]; field_simp; norm_num
  obtain ⟨hpd,hS⟩ := MO387302.whiten_small_skew lb ub
  refine ⟨C,?_,?_,hpd,hS,?_⟩
  · intro i j hij
    have hlt : i < j := hij
    simp [C,one_apply,hlt.ne,A.strict i j hlt.le]
  · intro i
    simp [C,A.strict i i le_rfl]
  · let j : Fin n := 0
    let x := fun i ↦ A.P i j
    have hx : x ≠ 0 := fun he ↦ (A.positive_entry j j).ne' (congrFun he j)
    have he : (A.T+A.T.transpose) *ᵥ x = ((k:ℝ)^2) • x := by
      funext i
      have h : ((A.T+A.T.transpose)*A.P) i j = ((k^2:ℕ):ℝ) * A.P i j :=
        congrFun (congrFun A.eigen i) j
      change ((A.T + A.T.transpose)*A.P) i j = (k:ℝ)^2 * A.P i j
      simpa only [Nat.cast_pow] using h
    have hq := congrArg (fun v ↦ x ⬝ᵥ v) he
    simp only [add_mulVec,dotProduct_add,dotProduct_transpose_mulVec,dotProduct_smul,
      smul_eq_mul] at hq
    refine ⟨x,hx,?_⟩
    simp only [C,add_mulVec,one_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]
    apply le_of_eq
    dsimp [t]
    field_simp
    linarith

end MO387302.Dyadic
