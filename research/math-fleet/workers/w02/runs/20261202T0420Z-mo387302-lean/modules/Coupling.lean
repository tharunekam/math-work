import TensorFin
import Factorization
import Gauge

namespace MO387302

open Matrix Gauge
open scoped Matrix.Norms.L2Operator

/-- Complementary transposed factors from a congruence of the symmetric part. -/
theorem from_amplifier {n : ℕ} (B : M n) (hB : B.IsLowerTriangular) (hBd : ∀ i, B i i = 1)
    (hpd : (symM B).PosDef)
    (hsector : ∀ T, T * symM B * T.transpose = 1 → ‖T * skewM B * T.transpose‖ < 1/2) :
    ∃ (T A : M n), IsUnit T ∧ T * symM B * T.transpose = 1 ∧
      A.transpose = -A ∧ ‖A‖ < 1/2 ∧ 1-A = T*B*T.transpose ∧ Nonempty (Factors B T A) := by
  obtain ⟨T,hT,ht,hw⟩ := exists_lower_whitening hpd
  let A := -(T * skewM B * T.transpose)
  have ha : A.transpose = -A := by
    have hh : (skewM B).transpose = -(skewM B) := by
      simp only [skewM,transpose_smul,transpose_sub,transpose_transpose]
      module
    simp [A,transpose_mul,hh,Matrix.mul_assoc]
  have hp : 1+A = T*B.transpose*T.transpose := by
    calc
      1+A = T*(symM B-skewM B)*T.transpose := by
        rw [Matrix.mul_sub, Matrix.sub_mul, hw]
        rfl
      _ = _ := by
        have hB' : symM B-skewM B=B.transpose := by unfold symM skewM; module
        rw [hB']
  have hm : 1-A = T*B*T.transpose := by
    calc
      1-A = T*(symM B+skewM B)*T.transpose := by
        simp only [Matrix.mul_add,Matrix.add_mul,hw,A,sub_neg_eq_add]
      _ = _ := by rw [← matrix_eq_symM_add_skewM B]
  refine ⟨T,A,ht,hw,ha,?_,hm,exists_factors B T A hB hBd hT ht hp hm⟩
  simpa only [A,norm_neg] using hsector T hw

theorem dimension_growth (k : ℕ) :
    let n := 2 ^ (k^2)
    ((n*n*n*2 : ℕ) : ℝ) = 2*(2:ℝ)^(3*k^2) := by
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [show 3*k^2 = k^2 + k^2 + k^2 by omega, pow_add,pow_add]
  ring

end MO387302
