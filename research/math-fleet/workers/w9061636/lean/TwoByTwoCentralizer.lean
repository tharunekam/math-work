import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

namespace BealCM
namespace RankTwo

abbrev M (K : Type*) := Matrix (Fin 2) (Fin 2) K

private theorem scalar_cancellation {K : Type*} [Field K]
    (A P Q : M K) {s t v : K} (hs : s ≠ 0)
    (hP : s • P = t • (1 : M K) + v • A) (hQ : A * Q = Q * A) :
    P * Q = Q * P := by
  have h : s • (P*Q) = s • (Q*P) := calc
    s • (P*Q) = (s • P)*Q := (smul_mul_assoc s P Q).symm
    _ = Q*(s • P) := by
      rw [hP]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hQ]
    _ = s • (Q*P) := mul_smul_comm Q s P
  have hinv := congrArg (fun N : M K => s⁻¹ • N) h
  simpa [smul_smul, hs] using hinv

/-- The centralizer of a nonscalar 2-by-2 matrix over any field is
commutative. Three possible nonzero coordinates each give an explicit linear
expression for a multiple of P in terms of the identity and A. -/
theorem centralizer_commutes {K : Type*} [Field K]
    (A P Q : M K) (hA : ∀ t : K, A ≠ t • (1 : M K))
    (hP : A*P=P*A) (hQ : A*Q=Q*A) : P*Q=Q*P := by
  have eq₀ := congrArg (fun N : M K => N 0 0) hP
  have eq₁ := congrArg (fun N : M K => N 0 1) hP
  have eq₂ := congrArg (fun N : M K => N 1 0) hP
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at eq₀ eq₁ eq₂
  by_cases hb : A 0 1 ≠ 0
  · apply scalar_cancellation A P Q hb (t := A 0 1 * P 0 0 - A 0 0 * P 0 1)
        (v := P 0 1) _ hQ
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply] <;>
      first | (ring <;> done) | linear_combination eq₀ | linear_combination eq₁
  by_cases hc : A 1 0 ≠ 0
  · apply scalar_cancellation A P Q hc (t := A 1 0 * P 0 0 - A 0 0 * P 1 0)
        (v := P 1 0) _ hQ
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply] <;>
      first | (ring <;> done) | linear_combination -eq₀ | linear_combination eq₂ | linear_combination -eq₂
  have hd : A 0 0 - A 1 1 ≠ 0 := by
    intro he
    have heq := sub_eq_zero.mp he
    apply hA (A 1 1)
    ext i j
    fin_cases i <;> fin_cases j <;> simp_all [Matrix.one_apply]
  apply scalar_cancellation A P Q hd (t := A 0 0 * P 1 1 - A 1 1 * P 0 0)
        (v := P 0 0 - P 1 1) _ hQ
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply] <;>
    first | (ring <;> done) | linear_combination eq₁ | linear_combination -eq₂

#print axioms centralizer_commutes
end RankTwo
end BealCM
