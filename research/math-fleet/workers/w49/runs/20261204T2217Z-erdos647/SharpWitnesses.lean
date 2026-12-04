import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Two exact failures demonstrating that the final wheel offsets in the
    192-class screening tables are attained. -/

open ArithmeticFunction.sigma

namespace W49.Erdos647SharpWitnesses

private abbrev Factors := List (ℕ × ℕ)

private def value : Factors → ℕ
  | [] => 1
  | (p,e) :: fs => p ^ e * value fs

private def count : Factors → ℕ
  | [] => 1
  | (_,e) :: fs => (e + 1) * count fs

/-- Each entry is a prime power coprime to the whole remaining product. -/
private def valid : Factors → Bool
  | [] => true
  | (p,e) :: fs => decide (p.Prime ∧ (p ^ e).Coprime (value fs)) && valid fs

private theorem divisor_count_of_valid (fs : Factors) (h : valid fs = true) :
    σ 0 (value fs) = count fs := by
  induction fs with
  | nil => simp [value, count]
  | cons f fs ih =>
    rcases f with ⟨p,e⟩
    have hh : (p.Prime ∧ (p ^ e).Coprime (value fs)) ∧ valid fs = true := by
      simpa only [valid, Bool.and_eq_true, decide_eq_true_eq] using h
    change σ 0 (p ^ e * value fs) = (e + 1) * count fs
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hh.1.2,
      ArithmeticFunction.sigma_zero_apply_prime_pow hh.1.1, ih hh.2]

private def factors (e : ℕ) : Factors :=
  [(2,e), (3,4), (5,2), (7,2), (11,1), (13,1), (17,1), (19,1),
   (23,1), (29,1), (31,1), (37,1), (41,1), (43,1), (47,1), (53,1)]

/-- Both divisors counts are obtained by multiplying prime-power counts. -/
theorem first_factorization :
    (985496152350226952635200 : ℕ) =
      2^6 * 3^4 * 5^2 * 7^2 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 := by
  decide

theorem second_factorization :
    (1970992304700453905270400 : ℕ) =
      2^7 * 3^4 * 5^2 * 7^2 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 := by
  decide

theorem first_divisor_count : σ 0 985496152350226952635200 = 1290240 := by
  calc
    σ 0 985496152350226952635200 = σ 0 (value (factors 6)) := by rfl
    _ = count (factors 6) := divisor_count_of_valid _ (by decide)
    _ = 1290240 := by decide

theorem second_divisor_count : σ 0 1970992304700453905270400 = 1474560 := by
  calc
    σ 0 1970992304700453905270400 = σ 0 (value (factors 7)) := by rfl
    _ = count (factors 7) := divisor_count_of_valid _ (by decide)
    _ = 1474560 := by decide

theorem first_sharpness_witness :
    360360 ∣ (985496152350226953716280 : ℕ) ∧
    985496152350226953716280 ≤ 10^24 ∧
    1081080 < (985496152350226953716280 : ℕ) ∧
    1081080 + 2 < σ 0 (985496152350226953716280 - 1081080) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change 1081080 + 2 < σ 0 985496152350226952635200
  rw [first_divisor_count]
  decide

theorem second_sharpness_witness :
    360360 ∣ (1970992304700453906711840 : ℕ) ∧
    1970992304700453906711840 ≤ 2 * 10^24 ∧
    1441440 < (1970992304700453906711840 : ℕ) ∧
    1441440 + 2 < σ 0 (1970992304700453906711840 - 1441440) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change 1441440 + 2 < σ 0 1970992304700453905270400
  rw [second_divisor_count]
  decide

#print axioms first_factorization
#print axioms second_factorization
#print axioms first_divisor_count
#print axioms second_divisor_count
#print axioms first_sharpness_witness
#print axioms second_sharpness_witness

end W49.Erdos647SharpWitnesses
