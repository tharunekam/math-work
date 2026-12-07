import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

namespace OeisA67599Research

private theorem product_at_least_two {u v : ℤ} (hu : 2 ≤ u) (hv : 1 ≤ v) :
    2 ≤ u * v := by
  calc
    (2 : ℤ) = 2 * 1 := by decide
    _ ≤ u * v := mul_le_mul hu hv (by decide) (by omega)

private theorem factor_away_from_units {u v : ℤ} (hu : u ≤ -2 ∨ 2 ≤ u) :
    u * v ≠ 1 := by
  intro h
  rcases hu with hneg | hpos
  · by_cases hv : 0 ≤ v
    · have hle : u * v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) hv
      omega
    · have hge := product_at_least_two (u := -u) (v := -v) (by omega) (by omega)
      rw [neg_mul_neg] at hge
      omega
  · by_cases hv : v ≤ 0
    · have hle : u * v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) hv
      omega
    · have hge := product_at_least_two hpos (v := v) (by omega)
      omega

/-- No integer constant terms fit the final decimal singleton equation
when the fixed preceding product exceeds eleven. -/
theorem terminal_integer_constants {P m z : ℤ} (hP : 11 < P) :
    P * m * z ≠ 10 * z + 1 := by
  intro h
  have hgap : P * m - 10 ≤ -2 ∨ 2 ≤ P * m - 10 := by
    by_cases hm : m ≤ 0
    · have hle : P * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) hm
      left
      omega
    · have hge := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ m by omega)
          (show 0 ≤ P by omega)
      rw [mul_one] at hge
      right
      omega
  apply factor_away_from_units (v := z) hgap
  rw [sub_mul]
  omega

/-- All earlier decimal contributions vanish when their varying place value
is specialized to zero. The product of any number of preceding singleton
polynomials can be supplied as `earlier`. -/
theorem terminal_integer_polynomials (P : ℤ) (hP : 11 < P)
    (earlier last remainder : Polynomial ℤ) (hzero : remainder.eval 0 = 0) :
    Polynomial.C P * earlier * last ≠
      remainder + Polynomial.C 10 * last + 1 := by
  intro heq
  have h := congrArg (fun f : Polynomial ℤ => f.eval 0) heq
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_one, hzero, zero_add] at h
  exact terminal_integer_constants hP h

end OeisA67599Research
