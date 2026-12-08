import SevenProgressionBinet
import Mathlib.Tactic.LinearCombination

open scoped goldenRatio

namespace A154258.SevenProgression

/-- Integral basis (1,φ); the same coefficients have a second real embedding at ψ. -/
noncomputable def value (x : ℤ × ℤ) (r : ℝ) : ℝ := (x.1 : ℝ) + (x.2 : ℝ) * r

def powerBasis : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | n+1 => ((powerBasis n).2, (powerBasis n).1 + (powerBasis n).2)

theorem powerBasis_value (r : ℝ) (quadratic : r^2 = r + 1) (n : ℕ) :
    value (powerBasis n) r = r^n := by
  induction n with
  | zero => simp [powerBasis, value]
  | succ n ih =>
    rw [pow_succ, ← ih]
    change ((powerBasis n).2 : ℝ) + (((powerBasis n).1 + (powerBasis n).2 : ℤ) : ℝ) * r =
      (((powerBasis n).1 : ℝ) + ((powerBasis n).2 : ℝ) * r) * r
    push_cast
    linear_combination -((powerBasis n).2 : ℝ) * quadratic

noncomputable def optionalPower (r : ℝ) : Option ℕ → ℝ
  | none => 0
  | some n => r^n

def optionalBasis : Option ℕ → ℤ × ℤ
  | none => (0,0)
  | some n => powerBasis n

theorem optionalBasis_value (r : ℝ) (quadratic : r^2 = r+1) (n : Option ℕ) :
    value (optionalBasis n) r = optionalPower r n := by
  cases n with
  | none => simp [optionalBasis, optionalPower, value]
  | some n => exact powerBasis_value r quadratic n

/-- Either of the two actual leading terms can be absent above a chosen empty band. -/
def rowBasis (a b : Option ℕ) : ℤ × ℤ :=
  let x := optionalBasis a
  let y := optionalBasis b
  (2*x.2 - x.1 + y.1, 2*x.1 + x.2 + y.2)

noncomputable def center (r : ℝ) (a b : Option ℕ) : ℝ :=
  (2*r-1) * optionalPower r a + optionalPower r b

theorem rowBasis_value (r : ℝ) (quadratic : r^2=r+1) (a b : Option ℕ) :
    value (rowBasis a b) r = center r a b := by
  unfold center
  rw [← optionalBasis_value r quadratic a, ← optionalBasis_value r quadratic b]
  simp only [rowBasis, value, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  linear_combination -2 * ((optionalBasis a).2 : ℝ) * quadratic

def rowDifference (a b c d : Option ℕ) : ℤ × ℤ :=
  ((rowBasis a b).1 - (rowBasis c d).1, (rowBasis a b).2 - (rowBasis c d).2)

theorem rowDifference_value (r : ℝ) (quadratic : r^2=r+1) (a b c d : Option ℕ) :
    value (rowDifference a b c d) r = center r a b - center r c d := by
  rw [← rowBasis_value r quadratic a b, ← rowBasis_value r quadratic c d]
  simp only [rowDifference, value, Int.cast_sub]
  ring

/-- Exact integer algebraic norm in the integral basis (1,φ). -/
def fieldNorm (x : ℤ × ℤ) : ℤ := x.1^2 + x.1*x.2 - x.2^2

theorem product_is_integer_norm (x : ℤ × ℤ) :
    value x φ * value x ψ = (fieldNorm x : ℝ) := by
  obtain ⟨a,b⟩ := x
  calc
    _ = (a:ℝ)^2 + (a:ℝ)*b*(φ+ψ) + (b:ℝ)^2*(φ*ψ) := by unfold value; ring
    _ = _ := by
      rw [Real.goldenRatio_add_goldenConj, Real.goldenRatio_mul_goldenConj]
      simp only [fieldNorm, Int.cast_sub, Int.cast_add, Int.cast_pow, Int.cast_mul]
      ring

theorem conjugate_nonzero (x : ℤ × ℤ) (live : value x φ ≠ 0) : value x ψ ≠ 0 := by
  obtain ⟨a,b⟩ := x
  intro zero
  change (a:ℝ) + (b:ℝ)*ψ = 0 at zero
  by_cases hb : b = 0
  · apply live
    simpa only [value, hb, Int.cast_zero, zero_mul, add_zero] using zero
  · have realB : (b:ℝ) ≠ 0 := by exact_mod_cast hb
    apply Real.goldenConj_irrational.ne_rational (-a) b
    apply (eq_div_iff realB).2
    push_cast
    linarith only [zero]

/-- A nonzero difference cannot have a small real embedding and bounded conjugate. -/
theorem inverse_norm_gap (x : ℤ × ℤ) (live : value x φ ≠ 0) (bound : |value x ψ| ≤ 8) :
    (1 : ℝ) / 8 ≤ |value x φ| := by
  have intLive : fieldNorm x ≠ 0 := by
    intro zero
    have prod : value x φ * value x ψ ≠ 0 := mul_ne_zero live (conjugate_nonzero x live)
    apply prod
    rw [product_is_integer_norm, zero, Int.cast_zero]
  have intPos : (0:ℤ) < |fieldNorm x| := abs_pos.mpr intLive
  have intOne : (1:ℤ) ≤ |fieldNorm x| := by omega
  have realOne : (1:ℝ) ≤ |(fieldNorm x : ℝ)| := by exact_mod_cast intOne
  have product : 1 ≤ |value x φ| * |value x ψ| := by
    rw [← abs_mul, product_is_integer_norm]
    exact realOne
  have top := mul_le_mul_of_nonneg_left bound (abs_nonneg (value x φ))
  linarith only [product, top]

theorem abs_center_conjugate (a b : Option ℕ) : |center ψ a b| ≤ 4 := by
  have small (i : Option ℕ) : |optionalPower ψ i| ≤ 1 := by
    cases i with
    | none => norm_num [optionalPower]
    | some n => exact abs_golden_conj_pow n
  have coeff : |2*ψ-1| ≤ 3 := abs_le.mpr ⟨by linarith only [Real.neg_one_lt_goldenConj],
    by linarith only [Real.goldenConj_neg]⟩
  have first : |(2*ψ-1)*optionalPower ψ a| ≤ 3 := by
    rw [abs_mul]
    have h := mul_le_mul coeff (small a) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 3)
    simpa only [mul_one] using h
  unfold center
  linarith only [abs_add_le ((2*ψ-1)*optionalPower ψ a) (optionalPower ψ b), first, small b]

/-- Actual high ordinary and squared terms in two rows, each with its original physical
relative exponent when present. Scaling is exact and the norm bound improves 1/9 to 1/8. -/
theorem scaled_high_row_gap (m : ℕ) (a b c d : Option ℕ) :
    φ^m * center φ a b = φ^m * center φ c d ∨
      φ^m / 8 ≤ |φ^m * center φ a b - φ^m * center φ c d| := by
  by_cases same : center φ a b = center φ c d
  · exact Or.inl (congrArg (fun x : ℝ => φ^m * x) same)
  right
  let x := rowDifference a b c d
  have pos : value x φ ≠ 0 := by
    rw [show value x φ = _ from rowDifference_value φ Real.goldenRatio_sq a b c d]
    exact sub_ne_zero.mpr same
  have conjugate : |value x ψ| ≤ 8 := by
    rw [show value x ψ = _ from rowDifference_value ψ Real.goldenConj_sq a b c d]
    have tr := abs_sub (center ψ a b) (center ψ c d)
    linarith only [tr, abs_center_conjugate a b, abs_center_conjugate c d]
  have gap := inverse_norm_gap x pos conjugate
  rw [show value x φ = _ from rowDifference_value φ Real.goldenRatio_sq a b c d] at gap
  have scaling := mul_le_mul_of_nonneg_left gap (pow_pos Real.goldenRatio_pos m).le
  rw [← mul_sub, abs_mul, abs_of_pos (pow_pos Real.goldenRatio_pos m)]
  linarith only [scaling]

end A154258.SevenProgression
