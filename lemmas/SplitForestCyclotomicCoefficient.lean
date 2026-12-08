import SplitForestSectorDiscreteness
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

namespace Erdos1052.SplitForestDyadic

private theorem shuffleLast (x y z : Nat) : x * (y * z) = (x * z) * y :=
  (Nat.mul_assoc x y z).symm.trans (Nat.mul_right_comm x y z)

/-- Two cross-multiplied Bernoulli estimates. The same error m controls
the lower power of A−1 and the upper power of A+1. -/
theorem coefficientPowers (A m : Nat) (degree : m ≤ A) :
    (A - m) * A ^ m ≤ A * (A - 1) ^ m ∧
      (A - m) * (A + 1) ^ m ≤ A ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨lower, upper⟩ := ih (by omega)
    let x := A - (m + 1)
    have rem : A - m = x + 1 := by dsimp [x]; omega
    have prev : A - 1 + 1 = A := by omega
    have lowStep : x * A ≤ (A - m) * (A - 1) := calc
      _ = x * (A - 1 + 1) := congrArg (x * ·) prev.symm
      _ = x * (A - 1) + x := Nat.mul_succ _ _
      _ ≤ x * (A - 1) + (A - 1) := Nat.add_le_add_left (by dsimp [x]; omega) _
      _ = (A - m) * (A - 1) := by rw [rem, Nat.succ_mul]
    have highStep : x * (A + 1) ≤ (A - m) * A := by
      rw [rem, Nat.succ_mul, Nat.mul_succ]
      exact Nat.add_le_add_left (Nat.sub_le _ _) _
    constructor
    · calc
        x * A ^ (m + 1) = (x * A) * A ^ m := by rw [Nat.pow_succ, shuffleLast]
        _ ≤ ((A - m) * (A - 1)) * A ^ m := Nat.mul_le_mul_right _ lowStep
        _ = ((A - m) * A ^ m) * (A - 1) := Nat.mul_right_comm _ _ _
        _ ≤ (A * (A - 1) ^ m) * (A - 1) := Nat.mul_le_mul_right _ lower
        _ = A * (A - 1) ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]
    · calc
        x * (A + 1) ^ (m + 1) = (x * (A + 1)) * (A + 1) ^ m := by
          rw [Nat.pow_succ, shuffleLast]
        _ ≤ ((A - m) * A) * (A + 1) ^ m := Nat.mul_le_mul_right _ highStep
        _ = ((A - m) * (A + 1) ^ m) * A := Nat.mul_right_comm _ _ _
        _ ≤ A ^ (m + 1) * A := Nat.mul_le_mul_right _ upper
        _ = A ^ ((m + 1) + 1) := (Nat.pow_succ _ _).symm

theorem degreeBoundedPowers {A m L : Nat} (degree : m ≤ L) (large : L ≤ A) :
    (A - L) * A ^ m ≤ A * (A - 1) ^ m ∧
    (A - L) * (A + 1) ^ m ≤ A ^ (m + 1) := by
  obtain ⟨lower, upper⟩ := coefficientPowers A m (Nat.le_trans degree large)
  have rem : A - L ≤ A - m := by omega
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ rem) lower,
    Nat.le_trans (Nat.mul_le_mul_right _ rem) upper⟩

-- The remaining statements use Mathlib's bounds on cyclotomic evaluations.
open Polynomial

/-- The true integer cyclotomic factor supplies the coefficient needed by
the discrete-gap argument, for every index with totient degree at most L. -/
theorem cyclotomicCoefficientLower {A j L : Nat} (index : 1 < j) (base : 1 < A)
    (degree : j.totient ≤ L) (large : L ≤ A) :
    (A - L) * A ^ j.totient ≤ A * ((cyclotomic j ℤ).eval (A : ℤ)).natAbs := by
  have lower := (degreeBoundedPowers degree large).1
  have factor := Polynomial.sub_one_pow_totient_lt_natAbs_cyclotomic_eval index (Nat.ne_of_gt base)
  exact Nat.le_trans lower (Nat.mul_le_mul_left A (Nat.le_of_lt factor))

/-- The normalized real coefficient lies between 1−L/A and its reciprocal,
written as integer-scaled comparisons. This includes j=1 and j=2. -/
theorem cyclotomicCoefficientBounds {A j L : Nat} (base : 1 < A)
    (degree : j.totient ≤ L) (large : L ≤ A) :
    ((A - L : Nat) : ℝ) * (A : ℝ) ^ j.totient ≤
        (A : ℝ) * (cyclotomic j ℝ).eval (A : ℝ) ∧
      ((A - L : Nat) : ℝ) * (cyclotomic j ℝ).eval (A : ℝ) ≤ (A : ℝ) ^ (j.totient + 1) := by
  obtain ⟨lower, upper⟩ := degreeBoundedPowers degree large
  have realBase : (1 : ℝ) < A := by exact_mod_cast base
  have compareLo := Polynomial.sub_one_pow_totient_le_cyclotomic_eval realBase j
  have compareHi := Polynomial.cyclotomic_eval_le_add_one_pow_totient realBase j
  have castPrev : ((A - 1 : Nat) : ℝ) = (A : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ A), Nat.cast_one]
  constructor
  · calc
      _ ≤ (A : ℝ) * (((A - 1 : Nat) : ℝ) ^ j.totient) := by exact_mod_cast lower
      _ ≤ _ := by rw [castPrev]; exact mul_le_mul_of_nonneg_left compareLo (Nat.cast_nonneg _)
  · calc
      _ ≤ ((A - L : Nat) : ℝ) * ((A : ℝ) + 1) ^ j.totient :=
        mul_le_mul_of_nonneg_left compareHi (Nat.cast_nonneg _)
      _ ≤ _ := by exact_mod_cast upper

/-- A genuine factor Phi_j(53^k) in a sector with d ≤ k−3 gives a strict dyadic
gap as soon as its Euler product increases its normalized coefficient. -/
theorem actualCyclotomicGap {k d b j : Nat} (small : d + 3 ≤ k) (binary : 0 < b)
    (index : 1 < j) (degree : j.totient ≤ 1000)
    (euler : ((cyclotomic j ℤ).eval ((53 ^ k : Nat) : ℤ)).natAbs * 53 ^ d <
      (53 ^ k) ^ j.totient * 2 ^ b) : 53 ^ d < 2 ^ b := by
  have step : 53 ^ 3 ≤ 53 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  have large : 1000 ≤ 53 ^ k := Nat.le_trans (by decide : 1000 ≤ 53 ^ 3) step
  exact sectorGapOfEuler small binary (cyclotomicCoefficientLower index (by omega) degree large) euler

/-- For an odd divisor index j ≤ 1000 the degree condition follows from
the totient identity for twice an odd number. -/
theorem oddDivisorSectorGap {k d b j : Nat} (small : d + 3 ≤ k) (binary : 0 < b)
    (odd : Odd j) (limit : j ≤ 1000)
    (euler : ((cyclotomic (2 * j) ℤ).eval ((53 ^ k : Nat) : ℤ)).natAbs * 53 ^ d <
      (53 ^ k) ^ (2 * j).totient * 2 ^ b) : 53 ^ d < 2 ^ b := by
  have degree : (2 * j).totient ≤ 1000 := by
    rw [Nat.totient_two_mul_of_odd odd]
    exact Nat.le_trans (Nat.totient_le j) limit
  obtain ⟨u, hu⟩ := odd
  exact actualCyclotomicGap small binary (by omega : 1 < 2 * j) degree euler

end Erdos1052.SplitForestDyadic
