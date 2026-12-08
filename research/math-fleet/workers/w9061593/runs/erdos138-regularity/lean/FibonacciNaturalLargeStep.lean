import FiniteFibonacciWindow
import Mathlib.Algebra.Order.Archimedean.Basic

open scoped goldenRatio

namespace A154258.SevenProgression

/-- The literal thirty-million cutoff provides a unique occupied scale with exponent
at least 35. The required coefficient pair is evaluated by ordinary integral recursion. -/
theorem scale_above_small_certificate {d : ℕ} (large : 30000000 < d) :
    ∃ n : ℕ, 35 ≤ n ∧ φ^n ≤ (d:ℝ) ∧ (d:ℝ) < φ^(n+1) := by
  have cutoff : (30000000:ℝ) < d := by exact_mod_cast large
  have coefficients : powerBasis 35 = (5702887,9227465) := by decide
  have exact35 : φ^35 = 5702887 + 9227465*φ := calc
    _ = value (powerBasis 35) φ := (powerBasis_value φ Real.goldenRatio_sq 35).symm
    _ = _ := by rw [coefficients]; norm_num [value]
  have lower : φ^35 < (30000000:ℝ) := by
    rw [exact35]
    linarith only [Real.goldenRatio_lt_two]
  obtain ⟨n,lo,hi⟩ := exists_nat_pow_near (show (1:ℝ) ≤ d by linarith only [cutoff]) Real.one_lt_goldenRatio
  refine ⟨n,?_,lo,hi⟩
  by_contra! small
  have mono := pow_le_pow_right₀ Real.one_lt_goldenRatio.le (show n+1 ≤ 35 by omega)
  linarith only [cutoff,lower,mono,hi]

/-- End-to-end analytic reduction from an actual arithmetic progression of natural Fibonacci
shifts, with no a priori scale, no eligibility hypotheses and both original exponents retained
as signed labels whenever they survive the physical truncation. -/
theorem natural_window_forces_two_phase {I : Type*} [Fintype I] (card : Fintype.card I ≤ 7)
    (anchor : I) (slot s t : I → ℕ) (first : slot anchor = 0) (last : ∀ i, slot i ≤ 6)
    (start d : ℕ) (large : 30000000 < d)
    (ap : ∀ i, Nat.fib (s i) + (Nat.fib (t i))^2 = start + slot i*d) :
    ∃ n : ℕ, 35 ≤ n ∧ φ^n ≤ (d:ℝ) ∧ (d:ℝ) < φ^(n+1) ∧
      (5 ≤ 5*(d:ℝ)/φ^n ∧ 5*(d:ℝ)/φ^n < 81/10) ∧
      ∃ j < 15, ∃ base : ℝ, ∃ A B : I → Option ℤ,
        (∀ i, A i = retainedIndex n (n+36+16*j) (s i) ∧
          B i = retainedIndex n (n+36+16*j) (2*t i)) ∧
        (∀ i z, A i = some z → -38 ≤ z ∧ z ≤ 260 ∧ z + (n:ℤ) = (s i:ℤ)) ∧
        (∀ i z, B i = some z → -38 ≤ z ∧ z ≤ 260 ∧
          z + (n:ℤ) = (2:ℤ)*(t i:ℤ) ∧ Even (z+(n:ℤ))) ∧
        ∀ i, |base + (slot i : ℝ)*(5*(d:ℝ)/φ^n) -
          (Real.sqrt 5 * relativePower (A i) + relativePower (B i))| < 1 / 1000000 := by
  obtain ⟨n,nlarge,lo,hi⟩ := scale_above_small_certificate large
  have realAP (i : I) : (Nat.fib (s i) : ℝ) + (Nat.fib (t i) : ℝ)^2 =
      (start:ℝ)+(slot i : ℝ)*(d:ℝ) := by exact_mod_cast ap i
  exact ⟨n,nlarge,lo,hi,finite_two_phase_dictionary card anchor slot s t first last
    n (start:ℝ) (d:ℝ) nlarge lo hi realAP⟩

end A154258.SevenProgression
