import Mathlib

namespace W9061584.Tail

/-- The geometric sum appearing in the divisor sum of a prime power. -/
def geometric (p : ℤ) : ℕ → ℤ
  | 0 => 1
  | e + 1 => p * geometric p e + 1

theorem geometric_succ (p : ℤ) (e : ℕ) :
    geometric p (e+1) = p^(e+1) + geometric p e := by
  induction e with
  | zero => simp [geometric]
  | succ e ih =>
    change p * geometric p (e+1) + 1 = p^((e+1)+1) + (p * geometric p e + 1)
    rw [ih, pow_succ p (e+1)]
    ring

theorem geometric_mul_pred (p : ℤ) (e : ℕ) :
    (p-1) * geometric p e = p^(e+1)-1 := by
  induction e with
  | zero => simp [geometric]
  | succ e ih =>
    change (p-1) * (p * geometric p e + 1) = p^((e+1)+1)-1
    rw [pow_succ p (e+1)]
    linear_combination p * ih

private theorem geometric_one_le {p : ℤ} (hp : 0 ≤ p) (e : ℕ) :
    1 ≤ geometric p e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    change 1 ≤ p * geometric p e + 1
    nlinarith only [mul_nonneg hp (show 0 ≤ geometric p e by omega)]

/-- Here S is the divisor sum of a prefix and D is its deficiency 2a − S. -/
theorem one_prime (S D p E : ℤ)
    (h : S*(p+1) = (D+S)*p+E) : D*p = S-E := by
  linear_combination -h

/-- If the final exponent is at least two, its prime lies in a unit-width interval. -/
theorem one_prime_power {S D p E : ℤ} (e : ℕ) (hp : 1 < p)
    (hE : 0 ≤ E) (hS : E < S)
    (h : S*geometric p (e+2) = (D+S)*p^(e+2)+E) :
    S < D*p ∧ D*(p-1) < S := by
  have powpos : 0 < p^(e+1) := pow_pos (by omega) _
  have powpos2 : 0 < p^(e+2) := pow_pos (by omega) _
  have low : D*p * p^(e+1) = S*p^(e+1) + S*geometric p e - E := by
    rw [geometric_succ p (e+1), geometric_succ p e, pow_succ p (e+1)] at h
    linear_combination -h
  have geopos := geometric_one_le (show 0 ≤ p by omega) e
  have rest : 0 < S*geometric p e - E := by
    nlinarith only [hS, mul_nonneg (show 0 ≤ S by omega) (sub_nonneg.mpr geopos)]
  have hi : (S-D*(p-1))*p^(e+2) = S + E*(p-1) := by
    have hg := geometric_mul_pred p (e+2)
    rw [pow_succ p (e+2)] at hg
    linear_combination (p-1)*h - S*hg
  constructor
  · exact lt_of_mul_lt_mul_right (by linarith only [low,rest] : S*p^(e+1) < D*p*p^(e+1)) powpos.le
  · by_contra! bad
    have hnonpos := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr bad) powpos2.le
    nlinarith only [hi,hnonpos,hS,hE,mul_nonneg hE (show 0 ≤ p-1 by omega)]

/-- When both remaining primes occur to the first power, a single product controls the pair. -/
theorem two_primes {a S p q E : ℤ}
    (h : S*(p+1)*(q+1) = 2*a*p*q+E) :
    ((2*a-S)*p-S)*((2*a-S)*q-S) = 2*a*S-(2*a-S)*E := by
  linear_combination -(2*a-S)*h

end W9061584.Tail
