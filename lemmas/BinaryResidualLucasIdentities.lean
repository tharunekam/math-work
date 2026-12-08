import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace BinaryResidualLucasIdentities
variable {R : Type*} [CommRing R]

def trace (a b : R) (n : ℕ) : R := a ^ n + b ^ n

private theorem norm_pow (a b : R) (h : a * b = 1) (n : ℕ) :
    a ^ n * b ^ n = 1 := by
  rw [← mul_pow, h, one_pow]

theorem trace_even (a b : R) (h : a * b = 1) (n : ℕ) :
    trace a b (2 * n) = (trace a b n) ^ 2 - 2 := by
  have hn := norm_pow a b h n
  unfold trace
  rw [show 2 * n = n + n by omega, pow_add a n n, pow_add b n n]
  linear_combination -2 * hn

theorem trace_odd (a b : R) (h : a * b = 1) (n : ℕ) :
    trace a b (2 * n + 1) = trace a b n * trace a b (n + 1) - trace a b 1 := by
  have hn := norm_pow a b h n
  unfold trace
  rw [show 2 * n + 1 = (n + 1) + n by omega,
    pow_add a (n + 1) n, pow_add b (n + 1) n]
  simp only [pow_succ a n, pow_succ b n, pow_one]
  linear_combination -(a + b) * hn

theorem trace_two_of_dvd (a b : R) (h : a * b = 1) {d E : ℕ}
    (horder : a ^ d = 1) (hd : d ∣ E) : trace a b E = 2 := by
  have hb : b ^ d = 1 := by simpa [horder] using norm_pow a b h d
  obtain ⟨k, rfl⟩ := hd
  norm_num [trace, pow_mul, horder, hb]

def unitTrace (u : Rˣ) (n : ℕ) : R := trace (↑u : R) (↑(u⁻¹) : R) n

theorem unitTrace_even (u : Rˣ) (n : ℕ) :
    unitTrace u (2 * n) = (unitTrace u n) ^ 2 - 2 :=
  trace_even _ _ (by simp) n

theorem unitTrace_odd (u : Rˣ) (n : ℕ) :
    unitTrace u (2 * n + 1) = unitTrace u n * unitTrace u (n + 1) - unitTrace u 1 :=
  trace_odd _ _ (by simp) n

theorem unitTrace_two_of_order (u : Rˣ) {q E : ℕ}
    (horder : (↑u : R) ^ (q + 1) = 1) (hdiv : q + 1 ∣ E) :
    unitTrace u E = 2 :=
  trace_two_of_dvd _ _ (by simp) horder hdiv
end BinaryResidualLucasIdentities
