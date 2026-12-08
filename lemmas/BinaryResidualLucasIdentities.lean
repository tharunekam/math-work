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
namespace BinaryResidualLucasIdentities
variable {R : Type*} [CommRing R]

def step (P : R) (xy : R × R) (bit : Bool) : R × R :=
  if bit then (xy.1 * xy.2 - P, xy.2 ^ 2 - 2)
  else (xy.1 ^ 2 - 2, xy.1 * xy.2 - P)

def bitIndex (n : ℕ) (bit : Bool) : ℕ := 2 * n + bit.toNat

def tracePair (a b : R) (n : ℕ) : R × R := (trace a b n, trace a b (n + 1))

theorem step_trace (a b : R) (h : a * b = 1) (n : ℕ) (bit : Bool) :
    step (a + b) (tracePair a b n) bit = tracePair a b (bitIndex n bit) := by
  have h1 : trace a b 1 = a + b := by simp [trace]
  have hodd := trace_odd a b h n
  rw [h1] at hodd
  cases bit with
  | false =>
    change ((trace a b n) ^ 2 - 2, trace a b n * trace a b (n + 1) - (a + b)) =
      (trace a b (2 * n), trace a b (2 * n + 1))
    rw [trace_even a b h n, hodd]
  | true =>
    change (trace a b n * trace a b (n + 1) - (a + b), (trace a b (n + 1)) ^ 2 - 2) =
      (trace a b (2 * n + 1), trace a b (2 * n + 1 + 1))
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, trace_even a b h (n + 1), hodd]

theorem fold_from (a b : R) (h : a * b = 1) (bits : List Bool) (n : ℕ) :
    bits.foldl (step (a + b)) (tracePair a b n) =
      tracePair a b (bits.foldl bitIndex n) := by
  induction bits generalizing n with
  | nil => rfl
  | cons bit rest ih =>
    simpa only [List.foldl_cons, step_trace a b h] using ih (bitIndex n bit)

theorem fold_correct (a b P : R) (h : a * b = 1) (hP : P = a + b) (bits : List Bool) :
    let k := bits.foldl (fun n bit => 2 * n + bit.toNat) 0
    bits.foldl (step P) (2, P) = (trace a b k, trace a b (k + 1)) := by
  subst P
  change bits.foldl (step (a + b)) (2, a + b) = tracePair a b (bits.foldl bitIndex 0)
  have h0 : tracePair a b 0 = (2, a + b) := by norm_num [tracePair, trace]
  rw [← h0]
  exact fold_from a b h bits 0
end BinaryResidualLucasIdentities
