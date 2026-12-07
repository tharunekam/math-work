import Mathlib

namespace E1052FreshSuccessor

def traceWord {K : Type*} [CommRing K] (t : K) : ℕ → K
  | 0 => 2
  | 1 => t
  | n+2 => t * traceWord t (n+1) - traceWord t n

theorem trace_of_inverse_pair {K : Type*} [CommRing K] {u v : K}
    (huv : u*v = 1) (n : ℕ) :
    traceWord (u+v) n = u^n + v^n := by
  have pair : ∀ k : ℕ, traceWord (u+v) k = u^k + v^k ∧
      traceWord (u+v) (k+1) = u^(k+1) + v^(k+1) := by
    intro k
    induction k with
    | zero => norm_num [traceWord]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      change (u+v) * traceWord (u+v) (k+1) - traceWord (u+v) k =
          u^(k+2) + v^(k+2)
      rw [ih.1, ih.2, pow_succ u (k+1), pow_succ v (k+1), pow_succ u k, pow_succ v k]
      linear_combination (u^k+v^k) * huv
  exact (pair n).1

/-- For a quadratic whose discriminant satisfies Euler's nonsquare criterion,
Frobenius exchanges its two inverse roots. Every multiple of q+1 has trace 2. -/
theorem trace_at_norm_one_multiple {K : Type*} [Field K]
    {q k e : ℕ} [Fact q.Prime] [CharP K q] (hodd : q = 2*k+1)
    (htwo : (2 : K) ≠ 0) {u v : K} (huv : u*v = 1)
    (hfixed : (u+v)^q = u+v) (heuler : ((u-v)^2)^k = -1)
    (hd : q+1 ∣ e) : traceWord (u+v) e = 2 := by
  have hsum : u^q + v^q = u+v := by rwa [← add_pow_char u v q]
  have hdiff : u^q - v^q = -(u-v) := by
    rw [← sub_pow_char u v q, hodd, pow_succ, pow_mul, heuler]
    ring
  have hzero : (2 : K) * (u^q-v) = 0 := by linear_combination hsum + hdiff
  have hu : u^q = v := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left htwo)
  have hv : v^q = u := by linear_combination hsum - hu
  have hu1 : u^(q+1) = 1 := by rw [pow_succ, hu, mul_comm, huv]
  have hv1 : v^(q+1) = 1 := by rw [pow_succ, hv, huv]
  obtain ⟨s, rfl⟩ := hd
  rw [trace_of_inverse_pair huv, pow_mul u, pow_mul v, hu1, hv1]
  norm_num

/-- A bounded integer supported on the primes of R divides this single power. -/
theorem supported_dvd_power {R : ℕ} (k n : ℕ) (hn : 0 < n) (hs : n ≤ 2^k)
    (hc : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ R) : n ∣ R^k := by
  induction k generalizing n with
  | zero =>
    have h : n = 1 := by
      simp only [pow_zero] at hs
      omega
    simp [h]
  | succ k ih =>
    by_cases h1 : n = 1
    · simp [h1]
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime h1
    have hd : p ∣ n := Nat.minFac_dvd n
    have heq : n/p * p = n := Nat.div_mul_cancel hd
    have hm : 0 < n/p := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
    have hh : n/p ≤ 2^k := by
      have small : n/p * 2 ≤ n := (Nat.mul_le_mul_left (n/p) hp.two_le).trans_eq heq
      rw [pow_succ] at hs
      omega
    have hdn : n/p ∣ n := ⟨p, heq.symm⟩
    have hsmall : n/p ∣ R^k := ih (n/p) hm hh (fun q hq hq' => hc q hq (hq'.trans hdn))
    calc n = n/p*p := heq.symm
         _ ∣ R^k*R := Nat.mul_dvd_mul hsmall (hc p hp hd)
         _ = R^(k+1) := (pow_succ _ _).symm

theorem fresh_prime_of_trace_obstruction {R n k : ℕ} (hn : 0<n) (hb : n ≤ 2^k)
    (hd : ¬ n ∣ R^k) : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ∣ R := by
  by_contra! h
  exact hd (supported_dvd_power k n hn hb h)

end E1052FreshSuccessor
