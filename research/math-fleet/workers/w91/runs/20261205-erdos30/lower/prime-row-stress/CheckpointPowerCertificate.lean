import FiniteRingCertificate
import Mathlib.Algebra.BigOperators.Associated

/-! Kernel-checkable binary powers with explicit modular intermediate values. -/

namespace W91.CheckpointPowerCertificate

private def nextExponent (k : ℕ) (b : Bool) : ℕ :=
  if b then k+k+1 else k+k

private def nextValue {R : Type*} [Monoid R] (x a : R) (b : Bool) : R :=
  if b then a*a*x else a*a

def exponent {R : Type*} (k : ℕ) : List (Bool × R) → ℕ
  | [] => k
  | (b,_) :: rest => exponent (nextExponent k b) rest

def result {R : Type*} (a : R) : List (Bool × R) → R
  | [] => a
  | (_,v) :: rest => result v rest

/-- Each multiplication compares the supplied previous and next values.
Recursive evaluation never multiplies a recursively expanded expression. -/
def valid {R : Type*} [Monoid R] [DecidableEq R] (x a : R) : List (Bool × R) → Bool
  | [] => true
  | (b,v) :: rest => decide (v = nextValue x a b) && valid x v rest

private theorem result_eq_pow {R : Type*} [Monoid R] [DecidableEq R] (x : R)
    (rows : List (Bool × R)) (a : R) (k : ℕ) (ha : a = x^k)
    (hv : valid x a rows = true) : result a rows = x^(exponent k rows) := by
  induction rows generalizing a k with
  | nil => exact ha
  | cons row rest ih =>
    obtain ⟨b,v⟩ := row
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    have h : v = x^(nextExponent k b) := by
      rw [hv.1,ha]
      cases b <;> simp [nextValue,nextExponent,pow_add]
    exact ih v (nextExponent k b) h hv.2

/-- Binary evaluation is sound in any decidable monoid, independently of
how the checkpoint list was generated or how large the exponent is. -/
theorem power_of_trace {R : Type*} [Monoid R] [DecidableEq R] (x : R)
    (rows : List (Bool × R)) (m : ℕ) (v : R)
    (hv : valid x 1 rows = true) (hm : exponent 0 rows = m) (hr : result 1 rows = v) :
    x^m = v := by
  have h := result_eq_pow x rows 1 0 (pow_zero x).symm hv
  rw [hr,hm] at h
  exact h.symm

/-- Supplied factor multiplicities certify every possible prime divisor
of m. The kernel needs to test primality only for the listed small factors. -/
theorem checks_of_factor_powers {R : Type*} [Monoid R] (x : R) (m : ℕ)
    (S : Finset ℕ) (e : ℕ → ℕ)
    (hprod : (∏ p ∈ S, p^(e p)) = m) (hpr : ∀ p ∈ S, p.Prime)
    (hfull : x^m = 1) (hcuts : ∀ p ∈ S, x^(m/p) ≠ 1) :
    W91.FiniteRingCertificate.checks x m := by
  refine ⟨hfull,?_⟩
  intro p hp
  obtain ⟨hprime,hpm,_⟩ := Nat.mem_primeFactors.mp hp
  have hd : p ∣ ∏ q ∈ S, q^(e q) := hprod.symm ▸ hpm
  obtain ⟨q,hq,hpq⟩ := (hprime.prime.dvd_finsetProd_iff (fun q => q^(e q))).mp hd
  have heq : p = q := (Nat.prime_dvd_prime_iff_eq hprime (hpr q hq)).mp
    (hprime.dvd_of_dvd_pow hpq)
  exact hcuts p (heq.symm ▸ hq)

end W91.CheckpointPowerCertificate
