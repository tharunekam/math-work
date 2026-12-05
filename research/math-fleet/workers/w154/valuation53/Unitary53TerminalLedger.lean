import Unitary53TerminalPaths
import SeedForestUnitaryInput
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorial.BigOperators

/-! Exact valuation accounting for the repeated-53 terminal inequality. -/
namespace Unitary53TerminalLedger

open scoped BigOperators
open Unitary53TerminalPaths (ordinary terminals potential weight)

private theorem ordinary_eq (n : ℕ) : ordinary n = SeedForestUnitaryInput.simplePrimes n := by
  ext p
  simp only [ordinary, SeedForestUnitaryInput.simplePrimes, Finset.mem_filter, Finset.mem_erase]
  tauto

private theorem prime53 : Nat.Prime 53 := by decide

/-- The binary unitary component contributes at most one more factor of 53 than its exponent. -/
theorem binary_multiplicity (a : ℕ) (apos : 0 < a) :
    (2^a+1).factorization 53 ≤ 1 + a.factorization 53 := by
  by_cases dv : 53 ∣ 2^a+1
  · let t := 2*(a/52)+1
    have ot : Odd t := ⟨a/52, rfl⟩
    have rem := (SeedForestAllocation.first_seed_53_iff a).mp dv
    have atForm : a = 26*t := by dsimp [t]; omega
    have tdiv : t ∣ a := ⟨26, by rw [atForm, Nat.mul_comm]⟩
    have tpos : 0 < t := by dsimp [t]; omega
    have lim := ((Nat.factorization_le_iff_dvd tpos.ne' apos.ne').mpr tdiv) 53
    have base : (53 : ℕ) ∣ 2^26+1 := by decide +kernel
    have once : (2^26+1).factorization 53 = 1 := by
      have low := (prime53.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp base
      have up : ¬2 ≤ (2^26+1).factorization 53 := fun ge =>
        (by decide +kernel : ¬(53 : ℕ)^2 ∣ 2^26+1)
          ((prime53.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr ge)
      omega
    letI : Fact (Nat.Prime 53) := ⟨prime53⟩
    have avoid : ¬ (53 : ℕ) ∣ 2^26 := fun h =>
      (by decide : ¬(53 : ℕ) ∣ 2) (prime53.dvd_of_dvd_pow h)
    have lifted := padicValNat.pow_add_pow (x := (2 : ℕ)^26) (y := 1)
      (prime53.odd_of_ne_two (by decide)) base avoid ot
    simp only [one_pow, ← pow_mul] at lifted
    have eq : (2^a+1).factorization 53 = 1 + t.factorization 53 := by
      rw [Nat.factorization_def _ prime53] at once
      rw [Nat.factorization_def _ prime53, Nat.factorization_def _ prime53, atForm, lifted, once]
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd dv]
    exact Nat.zero_le _

variable {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
  (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)

include h unique in
/-- An upper bound for the ordinary primes also bounds the binary exponent. -/
theorem binary_exponent_bound {P : ℕ} (bound : ∀ p ∈ ordinary n, p ≤ P)
    (apos : 0 < padicValNat 2 n) : padicValNat 2 n ≤ P := by
  let S := SeedForestUnitaryInput.simplePrimes n
  have prime (p : ℕ) (hp : p ∈ S) := ((SeedForestUnitaryInput.mem_simple h.2.ne').mp hp).1
  have away (p : ℕ) (hp : p ∈ S) := ((SeedForestUnitaryInput.mem_simple h.2.ne').mp hp).2.2.1
  have total := SeedForestUnitaryInput.internal_two_total S _ _ apos prime away
    (SeedForestUnitaryInput.balance h unique)
  have sub : S ⊆ Finset.range (P+1) := by
    intro p hp
    have hm : p ∈ ordinary n := by rw [ordinary_eq]; exact hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (bound p hm))
  have div : (∏ p ∈ S, p+1) ∣ (P+1).factorial := by
    rw [Nat.factorial_eq_prod_range_add_one]
    exact Finset.prod_dvd_prod_of_subset _ _ (fun p => p+1) sub
  have nz : (∏ p ∈ S, p+1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have le := ((Nat.factorization_le_iff_dvd nz (Nat.factorial_pos _).ne').mpr div) 2
  rw [SeedForestSuppliers.product_exponent (fun p (_ : p ∈ S) => Nat.succ_pos p),
      total, Nat.factorization_def _ Nat.prime_two] at le
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have small := padicValNat_factorial_lt_of_ne_zero 2 (Nat.succ_ne_zero P)
  omega

include h unique in
/-- All of the 53-adic multiplicity comes from the binary component and the ordinary successors. -/
theorem exact_balance : n.factorization 53 =
    (2^(padicValNat 2 n)+1).factorization 53 + ∑ p ∈ ordinary n, weight p := by
  classical
  let S := SeedForestUnitaryInput.simplePrimes n
  let a := padicValNat 2 n
  let e := n.factorization 53
  have prime (p : ℕ) (hp : p ∈ S) := ((SeedForestUnitaryInput.mem_simple h.2.ne').mp hp).1
  have away (p : ℕ) (hp : p ∈ S) := ((SeedForestUnitaryInput.mem_simple h.2.ne').mp hp).2.2.2
  have clear : ¬(53 : ℕ) ∣ 53^e+1 := by
    cases e with
    | zero => decide
    | succ k =>
      intro hd
      exact prime53.not_dvd_one (by simpa using Nat.dvd_sub hd (dvd_pow_self 53 (Nat.succ_ne_zero k)))
  have clearTwo : ¬(53 : ℕ) ∣ 2^(a+1) := fun d =>
    (by decide : ¬(53 : ℕ) ∣ 2) (prime53.dvd_of_dvd_pow d)
  have empty : (∑ p ∈ S, p.factorization 53) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    exact fun d => away p hp ((Nat.prime_dvd_prime_iff_eq prime53 (prime p hp)).mp d).symm
  have rp : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (prime p hp).ne_zero
  have lp : (∏ p ∈ S, p+1) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have eq := congrArg (fun x : ℕ => x.factorization 53) (SeedForestUnitaryInput.balance h unique)
  change ((2^a+1)*(53^e+1)*(∏ p ∈ S, p+1)).factorization 53 =
    (2^(a+1)*53^e*(∏ p ∈ S, p)).factorization 53 at eq
  rw [Nat.factorization_mul (by positivity) lp, Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd clear, add_zero,
    SeedForestSuppliers.product_exponent (fun p (_ : p ∈ S) => Nat.succ_pos p),
    Nat.factorization_mul (by positivity) rp, Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd clearTwo, zero_add,
    Nat.factorization_pow_self prime53] at eq
  have rsum : (∏ p ∈ S, p).factorization 53 = ∑ p ∈ S, p.factorization 53 :=
    SeedForestSuppliers.product_exponent (fun p hp => (prime p hp).pos) 53
  rw [rsum, empty, add_zero] at eq
  simpa only [ordinary_eq, weight] using eq.symm

include h unique in
/-- The complete 53-adic exponent is at most the binary allowance and the terminal capacities. -/
theorem total_capacity {P : ℕ} (bound : ∀ p ∈ ordinary n, p ≤ P)
    (apos : 0 < padicValNat 2 n) :
    n.factorization 53 ≤ 1 + Nat.log 53 (P+1) +
      ∑ p ∈ terminals n, (Nat.log 53 (P+1) - potential p + weight p) := by
  have aP := binary_exponent_bound h unique bound apos
  have upper := binary_multiplicity (padicValNat 2 n) apos
  have logs : (padicValNat 2 n).factorization 53 ≤ Nat.log 53 (P+1) := by
    rw [Nat.factorization_def _ prime53]
    exact (padicValNat_le_nat_log _).trans (Nat.log_mono_right (by omega))
  have term := Unitary53TerminalPaths.terminal_bound h unique (Nat.log 53 (P+1))
    (fun p hp => Nat.log_mono_right (Nat.succ_le_succ (bound p hp)))
  rw [exact_balance h unique]
  omega

end Unitary53TerminalLedger
