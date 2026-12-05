import ModularGapFactorBudget
import Mathlib.NumberTheory.LSeries.PrimesInAP

set_option autoImplicit false

namespace A154258.ModularGap.Arithmetic

open Nat

/-- A prime progression for one common Fibonacci shift, through one prescribed target residue. -/
theorem actual_primes_of_avoidance (M r h : ℕ) (hM : 0 < M)
    (avoid : ∀ q ∈ M.primeFactors, (h : ZMod q) ≠ (r : ZMod q)) :
    ∀ threshold : ℕ, ∃ p > threshold, p.Prime ∧ p+h ≡ r [MOD M] := by
  let addr := r+h*(M-1)
  have hs : addr+h=r+h*M := by
    have hsucc : M-1+1=M := by omega
    dsimp [addr]
    calc
      _ = r+h*(M-1+1) := by ring
      _ = _ := by rw [hsucc]
  have hc : addr.Coprime M := by
    apply Nat.coprime_of_dvd
    intro q hq haddr hmod
    apply avoid q (hq.mem_primeFactors hmod (by omega))
    have e := congrArg (fun n : ℕ => (n : ZMod q)) hs
    have zeroAddr := (ZMod.natCast_eq_zero_iff addr q).mpr haddr
    have zeroM := (ZMod.natCast_eq_zero_iff M q).mpr hmod
    simpa only [Nat.cast_add, Nat.cast_mul, zeroAddr, zeroM, zero_add, mul_zero, add_zero] using e
  have hmod : addr+h ≡ r [MOD M] := by
    rw [hs]
    exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)
  intro threshold
  obtain ⟨p,hgt,hp,hprog⟩ := Nat.forall_exists_prime_gt_and_modEq threshold (by omega : M ≠ 0) hc
  exact ⟨p,hgt,hp,(hprog.add_right h).trans hmod⟩

theorem represented_class_of_block {l M : ℕ} (hl : l.Prime) (hsix : 6 < l)
    (hM : 0 < M) (hblock : 2*M.primeFactors.card + 1 ≤ l)
    (rank : ∀ q ∈ M.primeFactors, ∀ d, q ∣ fib d → l ∣ d) (a t r : ℕ) :
    ∃ j < 2*M.primeFactors.card + 1, ∀ threshold : ℕ,
      ∃ p > threshold, p.Prime ∧ p+fib (a+6*j)+fib t^2 ≡ r [MOD M] := by
  obtain ⟨j,hj,avoid⟩ := simultaneous_avoidance hl hsix M.primeFactors
    (fun _ hq => (Nat.mem_primeFactors.mp hq).1) rank a t r
    (2*M.primeFactors.card+1) hblock (by omega)
  refine ⟨j,hj,?_⟩
  have hs : ∀ q ∈ M.primeFactors, ((fib (a+6*j)+fib t^2 : ℕ) : ZMod q) ≠ (r : ZMod q) := by
    intro q hq
    simpa only [Nat.cast_add, Nat.cast_pow] using avoid q hq
  simpa only [Nat.add_assoc] using actual_primes_of_avoidance M r (fib (a+6*j)+fib t^2) hM hs

/-- Every residue of F_l, l prime at least seven, contains arbitrarily large
actual representations with a single chosen squared index and ordinary index class mod six. -/
theorem every_prime_index_class {l : ℕ} (hl : l.Prime) (hsix : 6 < l) (a t r : ℕ) :
    ∃ j < 2*(fib l).primeFactors.card + 1, ∀ threshold : ℕ,
      ∃ p > threshold, p.Prime ∧ p+fib (a+6*j)+fib t^2 ≡ r [MOD fib l] := by
  refine represented_class_of_block (M:=fib l) hl hsix (Nat.fib_pos.mpr (by omega)) (prime_block_long_enough hl hsix) ?_ a t r
  intro q hq d hd
  obtain ⟨hp,hql,_⟩ := Nat.mem_primeFactors.mp hq
  exact prime_index_dvd_of_common_zero hp hl hql hd

/-- The same universal class occupancy for the doubled prime index. -/
theorem every_double_prime_index_class {l : ℕ} (hl : l.Prime) (hsix : 6 < l) (a t r : ℕ) :
    ∃ j < 2*(fib (2*l)).primeFactors.card + 1, ∀ threshold : ℕ,
      ∃ p > threshold, p.Prime ∧ p+fib (a+6*j)+fib t^2 ≡ r [MOD fib (2*l)] := by
  refine represented_class_of_block (M:=fib (2*l)) hl hsix (Nat.fib_pos.mpr (by omega)) (double_prime_block_long_enough hl hsix) ?_ a t r
  intro q hq d hd
  obtain ⟨hp,hql,_⟩ := Nat.mem_primeFactors.mp hq
  exact double_prime_index_dvd_of_common_zero hp hl hql hd

#print axioms actual_primes_of_avoidance
#print axioms represented_class_of_block
#print axioms every_prime_index_class
#print axioms every_double_prime_index_class

end A154258.ModularGap.Arithmetic
