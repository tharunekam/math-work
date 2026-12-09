import Positive
import SixInfiniteFamilies
import Mathlib.Tactic.LinearCombination

namespace A154258.MaximumCommonPrime
open A154258.SeparatedProgressions

/-- Six odd inputs can have the same prescribed odd prime in the original
representation, with the whole progression in its residue p+2 modulo M.
Both its initial value and its common difference can be arbitrarily large. -/
theorem six_in_prime_plus_two_class (M : ℕ) (positive : 0 < M)
    (p : ℕ) (prime : p.Prime) (odd : Odd p) (L : ℕ) :
    ∃ x d : ℕ, L < x ∧ L < d ∧ M ∣ d ∧
      ∀ i : Fin 6, (x + i.val * d) ≡ p + 2 [MOD M] ∧
        Odd (x + i.val * d) ∧ Witness (x + i.val * d) p := by
  let T := 2*M
  have tpos : T ≠ 0 := Nat.mul_ne_zero (by decide) positive.ne'
  obtain ⟨e, he, per⟩ := A154258.fib_period_multiple T tpos
  let K := e*(L+3)
  let j := K-2
  have large : L+3 ≤ K := Nat.le_mul_of_pos_left _ he
  have relation : K = j+2 := by dsimp [j]; omega
  have ret (q i : ℕ) : (Nat.fib (q*K+i) : ZMod T) = (Nat.fib i : ZMod T) := by
    rw [show q*K+i = i+e*(q*(L+3)) by dsimp [K]; ring]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (per _ _)
  have hz3 : (Nat.fib (3*j+6) : ZMod T) = 0 := by
    simpa only [show 3*j+6 = 3*K+0 by omega, Nat.fib_zero, Nat.cast_zero] using ret 3 0
  have ho3 : (Nat.fib (3*j+7) : ZMod T) = 1 := by
    simpa only [show 3*j+7 = 3*K+1 by omega, Nat.fib_one, Nat.cast_one] using ret 3 1
  have hz6 : (Nat.fib (6*j+12) : ZMod T) = 0 := by
    simpa only [show 6*j+12 = 6*K+0 by omega, Nat.fib_zero, Nat.cast_zero] using ret 6 0
  have ho6 : (Nat.fib (6*j+13) : ZMod T) = 1 := by
    simpa only [show 6*j+13 = 6*K+1 by omega, Nat.fib_one, Nat.cast_one] using ret 6 1
  have recurrence (n : ℕ) : (Nat.fib (n+2) : ZMod T) =
      (Nat.fib n : ZMod T) + Nat.fib (n+1) := by rw [Nat.fib_add_two, Nat.cast_add]
  have u := recurrence (3*j+4)
  have v := recurrence (3*j+5)
  change (Nat.fib (3*j+6) : ZMod T) = (Nat.fib (3*j+4) : ZMod T) + Nat.fib (3*j+5) at u
  change (Nat.fib (3*j+7) : ZMod T) = (Nat.fib (3*j+5) : ZMod T) + Nat.fib (3*j+6) at v
  rw [hz3] at u
  rw [ho3, hz3, add_zero] at v
  have small : (Nat.fib (3*j+4) : ZMod T) = -1 := by linear_combination -u + v
  have w := recurrence (6*j+11)
  change (Nat.fib (6*j+13) : ZMod T) = (Nat.fib (6*j+11) : ZMod T) + Nat.fib (6*j+12) at w
  rw [ho6, hz6, add_zero] at w
  have big : (Nat.fib (6*j+11) : ZMod T) = 1 := w.symm
  have mT : M ∣ T := dvd_mul_left M 2
  have twoT : 2 ∣ T := dvd_mul_right 2 M
  refine ⟨p + start 1 j, step 1 j, ?_, ?_, ?_, ?_⟩
  · change L < p + (Nat.fib (6*j+11) + Nat.fib (3*j+4)^2)
    have lo : 6*j+11 ≤ Nat.fib (6*j+11) := Nat.le_fib_self (by omega)
    omega
  · change L < Nat.fib (6*j+12)
    have lo : 6*j+12 ≤ Nat.fib (6*j+12) := Nat.le_fib_self (by omega)
    omega
  · change M ∣ Nat.fib (6*j+12)
    exact dvd_trans mT ((ZMod.natCast_eq_zero_iff _ _).mp hz6)
  · intro i
    have congruent : (p + start 1 j + i.val * step 1 j) ≡ p+2 [MOD T] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      change ((p + (Nat.fib (6*j+11) + Nat.fib (3*j+4)^2) + i.val*Nat.fib (6*j+12) : ℕ) : ZMod T) =
        ((p + 2 : ℕ) : ZMod T)
      push_cast
      rw [big, small, hz6]
      ring
    refine ⟨congruent.of_dvd mT, ?_, six_genuine 1 j p prime odd i⟩
    apply Nat.odd_iff.mpr
    have last : (p+2)%2 = 1 := by have h := Nat.odd_iff.mp odd; omega
    have parity : (p + start 1 j + i.val * step 1 j) % 2 = (p+2) % 2 :=
      congruent.of_dvd twoT
    exact parity.trans last

/-- In each residue class of the form a+2 with a coprime to the modulus,
such six-term progressions exist for arbitrarily large common primes. -/
theorem arbitrarily_large_common_prime_in_class (M a : ℕ) (positive : 0 < M)
    (coprime : a.Coprime M) (P L : ℕ) :
    ∃ p x d : ℕ, P < p ∧ p.Prime ∧ Odd p ∧ p ≡ a [MOD M] ∧
      L < x ∧ L < d ∧ M ∣ d ∧ ∀ i : Fin 6,
        (x + i.val*d) ≡ a+2 [MOD M] ∧ Odd (x + i.val*d) ∧ Witness (x + i.val*d) p := by
  obtain ⟨p, hp, prime, ha⟩ := Nat.forall_exists_prime_gt_and_modEq (P+2) positive.ne' coprime
  have odd : Odd p := prime.odd_of_ne_two (by omega)
  obtain ⟨x, d, hx, hd, div, terms⟩ := six_in_prime_plus_two_class M positive p prime odd L
  refine ⟨p,x,d,by omega,prime,odd,ha,hx,hd,div,?_⟩
  intro i
  obtain ⟨hc,ho,hw⟩ := terms i
  exact ⟨hc.trans (ha.add_right 2),ho,hw⟩

#print axioms six_in_prime_plus_two_class
#print axioms arbitrarily_large_common_prime_in_class
end A154258.MaximumCommonPrime
