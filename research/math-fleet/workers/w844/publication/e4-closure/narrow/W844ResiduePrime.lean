module
public import Mathlib.NumberTheory.PrimeCounting

@[expose] public section

/-! Integer arithmetic shared by the fifth registered A247824 endpoint. The four hypotheses are precisely the numeric data supplied by the existing prime-sum, middle-sum and modular-identity files. -/
namespace W844FifthArithmeticWitness

theorem resolve (n : Nat) (q m c : Int)
    (bound : n ≤ 30110134441897 + 1)
    (primeSum : q = 714256494025)
    (largeSum : c = -97253575919)
    (middleRemainder : m % 70368744177663 = 68956720395337)
    (combined : (Int.ofNat n + q + m + c) % 70368744177663 = 208649657288) :
    n = 1003670521508 := by
  subst q
  subst c
  let modulus : Int := 70368744177663
  let sumP : Int := 714256494025
  let sumC : Int := -97253575919
  let middle : Int := 68956720395337
  let answer : Int := 1003670521508
  have middleEq : m % modulus = middle % modulus := middleRemainder
  have forward := Int.add_emod_eq_add_emod_right sumC
    (Int.add_emod_eq_add_emod_left (Int.ofNat n + sumP) middleEq)
  have known : (208649657288 : Int) =
      (answer + sumP + middle + sumC) % modulus := by decide
  have same : (Int.ofNat n + sumP + middle + sumC) % modulus =
      (answer + sumP + middle + sumC) % modulus :=
    forward.symm.trans (combined.trans known)
  have same2 := (Int.emod_add_cancel_right sumC).mp same
  have same1 := (Int.emod_add_cancel_right middle).mp same2
  have same0 := (Int.emod_add_cancel_right sumP).mp same1
  have hn : Int.ofNat n < modulus := Int.ofNat_lt.mpr
    (Nat.lt_of_le_of_lt bound (by decide : 30110134441897 + 1 < 70368744177663))
  have h := (Int.emod_eq_of_lt (Int.natCast_nonneg n) hn).symm.trans same0
  exact Int.ofNat.inj (h.trans (by decide : answer % modulus = Int.ofNat 1003670521508))

theorem sum_of_four_windows :
    (-385654186178 : Int) - 407963511100 - 541386292571 - 77019792477 =
      -1412023782326 := by decide

theorem window_sum_remainder : (-1412023782326 : Int) % 70368744177663 =
    68956720395337 := by decide

theorem prime_count_from_residues (q m c : Int)
    (primeSum : q = 714256494025)
    (largeSum : c = -97253575919)
    (middleRemainder : m % 70368744177663 = 68956720395337)
    (combined : ((Nat.primeCounting 30110134441897 : Int) + q + m + c) %
      70368744177663 = 208649657288) :
    Nat.primeCounting 30110134441897 = 1003670521508 :=
  resolve _ q m c (by apply Nat.count_le) primeSum largeSum middleRemainder combined

end W844FifthArithmeticWitness

#print axioms W844FifthArithmeticWitness.resolve
#print axioms W844FifthArithmeticWitness.sum_of_four_windows
#print axioms W844FifthArithmeticWitness.window_sum_remainder

#print axioms W844FifthArithmeticWitness.prime_count_from_residues
