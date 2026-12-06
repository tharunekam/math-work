import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1
import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1
import Mathlib.Tactic.Ring

/-!
Conditional algebraic consequences of the enrolled W844 endpoint reductions.
@tushargupta-hy supplied the special-leaf identities and segmented sieve.
@VestigeClub supplied the endpoint reduction for Khai-Hoan Nguyen-Dang's
counterexample. @tharunekam provided the quotient and contribution counts.
-/

namespace W844.MiddleFromPrimeCount

private theorem recoverMiddle (p q m c modulus total residue : ℤ)
    (balance : (p + q + m + c) % modulus = total)
    (value : (total - (p + q + c) % modulus) % modulus = residue) :
    m % modulus = residue := by
  calc
    m % modulus = ((p + q + m + c) - (p + q + c)) % modulus :=
      congrArg (fun z : ℤ => z % modulus) (by ring)
    _ = ((p + q + m + c) % modulus - (p + q + c) % modulus) % modulus :=
      Int.sub_emod _ _ _
    _ = residue := by rw [balance]; exact value

open Finset ArithmeticFunction

section
open OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1

/-- Recover the middle residue at 11092009835083 from its exact prime count and the three enrolled component statements. -/
theorem endpoint3 (hp : Nat.primeCounting 11092009835083 = 382482495196)
    (hq : H1) (hc : H2) (balance : H4) : H3 := by
  let inner : ℕ → ℤ := fun r => ∑ j ∈ (Icc 1 22301).filter (fun (j : ℕ) => Squarefree j ∧ ∀ q ∈ j.primeFactors, r < q ∧ q < 22301+1),
      if 22301 < j*r then moebius j * (((Icc 1 (11092009835083/(j*r))).filter (fun t => ∀ m < r, 2 ≤ m → ¬ m ∣ t)).card : ℤ) else 0
  let q := (∑ p ∈ (Ico (22301+1) 3330467).filter Nat.Prime, (Nat.primeCounting (11092009835083/p) : ℤ))
  let c := (∑ r ∈ (Icc 1825 22301).filter Nat.Prime, inner r)
  let m := (∑ r ∈ (Ico 17 1825).filter Nat.Prime, inner r)
  change q = 272207163267 at hq
  change c = (-36839395577 : ℤ) at hc
  change m % 70368744177663 = 69840251666854
  change ((Nat.primeCounting 11092009835083 : ℤ) + q + m + c) % 70368744177663 = 89357752077 at balance
  rw [hp, hq, hc] at balance
  exact recoverMiddle 382482495196 272207163267 m (-36839395577) 70368744177663
    89357752077 69840251666854 balance (by decide)

end

section
open OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1

/-- Recover the middle residue at 30110134441897 from its exact prime count and the three enrolled component statements. -/
theorem endpoint4 (hp : Nat.primeCounting 30110134441897 = 1003670521508)
    (hq : H1) (hc : H2) (balance : H4) : H3 := by
  let inner : ℕ → ℤ := fun r => ∑ j ∈ (Icc 1 31110).filter (fun (j : ℕ) => Squarefree j ∧ ∀ q ∈ j.primeFactors, r < q ∧ q < 31110+1),
      if 31110 < j*r then moebius j * (((Icc 1 (30110134441897/(j*r))).filter (fun t => ∀ m < r, 2 ≤ m → ¬ m ∣ t)).card : ℤ) else 0
  let q := (∑ p ∈ (Ico (31110+1) 5487271).filter Nat.Prime, (Nat.primeCounting (30110134441897/p) : ℤ))
  let c := (∑ r ∈ (Icc 2343 31110).filter Nat.Prime, inner r)
  let m := (∑ r ∈ (Ico 17 2343).filter Nat.Prime, inner r)
  change q = 714256494025 at hq
  change c = (-97253575919 : ℤ) at hc
  change m % 70368744177663 = 68956720395337
  change ((Nat.primeCounting 30110134441897 : ℤ) + q + m + c) % 70368744177663 = 208649657288 at balance
  rw [hp, hq, hc] at balance
  exact recoverMiddle 1003670521508 714256494025 m (-97253575919) 70368744177663
    208649657288 68956720395337 balance (by decide)

end

end W844.MiddleFromPrimeCount

#print axioms W844.MiddleFromPrimeCount.endpoint3
#print axioms W844.MiddleFromPrimeCount.endpoint4
