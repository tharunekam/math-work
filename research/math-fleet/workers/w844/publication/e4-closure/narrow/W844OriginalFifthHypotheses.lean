module
public import W844ResiduePrime
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

@[expose] public section

/-! The four propositions are the verbatim H1, H2, H3 and H4 definitions of registered reduction blob 58259404c898148cc8ff9c4b7ca1b8c72705f553; this isolated module reuses the propositions on a public-import dependency graph. -/

-- Credit: @tharunekam computed the absolute prime-count certificates.
-- The segmented sieve and modular identities are due to @tushargupta-hy
-- (#167887, #168753, #188865). @VestigeClub supplied the endpoint reduction
-- for the counterexample found by Khai-Hoan Nguyen-Dang.

namespace W844OriginalFifthHypotheses
open Finset ArithmeticFunction

/-- Quotient contribution in the prime-counting formula. -/
def H1 : Prop := (∑ p ∈ (Ico (31110+1) 5487271).filter Nat.Prime, (Nat.primeCounting (30110134441897/p) : ℤ)) = 714256494025

/-- Contribution from the large prime factors of special leaves. -/
def H2 : Prop :=
  let inner : ℕ → ℤ := fun r => ∑ j ∈ (Icc 1 31110).filter (fun (j : ℕ) => Squarefree j ∧ ∀ q ∈ j.primeFactors, r < q ∧ q < 31110+1),
      if 31110 < j*r then moebius j * (((Icc 1 (30110134441897/(j*r))).filter (fun t => ∀ m < r, 2 ≤ m → ¬ m ∣ t)).card : ℤ) else 0
  (∑ r ∈ (Icc 2343 31110).filter Nat.Prime, inner r) = (-97253575919 : ℤ)

/-- Residue of the middle special-leaf contribution. -/
def H3 : Prop :=
  let inner : ℕ → ℤ := fun r => ∑ j ∈ (Icc 1 31110).filter (fun (j : ℕ) => Squarefree j ∧ ∀ q ∈ j.primeFactors, r < q ∧ q < 31110+1),
      if 31110 < j*r then moebius j * (((Icc 1 (30110134441897/(j*r))).filter (fun t => ∀ m < r, 2 ≤ m → ¬ m ∣ t)).card : ℤ) else 0
  (∑ r ∈ (Ico 17 2343).filter Nat.Prime, inner r) % 70368744177663 = 68956720395337

/-- The ordinary leaves and the contributions from prime factors below 17. -/
def H4 : Prop :=
  let inner : ℕ → ℤ := fun r => ∑ j ∈ (Icc 1 31110).filter (fun (j : ℕ) => Squarefree j ∧ ∀ q ∈ j.primeFactors, r < q ∧ q < 31110+1),
      if 31110 < j*r then moebius j * (((Icc 1 (30110134441897/(j*r))).filter (fun t => ∀ m < r, 2 ≤ m → ¬ m ∣ t)).card : ℤ) else 0
  ((Nat.primeCounting 30110134441897 : ℤ) + (∑ p ∈ (Ico (31110+1) 5487271).filter Nat.Prime, (Nat.primeCounting (30110134441897/p) : ℤ)) + (∑ r ∈ (Ico 17 2343).filter Nat.Prime, inner r) + (∑ r ∈ (Icc 2343 31110).filter Nat.Prime, inner r)) % 70368744177663 = 208649657288

theorem exact_count (hq : H1) (hc : H2) (hm : H3) (hid : H4) :
    Nat.primeCounting 30110134441897 = 1003670521508 := by
  let inner : ℕ → ℤ := fun r => ∑ j ∈ (Icc 1 31110).filter (fun (j : ℕ) => Squarefree j ∧ ∀ q ∈ j.primeFactors, r < q ∧ q < 31110+1),
      if 31110 < j*r then moebius j * (((Icc 1 (30110134441897/(j*r))).filter (fun t => ∀ m < r, 2 ≤ m → ¬ m ∣ t)).card : ℤ) else 0
  let q := (∑ p ∈ (Ico (31110+1) 5487271).filter Nat.Prime, (Nat.primeCounting (30110134441897/p) : ℤ))
  let c := (∑ r ∈ (Icc 2343 31110).filter Nat.Prime, inner r)
  let m := (∑ r ∈ (Ico 17 2343).filter Nat.Prime, inner r)
  change q = 714256494025 at hq
  change c = (-97253575919 : ℤ) at hc
  change m % 70368744177663 = 68956720395337 at hm
  change ((Nat.primeCounting 30110134441897 : ℤ) + q + m + c) % 70368744177663 = 208649657288 at hid
  exact W844FifthArithmeticWitness.prime_count_from_residues q m c hq hc hm hid

end W844OriginalFifthHypotheses
#print axioms W844OriginalFifthHypotheses.exact_count
