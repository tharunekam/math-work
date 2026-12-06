import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1

/-! Exact prime count from the four previously verified arithmetic contributions to the counterexample of Khai-Hoan Nguyen-Dang. The sieve and modular identities are due to @tushargupta-hy, and the registered endpoint reduction is due to @VestigeClub. -/

namespace W844Fifth
open Finset ArithmeticFunction

theorem exact4 (hq : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1.H1) (hc : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1.H2)
    (hm : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1.H3) (hid : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1.H4) :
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
  have hb : Nat.primeCounting 30110134441897 ≤ 30110134441897+1 := by apply Nat.count_le
  omega

end W844Fifth

#print axioms W844Fifth.exact4
