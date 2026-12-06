import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1
import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1

/-! Exact ranks from the signed special-leaf congruences for the counterexample of
Khai-Hoan Nguyen-Dang to Zhi-Wei Sun’s A247824 conjecture. The component
identities build on the prime-count certificates of @tushargupta-hy and the
registered reductions of @VestigeClub. The modulus exceeds both arguments. -/

namespace W844.EndpointCounts
open Finset ArithmeticFunction

theorem exact3 (hq : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1.H1) (hc : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1.H2)
    (hm : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1.H3) (hid : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1.H4) :
    Nat.primeCounting 11092009835083 = 382482495196 := by
  let inner : ℕ → ℤ := fun r => ∑ j ∈ (Icc 1 22301).filter (fun (j : ℕ) => Squarefree j ∧ ∀ q ∈ j.primeFactors, r < q ∧ q < 22301+1),
      if 22301 < j*r then moebius j * (((Icc 1 (11092009835083/(j*r))).filter (fun t => ∀ m < r, 2 ≤ m → ¬ m ∣ t)).card : ℤ) else 0
  let q := (∑ p ∈ (Ico (22301+1) 3330467).filter Nat.Prime, (Nat.primeCounting (11092009835083/p) : ℤ))
  let c := (∑ r ∈ (Icc 1825 22301).filter Nat.Prime, inner r)
  let m := (∑ r ∈ (Ico 17 1825).filter Nat.Prime, inner r)
  change q = 272207163267 at hq
  change c = (-36839395577 : ℤ) at hc
  change m % 70368744177663 = 69840251666854 at hm
  change ((Nat.primeCounting 11092009835083 : ℤ) + q + m + c) % 70368744177663 = 89357752077 at hid
  have hb : Nat.primeCounting 11092009835083 ≤ 11092009835083+1 := by apply Nat.count_le
  omega

theorem fromIntervals3 (hq : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1.H1) (hc : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1.H2)
    (h1 : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1) (h2 : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2)
    (h3 : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3) (h4 : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1.H4)
    (hid : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1.H4) :
    Nat.primeCounting 11092009835083 = 382482495196 :=
  exact3 hq hc (OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1.main h1 h2 h3 h4) hid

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

theorem fromIntervals4 (hq : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1.H1) (hc : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1.H2)
    (h1 : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1) (h2 : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2)
    (h3 : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1.H3) (h4 : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1.H4)
    (hid : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1.H4) :
    Nat.primeCounting 30110134441897 = 1003670521508 :=
  exact4 hq hc (OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1.main h1 h2 h3 h4) hid

end W844.EndpointCounts

#print axioms W844.EndpointCounts.fromIntervals3
#print axioms W844.EndpointCounts.fromIntervals4
