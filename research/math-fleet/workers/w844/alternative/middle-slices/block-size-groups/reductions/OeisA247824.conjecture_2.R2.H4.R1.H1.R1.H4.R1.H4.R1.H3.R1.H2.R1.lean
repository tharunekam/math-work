import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1

/-!
@tushargupta-hy developed the special-leaf sieve used by @VestigeClub's reduction of
Khai-Hoan Nguyen-Dang's counterexample. @tharunekam separated the two consecutive
sieve block sizes, preserving the original clipping convention and signed terms.
-/

open Finset ArithmeticFunction

namespace OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1

/-- Exact signed contribution through the last smaller sieve block. -/
def H1 : Prop :=
  let part : ℕ → ℤ := fun a =>
    let signed : ℕ → ℤ → ℕ := fun p z =>
      ∑ j ∈ (Ico (31110 / p + 1) (31110 + 1)).filter
          (fun j => (Squarefree j ∧ moebius j = z) ∧ ∀ q ∈ j.primeFactors, p < q),
        ((range (min ((30110134441897 / p / j + 1) / 2) a)).filter
          (fun i => ∀ m < p, 2 ≤ m → ¬ m ∣ (2 * i + 1))).card
    ∑ p ∈ (Ico 17 2343).filter Nat.Prime, ((signed p 1 : ℤ) - signed p (-1))
  part 8388608 = part 4718592 + (-122227340294 : ℤ)

/-- Exact signed contribution of the remaining larger sieve blocks. -/
def H2 : Prop :=
  let part : ℕ → ℤ := fun a =>
    let signed : ℕ → ℤ → ℕ := fun p z =>
      ∑ j ∈ (Ico (31110 / p + 1) (31110 + 1)).filter
          (fun j => (Squarefree j ∧ moebius j = z) ∧ ∀ q ∈ j.primeFactors, p < q),
        ((range (min ((30110134441897 / p / j + 1) / 2) a)).filter
          (fun i => ∀ m < p, 2 ≤ m → ¬ m ∣ (2 * i + 1))).card
    ∑ p ∈ (Ico 17 2343).filter Nat.Prime, ((signed p 1 : ℤ) - signed p (-1))
  part 26214400 = part 8388608 + (-285736170806 : ℤ)

theorem main : H1 → H2 → OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro first second
  let part : ℕ → ℤ := fun a =>
    let signed : ℕ → ℤ → ℕ := fun p z =>
      ∑ j ∈ (Ico (31110 / p + 1) (31110 + 1)).filter
          (fun j => (Squarefree j ∧ moebius j = z) ∧ ∀ q ∈ j.primeFactors, p < q),
        ((range (min ((30110134441897 / p / j + 1) / 2) a)).filter
          (fun i => ∀ m < p, 2 ≤ m → ¬ m ∣ (2 * i + 1))).card
    ∑ p ∈ (Ico 17 2343).filter Nat.Prime, ((signed p 1 : ℤ) - signed p (-1))
  change part 8388608 = part 4718592 + (-122227340294 : ℤ) at first
  change part 26214400 = part 8388608 + (-285736170806 : ℤ) at second
  change part 26214400 = part 4718592 + (-407963511100 : ℤ)
  omega

end OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1
