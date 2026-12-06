import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1

/-! Khai-Hoan Nguyen-Dang found the counterexample. The segmented sieve is due to @tushargupta-hy, and the endpoint reduction to @VestigeClub. @tharunekam computed the consecutive signed intervals below. -/

open Finset ArithmeticFunction

namespace OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1

/-- Contribution of the first fifteen signed checkpoint equations. -/
def H1 : Prop :=
  let part : ℕ → ℤ := fun a =>
    let signed : ℕ → ℤ → ℕ := fun p z =>
      ∑ j ∈ (Ico (31110 / p + 1) (31110 + 1)).filter
          (fun j => (Squarefree j ∧ moebius j = z) ∧ ∀ q ∈ j.primeFactors, p < q),
        ((range (min ((30110134441897 / p / j + 1) / 2) a)).filter
          (fun i => ∀ m < p, 2 ≤ m → ¬ m ∣ (2 * i + 1))).card
    ∑ p ∈ (Ico 17 2343).filter Nat.Prime, ((signed p 1 : ℤ) - signed p (-1))
  part 983040 = (-146757194547 : ℤ)

/-- Contribution of the last 32,768-position checkpoint. -/
def H2 : Prop :=
  let part : ℕ → ℤ := fun a =>
    let signed : ℕ → ℤ → ℕ := fun p z =>
      ∑ j ∈ (Ico (31110 / p + 1) (31110 + 1)).filter
          (fun j => (Squarefree j ∧ moebius j = z) ∧ ∀ q ∈ j.primeFactors, p < q),
        ((range (min ((30110134441897 / p / j + 1) / 2) a)).filter
          (fun i => ∀ m < p, 2 ≤ m → ¬ m ∣ (2 * i + 1))).card
    ∑ p ∈ (Ico 17 2343).filter Nat.Prime, ((signed p 1 : ℤ) - signed p (-1))
  part 1048576 = part 983040 + (-7005722071 : ℤ)

/-- Contribution of the two first four-block checkpoints of length 65,536. -/
def H3 : Prop :=
  let part : ℕ → ℤ := fun a =>
    let signed : ℕ → ℤ → ℕ := fun p z =>
      ∑ j ∈ (Ico (31110 / p + 1) (31110 + 1)).filter
          (fun j => (Squarefree j ∧ moebius j = z) ∧ ∀ q ∈ j.primeFactors, p < q),
        ((range (min ((30110134441897 / p / j + 1) / 2) a)).filter
          (fun i => ∀ m < p, 2 ≤ m → ¬ m ∣ (2 * i + 1))).card
    ∑ p ∈ (Ico 17 2343).filter Nat.Prime, ((signed p 1 : ℤ) - signed p (-1))
  part 1572864 = part 1048576 + (-49514606150 : ℤ)

/-- Contribution of the final twelve signed checkpoint equations. -/
def H4 : Prop :=
  let part : ℕ → ℤ := fun a =>
    let signed : ℕ → ℤ → ℕ := fun p z =>
      ∑ j ∈ (Ico (31110 / p + 1) (31110 + 1)).filter
          (fun j => (Squarefree j ∧ moebius j = z) ∧ ∀ q ∈ j.primeFactors, p < q),
        ((range (min ((30110134441897 / p / j + 1) / 2) a)).filter
          (fun i => ∀ m < p, 2 ≤ m → ¬ m ∣ (2 * i + 1))).card
    ∑ p ∈ (Ico 17 2343).filter Nat.Prime, ((signed p 1 : ℤ) - signed p (-1))
  part 4718592 = part 1572864 + (-182376663410 : ℤ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4
  let part : ℕ → ℤ := fun a =>
    let signed : ℕ → ℤ → ℕ := fun p z =>
      ∑ j ∈ (Ico (31110 / p + 1) (31110 + 1)).filter
          (fun j => (Squarefree j ∧ moebius j = z) ∧ ∀ q ∈ j.primeFactors, p < q),
        ((range (min ((30110134441897 / p / j + 1) / 2) a)).filter
          (fun i => ∀ m < p, 2 ≤ m → ¬ m ∣ (2 * i + 1))).card
    ∑ p ∈ (Ico 17 2343).filter Nat.Prime, ((signed p 1 : ℤ) - signed p (-1))
  change part 983040 = (-146757194547 : ℤ) at h1
  change part 1048576 = part 983040 + (-7005722071 : ℤ) at h2
  change part 1572864 = part 1048576 + (-49514606150 : ℤ) at h3
  change part 4718592 = part 1572864 + (-182376663410 : ℤ) at h4
  change part 4718592 = (-385654186178 : ℤ)
  omega

end OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
