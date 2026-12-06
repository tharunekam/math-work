module
public import W844OriginalFifthHypotheses

@[expose] public section

open Finset ArithmeticFunction

namespace W844OriginalFifthWindows

/-- Value of the first clipped special-leaf sum. -/
def H1 : Prop :=
  let part : ℕ → ℤ := fun a =>
    let signed : ℕ → ℤ → ℕ := fun p z =>
      ∑ j ∈ (Ico (31110 / p + 1) (31110 + 1)).filter
          (fun j => (Squarefree j ∧ moebius j = z) ∧ ∀ q ∈ j.primeFactors, p < q),
        ((range (min ((30110134441897 / p / j + 1) / 2) a)).filter
          (fun i => ∀ m < p, 2 ≤ m → ¬ m ∣ (2 * i + 1))).card
    ∑ p ∈ (Ico 17 2343).filter Nat.Prime, ((signed p 1 : ℤ) - signed p (-1))
  part 4718592 = (-385654186178 : ℤ)

/-- Change of the clipped special-leaf sum across the next interval. -/
def H2 : Prop :=
  let part : ℕ → ℤ := fun a =>
    let signed : ℕ → ℤ → ℕ := fun p z =>
      ∑ j ∈ (Ico (31110 / p + 1) (31110 + 1)).filter
          (fun j => (Squarefree j ∧ moebius j = z) ∧ ∀ q ∈ j.primeFactors, p < q),
        ((range (min ((30110134441897 / p / j + 1) / 2) a)).filter
          (fun i => ∀ m < p, 2 ≤ m → ¬ m ∣ (2 * i + 1))).card
    ∑ p ∈ (Ico 17 2343).filter Nat.Prime, ((signed p 1 : ℤ) - signed p (-1))
  part 26214400 = part 4718592 + (-407963511100 : ℤ)

/-- Change of the clipped special-leaf sum across the next interval. -/
def H3 : Prop :=
  let part : ℕ → ℤ := fun a =>
    let signed : ℕ → ℤ → ℕ := fun p z =>
      ∑ j ∈ (Ico (31110 / p + 1) (31110 + 1)).filter
          (fun j => (Squarefree j ∧ moebius j = z) ∧ ∀ q ∈ j.primeFactors, p < q),
        ((range (min ((30110134441897 / p / j + 1) / 2) a)).filter
          (fun i => ∀ m < p, 2 ≤ m → ¬ m ∣ (2 * i + 1))).card
    ∑ p ∈ (Ico 17 2343).filter Nat.Prime, ((signed p 1 : ℤ) - signed p (-1))
  part 226492416 = part 26214400 + (-541386292571 : ℤ)

/-- Contribution from the third clipping point through the full special-leaf sum. -/
def H4 : Prop :=
  let part : ℕ → ℤ := fun a =>
    let signed : ℕ → ℤ → ℕ := fun p z =>
      ∑ j ∈ (Ico (31110 / p + 1) (31110 + 1)).filter
          (fun j => (Squarefree j ∧ moebius j = z) ∧ ∀ q ∈ j.primeFactors, p < q),
        ((range (min ((30110134441897 / p / j + 1) / 2) a)).filter
          (fun i => ∀ m < p, 2 ≤ m → ¬ m ∣ (2 * i + 1))).card
    ∑ p ∈ (Ico 17 2343).filter Nat.Prime, ((signed p 1 : ℤ) - signed p (-1))
  let inner : ℕ → ℤ := fun p =>
    ∑ j ∈ (Icc 1 31110).filter
        (fun j => Squarefree j ∧ ∀ q ∈ j.primeFactors, p < q ∧ q < 31110 + 1),
      if 31110 < j * p then
        moebius j * (((Icc 1 (30110134441897 / (j * p))).filter
          (fun t => ∀ m < p, 2 ≤ m → ¬ m ∣ t)).card : ℤ)
      else 0
  (∑ p ∈ (Ico 17 2343).filter Nat.Prime, inner p) = part 226492416 + (-77019792477 : ℤ)

theorem main : H1 → H2 → H3 → H4 → W844OriginalFifthHypotheses.H3 := by
  intro h1 h2 h3 h4
  let part : ℕ → ℤ := fun a =>
    let signed : ℕ → ℤ → ℕ := fun p z =>
      ∑ j ∈ (Ico (31110 / p + 1) (31110 + 1)).filter
          (fun j => (Squarefree j ∧ moebius j = z) ∧ ∀ q ∈ j.primeFactors, p < q),
        ((range (min ((30110134441897 / p / j + 1) / 2) a)).filter
          (fun i => ∀ m < p, 2 ≤ m → ¬ m ∣ (2 * i + 1))).card
    ∑ p ∈ (Ico 17 2343).filter Nat.Prime, ((signed p 1 : ℤ) - signed p (-1))
  let inner : ℕ → ℤ := fun p =>
    ∑ j ∈ (Icc 1 31110).filter
        (fun j => Squarefree j ∧ ∀ q ∈ j.primeFactors, p < q ∧ q < 31110 + 1),
      if 31110 < j * p then
        moebius j * (((Icc 1 (30110134441897 / (j * p))).filter
          (fun t => ∀ m < p, 2 ≤ m → ¬ m ∣ t)).card : ℤ)
      else 0
  change part 4718592 = (-385654186178 : ℤ) at h1
  change part 26214400 = part 4718592 + (-407963511100 : ℤ) at h2
  change part 226492416 = part 26214400 + (-541386292571 : ℤ) at h3
  change (∑ p ∈ (Ico 17 2343).filter Nat.Prime, inner p) = part 226492416 + (-77019792477 : ℤ) at h4
  change (∑ p ∈ (Ico 17 2343).filter Nat.Prime, inner p) % 70368744177663 = 68956720395337
  rw [h4, h3, h2, h1] <;> decide

end W844OriginalFifthWindows

namespace W844OriginalFifthSeven
theorem exact_count
    (quotient : W844OriginalFifthHypotheses.H1)
    (large : W844OriginalFifthHypotheses.H2)
    (modular : W844OriginalFifthHypotheses.H4)
    (first : W844OriginalFifthWindows.H1)
    (second : W844OriginalFifthWindows.H2)
    (third : W844OriginalFifthWindows.H3)
    (fourth : W844OriginalFifthWindows.H4) :
    Nat.primeCounting 30110134441897 = 1003670521508 :=
  W844OriginalFifthHypotheses.exact_count quotient large
    (W844OriginalFifthWindows.main first second third fourth) modular
end W844OriginalFifthSeven
#print axioms W844OriginalFifthWindows.main
#print axioms W844OriginalFifthSeven.exact_count
