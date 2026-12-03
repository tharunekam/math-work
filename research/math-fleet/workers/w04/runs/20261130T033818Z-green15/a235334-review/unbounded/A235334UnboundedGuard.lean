import A235334Unbounded

#check (_root_.A235334Review.cofactorRatiosUnbounded :
  ∀ M : ℕ, ∃ t : ℕ, 2 ≤ t ∧
    (∀ p : ℕ, p.Prime → p ∣ t → p = 2 ∨ p % 4 = 3) ∧
    M * (6 * t ^ 2) ^ 2 < (6 * t + 24 * t ^ 3) ^ 2 + 1)
#print axioms _root_.A235334Review.cofactorRatiosUnbounded

#check (_root_.A235334Review.largerPrimeOfUnboundedFamily :
  ∀ t : ℕ, 2 ≤ t → (∀ p : ℕ, p.Prime → p ∣ t → p = 2 ∨ p % 4 = 3) →
    let D := (6 * t ^ 2) ^ 2
    let k := (6 * t + 24 * t ^ 3) ^ 2 + 1
    let u := D * k
    (2 * u ^ 2 - 1).Prime →
    (∀ a b : ℕ, 0 < a → 0 < b → a * b = (2 * u ^ 2 - 1) * (2 * u ^ 2 + 1) → IsSquare (a + b)) →
    (2 * u ^ 2 + 1).Prime)
#print axioms _root_.A235334Review.largerPrimeOfUnboundedFamily
