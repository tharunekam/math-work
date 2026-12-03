import A235334InertDescent

#check (_root_.A235334Review.largerPrimeOfInertPart :
  ∀ D k : ℕ, 0 < D → 0 < k → k ≤ D →
    (∀ p : ℕ, p.Prime → p ∣ D → p = 2 ∨ p % 4 = 3) →
    (2 * (D * k) ^ 2 - 1).Prime →
    (∀ a b : ℕ, 0 < a → 0 < b →
      a * b = (2 * (D * k) ^ 2 - 1) * (2 * (D * k) ^ 2 + 1) →
      IsSquare (a + b)) →
    (2 * (D * k) ^ 2 + 1).Prime)
#print axioms _root_.A235334Review.largerPrimeOfInertPart
