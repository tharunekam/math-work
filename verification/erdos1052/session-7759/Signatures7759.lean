import Level18CrossSeedDivisors

/-!
# Exact type checks for the cross-seed odd-cofactor application

These examples retain the original unitary-perfect and unique-repeated-prime
predicate verbatim. They require both new public statements at their full types.
-/

example {a t : Nat} (ha : 0 < a) (ht : t % 2 = 1) (d : Nat) :
    (a * t) % (2 * (a * d)) = a * d ↔ d ∣ t :=
  Level18CrossSeed.middle_residue_iff_dvd ha ht d

example {n t : ℕ} (ht : t % 2 = 1)
    (he : n.factorization 53 = 262144 * t) :
    (∀ d ∈ Level18CrossSeed.forbiddenDivisors,
      n.factorization 53 % (2 * (262144 * d)) ≠ 262144 * d) ↔
    ∀ d ∈ Level18CrossSeed.forbiddenDivisors, ¬ d ∣ t :=
  Level18CrossSeed.exclusions_iff_not_dvd ht he

example {n t : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (ht : t % 2 = 1) (he : n.factorization 53 = 262144 * t) :
    ∀ d ∈ Level18CrossSeed.forbiddenDivisors, ¬ d ∣ t :=
  Level18CrossSeed.forbidden_not_dvd hu uniq ht he
