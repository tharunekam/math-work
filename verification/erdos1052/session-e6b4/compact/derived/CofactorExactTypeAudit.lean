module
prelude
public import CofactorCanonicalEndpoints
public import BinaryCanonicalEndpoints

example : ∀ (k M B : ℕ) (_hM : 0 < M), ∃ d q : ℕ, B < d ∧ Odd d ∧ Nat.Coprime d M ∧ q.Prime ∧
      q = 2^(k+1)*d+1 ∧ q % 53 = 2 ∧ 9 ∣ q+1 := @Uniform53.exists_seed_progression
#print axioms Uniform53.exists_seed_progression

example : ∀ {k d q : ℕ} (_hq : q.Prime)
    (_hshape : q = 2 ^ (k + 1) * d + 1) (_hres : q % 53 = 2), q ∣ 53 ^ (2 ^ k * d) + 1 := @Level18Uniform.reciprocity_seed
#print axioms Level18Uniform.reciprocity_seed

example : ∀ {k d q : ℕ} (_hq : q.Prime)
    (_hqshape : q = 2 ^ (k + 1) * d + 1) (_hq53 : q % 53 = 2)
    (_h9 : 9 ∣ q + 1) {n : ℕ} (_hu : Erdos1052.IsUnitaryPerfect n)
    (_uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53), n.factorization 53 % (2 * (2 ^ k * d)) ≠ 2 ^ k * d := @Uniform53.excludes_class
#print axioms Uniform53.excludes_class

example : ∀ (k M B : ℕ) (_hM : 0 < M), ∃ d : ℕ, B < d ∧ Odd d ∧ Nat.Coprime d M ∧
      ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
        (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
        ∀ u : ℕ, Odd u → n.factorization 53 ≠ 2 ^ k * d * u := @Uniform53.exists_coprime_obstruction
#print axioms Uniform53.exists_coprime_obstruction

example : ∀ (k a s length B : ℕ) (_hs : 0 < s)
    (_h2 : 2 ∣ s) (_ha : Odd a), ∃ j : ℕ, B < j ∧ ∀ i < length, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
      n.factorization 53 ≠ 2^k*(a+s*(j+i)) := @Uniform53.arbitrary_progression_gaps
#print axioms Uniform53.arbitrary_progression_gaps

example : ∀ {q d m n : ℕ} (_prime : q.Prime) (_shape : q = 4*d+1)
    (_q53 : q ≠ 53) (_nine : 9 ∣ q+1) (_od : Odd d) (_om : Odd m)
    (_hu : Erdos1052.IsUnitaryPerfect n)
    (_uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (_binary : padicValNat 2 n = 2*m), ¬d ∣ m := @BinaryCofactor53.forbidden_binary_divisor
#print axioms BinaryCofactor53.forbidden_binary_divisor

example : ∀ (M B : ℕ) (_hM : 0 < M), ∃ d : ℕ, B < d ∧ Odd d ∧ Nat.Coprime d M ∧
      ∀ n m : ℕ, Erdos1052.IsUnitaryPerfect n →
        (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) →
        padicValNat 2 n = 2*m → Odd m → ¬d ∣ m := @BinaryCofactor53.fresh_binary_divisor
#print axioms BinaryCofactor53.fresh_binary_divisor

example : ∀ {n m : ℕ} (_hu : Erdos1052.IsUnitaryPerfect n)
    (_uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (_hbin : padicValNat 2 n = 2*m) (_om : Odd m), ∀ d ∈ ([67,139,193,373,409,499] : List ℕ), ¬d ∣ m := @BinaryCofactor53.explicit_binary_divisors
#print axioms BinaryCofactor53.explicit_binary_divisors

example : ∀ (a s length B : ℕ) (_hs : 0 < s)
    (_h2 : 2 ∣ s) (_ha : Odd a), ∃ j : ℕ, B < j ∧ ∀ i < length, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
      padicValNat 2 n ≠ 2*(a+s*(j+i)) := @BinaryCofactor53.arbitrary_binary_gaps
#print axioms BinaryCofactor53.arbitrary_binary_gaps
