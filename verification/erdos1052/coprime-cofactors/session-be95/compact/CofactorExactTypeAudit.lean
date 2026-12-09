module
prelude
public import CofactorCanonicalEndpoints
public import BinaryCanonicalEndpoints

example : ∀ (k M B : ℕ) (hM : 0 < M), ∃ d q : ℕ, B < d ∧ Odd d ∧ Nat.Coprime d M ∧ q.Prime ∧
      q = 2^(k+1)*d+1 ∧ q % 53 = 2 ∧ 9 ∣ q+1 := @Uniform53.exists_seed_progression
#print axioms Uniform53.exists_seed_progression

example : ∀ {k d q : ℕ} (hq : q.Prime)
    (hshape : q = 2 ^ (k + 1) * d + 1) (hres : q % 53 = 2), q ∣ 53 ^ (2 ^ k * d) + 1 := @Level18Uniform.reciprocity_seed
#print axioms Level18Uniform.reciprocity_seed

example : ∀ {k d q : ℕ} (hq : q.Prime)
    (hqshape : q = 2 ^ (k + 1) * d + 1) (hq53 : q % 53 = 2)
    (h9 : 9 ∣ q + 1) {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53), n.factorization 53 % (2 * (2 ^ k * d)) ≠ 2 ^ k * d := @Uniform53.excludes_class
#print axioms Uniform53.excludes_class

example : ∀ (k M B : ℕ) (hM : 0 < M), ∃ d : ℕ, B < d ∧ Odd d ∧ Nat.Coprime d M ∧
      ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
        (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
        ∀ u : ℕ, Odd u → n.factorization 53 ≠ 2 ^ k * d * u := @Uniform53.exists_coprime_obstruction
#print axioms Uniform53.exists_coprime_obstruction

example : ∀ (k a s length B : ℕ) (hs : 0 < s)
    (h2 : 2 ∣ s) (ha : Odd a), ∃ j : ℕ, B < j ∧ ∀ i < length, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
      n.factorization 53 ≠ 2^k*(a+s*(j+i)) := @Uniform53.arbitrary_progression_gaps
#print axioms Uniform53.arbitrary_progression_gaps

example : ∀ {q d m n : ℕ} (prime : q.Prime) (shape : q = 4*d+1)
    (q53 : q ≠ 53) (nine : 9 ∣ q+1) (od : Odd d) (om : Odd m)
    (hu : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (binary : padicValNat 2 n = 2*m), ¬d ∣ m := @BinaryCofactor53.forbidden_binary_divisor
#print axioms BinaryCofactor53.forbidden_binary_divisor

example : ∀ (M B : ℕ) (hM : 0 < M), ∃ d : ℕ, B < d ∧ Odd d ∧ Nat.Coprime d M ∧
      ∀ n m : ℕ, Erdos1052.IsUnitaryPerfect n →
        (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) →
        padicValNat 2 n = 2*m → Odd m → ¬d ∣ m := @BinaryCofactor53.fresh_binary_divisor
#print axioms BinaryCofactor53.fresh_binary_divisor

example : ∀ {n m : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (hbin : padicValNat 2 n = 2*m) (om : Odd m), ∀ d ∈ ([67,139,193,373,409,499] : List ℕ), ¬d ∣ m := @BinaryCofactor53.explicit_binary_divisors
#print axioms BinaryCofactor53.explicit_binary_divisors

example : ∀ (a s length B : ℕ) (hs : 0 < s)
    (h2 : 2 ∣ s) (ha : Odd a), ∃ j : ℕ, B < j ∧ ∀ i < length, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
      padicValNat 2 n ≠ 2*(a+s*(j+i)) := @BinaryCofactor53.arbitrary_binary_gaps
#print axioms BinaryCofactor53.arbitrary_binary_gaps
