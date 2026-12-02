import A070251
import OMAStatements.S_oeis_a070251

/-!
These type guards state the positive source conjectures using the unchanged
canonical product definition. The original `main` theorem is never a premise.
All substantive constants are root-qualified to make their identity explicit.
-/

namespace A070251SourceGuards

theorem product_definition_agrees (n : ℕ) :
    _root_.A070251.a n = _root_.OMA.S_oeis_a070251.a n := rfl

theorem squarefree_values :
    (∀ n : ℕ, 1 < _root_.OMA.S_oeis_a070251.a n →
      _root_.Squarefree (_root_.OMA.S_oeis_a070251.a n) →
      _root_.OMA.S_oeis_a070251.a n = 6) ∧
    _root_.OMA.S_oeis_a070251.a 8 = 6 ∧
    _root_.OMA.S_oeis_a070251.a 9 = 6 ∧ _root_.Squarefree (6 : ℕ) := by
  exact ⟨_root_.A070251.squarefree_clause, _root_.A070251.a_eight,
    _root_.A070251.a_nine, _root_.A070251.six_squarefree⟩

theorem composite_divisibility :
    ∀ n : ℕ, 9 < n → ¬ _root_.Nat.Prime n →
      (¬ ∃ p : ℕ, _root_.Nat.Prime p ∧ _root_.Odd p ∧ n = 2 * p) →
      n ∣ _root_.OMA.S_oeis_a070251.a n := by
  exact _root_.A070251.composite_dvd_unrelated_factorial

theorem exact_divisibility (n : ℕ) (hn : 9 < n) :
    n ∣ _root_.OMA.S_oeis_a070251.a n ↔ ¬ _root_.Nat.Prime n ∧
      ¬ ∃ p : ℕ, _root_.Nat.Prime p ∧ _root_.Odd p ∧ n = 2 * p := by
  exact _root_.A070251.divisibility_iff n hn

theorem prime_support :
    ∀ n : ℕ, 0 < _root_.OMA.S_oeis_a070251.a n ∧ ∀ p q : ℕ,
      _root_.Nat.Prime p → _root_.Nat.Prime q → q ≤ p →
      p ∣ _root_.OMA.S_oeis_a070251.a n →
      q ∣ _root_.OMA.S_oeis_a070251.a n := by
  exact _root_.A070251.prime_support_initial_segment

theorem twice_prime_relations :
    ∀ p : ℕ, _root_.Nat.Prime p → 3 < p →
      1 < _root_.Nat.gcd (2 * p) (_root_.OMA.S_oeis_a070251.a (2 * p)) ∧
      ¬ _root_.UniqueFactorizationMonoid.radical (2 * p) ∣
        _root_.OMA.S_oeis_a070251.a (2 * p) ∧
      ¬ _root_.UniqueFactorizationMonoid.radical
        (_root_.OMA.S_oeis_a070251.a (2 * p)) ∣ 2 * p ∧
      ¬ p ∣ _root_.OMA.S_oeis_a070251.a (2 * p) := by
  exact fun p hp h3p => _root_.A070251.twice_prime_conjectures hp h3p

end A070251SourceGuards

#print axioms A070251SourceGuards.product_definition_agrees
#print axioms A070251SourceGuards.squarefree_values
#print axioms A070251SourceGuards.composite_divisibility
#print axioms A070251SourceGuards.exact_divisibility
#print axioms A070251SourceGuards.prime_support
#print axioms A070251SourceGuards.twice_prime_relations
#print axioms A070251.source_conjectures_resolved
