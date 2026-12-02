import A070251
open UniqueFactorizationMonoid
example (n : ℕ) : 0 < _root_.A070251.a n ∧ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → q ≤ p → p ∣ _root_.A070251.a n → q ∣ _root_.A070251.a n :=
  _root_.A070251.prime_support_initial_segment n
example (n : ℕ) (h : 1 < _root_.A070251.a n) (s : Squarefree (_root_.A070251.a n)) : _root_.A070251.a n = 6 :=
  _root_.A070251.squarefree_clause n h s
example : _root_.A070251.a 8 = 6 ∧ _root_.A070251.a 9 = 6 ∧ Squarefree (6 : ℕ) :=
  ⟨_root_.A070251.a_eight, _root_.A070251.a_nine, _root_.A070251.six_squarefree⟩
example (n : ℕ) (hn : 9 < n) (hc : ¬ Nat.Prime n) (he : ¬ ∃ p : ℕ, Nat.Prime p ∧ Odd p ∧ n = 2 * p) : n ∣ _root_.A070251.a n :=
  _root_.A070251.composite_dvd_unrelated_factorial n hn hc he
example (p : ℕ) (hp : Nat.Prime p) (h3 : 3 < p) :
    1 < Nat.gcd (2*p) (_root_.A070251.a (2*p)) ∧ ¬radical (2*p) ∣ _root_.A070251.a (2*p) ∧
      ¬radical (_root_.A070251.a (2*p)) ∣ 2*p ∧ ¬p ∣ _root_.A070251.a (2*p) :=
  _root_.A070251.twice_prime_conjectures hp h3
#print axioms _root_.A070251.prime_support_initial_segment
#print axioms _root_.A070251.squarefree_clause
#print axioms _root_.A070251.a_eight
#print axioms _root_.A070251.a_nine
#print axioms _root_.A070251.six_squarefree
#print axioms _root_.A070251.composite_dvd_unrelated_factorial
#print axioms _root_.A070251.twice_prime_conjectures
#print axioms _root_.A070251.divisibility_iff
#print axioms _root_.A070251.source_conjectures_resolved
