module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc

@[expose] public section
namespace W13EvenEquality

private theorem odd_product_of_odd (s : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ p, Odd (f p)) : Odd (s.prod f) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    exact (hf p).mul ih

/-- A nonzero square has an odd number of positive divisors. -/
theorem odd_divisor_count_of_square {m : ℕ} (hm : m ≠ 0) (hsq : IsSquare m) :
    Odd m.divisors.card := by
  obtain ⟨b, rfl⟩ := hsq
  have hb : b ≠ 0 := by intro h; simp [h] at hm
  rw [Nat.card_divisors hm]
  apply odd_product_of_odd
  intro p
  rw [Nat.factorization_mul hb hb, Finsupp.add_apply]
  exact ⟨b.factorization p, by omega⟩

/-- Halving the attaining equality when the index has exactly one factor of two. -/
theorem halved_equality_of_two_times_odd {a n : ℕ} (ha : Odd a)
    (heq : 2*a + (2*a).divisors.card = n+2) :
    2*(a + a.divisors.card) = n+2 := by
  have hc : (2*a).divisors.card = 2*a.divisors.card := by
    rw [ha.coprime_two_left.card_divisors_mul]
    rw [show (2:ℕ).divisors.card = 2 by decide]
  omega

/-- Complete mod-4 constraint and nonsquareness for the odd half. -/
theorem odd_half_congruence_and_nonsquare {a n : ℕ} (ha : Odd a)
    (hw : 360360 ∣ n) (heq : 2*a + (2*a).divisors.card = n+2) :
    (a + a.divisors.card) % 4 = 1 ∧ ¬ IsSquare a := by
  have hh := halved_equality_of_two_times_odd ha heq
  obtain ⟨t, ht⟩ := hw
  have hmod : (a + a.divisors.card) % 4 = 1 := by omega
  refine ⟨hmod, ?_⟩
  intro hs
  have hao := Nat.odd_iff.mp ha
  have hcount := Nat.odd_iff.mp
    (odd_divisor_count_of_square (show a ≠ 0 by omega) hs)
  omega

/-- The index residue modulo eight determines both divisor-count residues. -/
theorem two_times_odd_mod_eight_split {a n : ℕ} (ha : Odd a)
    (hw : 360360 ∣ n) (heq : 2*a + (2*a).divisors.card = n+2) :
    ((2*a)%8 = 2 ∧ a.divisors.card%4 = 0 ∧ (2*a).divisors.card%8 = 0) ∨
    ((2*a)%8 = 6 ∧ a.divisors.card%4 = 2 ∧ (2*a).divisors.card%8 = 4) := by
  have hm := (odd_half_congruence_and_nonsquare ha hw heq).1
  have ho := Nat.odd_iff.mp ha
  have hh := halved_equality_of_two_times_odd ha heq
  omega

/-- The wheel multiplier determines the residue of the half-score modulo eight. -/
theorem odd_half_mod_eight_by_multiplier {a t : ℕ} (ha : Odd a)
    (heq : 2*a + (2*a).divisors.card = 360360*t+2) :
    (a + a.divisors.card)%8 = (4*t+1)%8 := by
  have hh := halved_equality_of_two_times_odd ha heq
  omega

#print axioms odd_divisor_count_of_square
#print axioms halved_equality_of_two_times_odd
#print axioms odd_half_congruence_and_nonsquare
#print axioms two_times_odd_mod_eight_split
#print axioms odd_half_mod_eight_by_multiplier

end W13EvenEquality
