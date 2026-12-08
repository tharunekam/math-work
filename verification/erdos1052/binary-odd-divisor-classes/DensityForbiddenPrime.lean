import Init

namespace BinaryCofactorDensity

/-- The two odd residue classes outside the subgroup {1, 3} modulo eight. -/
def forbiddenResidue (n : Nat) : Prop := n % 8 = 5 ∨ n % 8 = 7

/-- Divisor characterization of a prime, expressed using core naturals. -/
def primeByDivisors (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

private theorem forbidden_factor (a b : Nat) (h : forbiddenResidue (a * b)) :
    forbiddenResidue a ∨ forbiddenResidue b := by
  have table : ∀ u v : Fin 8,
      ((u.val * v.val) % 8 = 5 ∨ (u.val * v.val) % 8 = 7) →
      (u.val = 5 ∨ u.val = 7) ∨ (v.val = 5 ∨ v.val = 7) := by decide
  apply table ⟨a % 8, Nat.mod_lt _ (by decide)⟩ ⟨b % 8, Nat.mod_lt _ (by decide)⟩
  change (a % 8 * (b % 8)) % 8 = 5 ∨ (a % 8 * (b % 8)) % 8 = 7
  rw [← Nat.mul_mod]
  exact h

/-- Every integer in either forbidden class has a prime divisor in one of
the two classes. The classes of the integer and its divisor may differ. -/
theorem forbidden_prime_divisor (x : Nat) (hx : forbiddenResidue x) :
    ∃ p : Nat, primeByDivisors p ∧ p ∣ x ∧ forbiddenResidue p := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    have hx2 : 2 ≤ x := by
      rcases hx with h | h <;> omega
    by_cases split : ∃ d : Fin x, d.val ∣ x ∧ d.val ≠ 1
    · obtain ⟨⟨d, dlt⟩, hd, hd1⟩ := split
      change d ∣ x at hd
      change d ≠ 1 at hd1
      have hd0 : d ≠ 0 := by
        intro hz
        subst d
        have := Nat.eq_zero_of_zero_dvd hd
        omega
      have qlt : x / d < x := Nat.div_lt_self (by omega) (by omega)
      have product := Nat.div_mul_cancel hd
      have qdiv : x / d ∣ x := ⟨d, product.symm⟩
      have bad := forbidden_factor (x / d) d (product.symm ▸ hx)
      rcases bad with left | right
      · obtain ⟨p, hp, hpq, hres⟩ := ih (x / d) qlt left
        exact ⟨p, hp, Nat.dvd_trans hpq qdiv, hres⟩
      · obtain ⟨p, hp, hpd, hres⟩ := ih d dlt right
        exact ⟨p, hp, Nat.dvd_trans hpd hd, hres⟩
    · refine ⟨x, ⟨hx2, ?_⟩, Nat.dvd_refl x, hx⟩
      intro d hd
      by_cases h1 : d = 1
      · exact Or.inl h1
      · by_cases h2 : d = x
        · exact Or.inr h2
        · have dlt := Nat.lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) h2
          exact False.elim (split ⟨⟨d, dlt⟩, hd, h1⟩)

/-- If the integer is coprime to M, the prime supplied by
`forbidden_prime_divisor` is also outside the factors of M. -/
theorem forbidden_prime_outside (x M : Nat) (hx : forbiddenResidue x)
    (hcop : x.gcd M = 1) :
    ∃ p : Nat, primeByDivisors p ∧ p ∣ x ∧ forbiddenResidue p ∧ ¬ p ∣ M := by
  obtain ⟨p, hp, hpx, hres⟩ := forbidden_prime_divisor x hx
  refine ⟨p, hp, hpx, hres, ?_⟩
  intro hM
  have one := Nat.dvd_gcd hpx hM
  rw [hcop] at one
  have := Nat.le_of_dvd Nat.zero_lt_one one
  have := hp.1
  omega

#print axioms forbidden_prime_divisor
#print axioms forbidden_prime_outside

end BinaryCofactorDensity
