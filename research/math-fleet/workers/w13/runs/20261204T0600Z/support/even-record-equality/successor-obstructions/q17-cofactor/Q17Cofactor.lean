import Mathlib

/-! W13 isolated support. Finite modular tables and exact divisor-budget
bridges only; the exponent-product and Dirichlet arguments are in README. -/
namespace W13Q17

private theorem mod3_table : ∀ a s : Fin 3,
    a.val ≠ 0 → (17*s.val^2+2*a.val)%3 = 2 → a.val = 1 := by decide
private theorem mod5_square_table : ∀ a s : Fin 5,
    (a.val = 1 ∨ a.val = 4) → (17*s.val^2+2*a.val)%5 = 2 → a.val = 1 := by decide
private theorem mod5_fourth_table : ∀ a b : Fin 5,
    a.val ≠ 0 → (17*b.val^4+2*a.val)%5 = 2 → a.val = 1 := by decide
private theorem mod7_cube_table : ∀ a s : Fin 7,
    a.val ≠ 0 → (17*s.val^2+2*a.val^3)%7 = 2 → a.val^3%7 = 1 := by decide

theorem a_mod_three {A s : ℕ} (hunit : A%3 ≠ 0)
    (h : (17*s^2+2*A)%3 = 2) : A%3 = 1 := by
  apply mod3_table ⟨A%3,Nat.mod_lt _ (by decide)⟩ ⟨s%3,Nat.mod_lt _ (by decide)⟩ hunit
  simpa [Nat.add_mod, Nat.mul_mod, Nat.pow_mod] using h

theorem a_mod_five_even {A s : ℕ} (hunit : A%5 = 1 ∨ A%5 = 4)
    (h : (17*s^2+2*A)%5 = 2) : A%5 = 1 := by
  apply mod5_square_table ⟨A%5,Nat.mod_lt _ (by decide)⟩ ⟨s%5,Nat.mod_lt _ (by decide)⟩ hunit
  simpa [Nat.add_mod, Nat.mul_mod, Nat.pow_mod] using h

theorem a_mod_five_odd {A b : ℕ} (hunit : A%5 ≠ 0)
    (h : (17*b^4+2*A)%5 = 2) : A%5 = 1 := by
  apply mod5_fourth_table ⟨A%5,Nat.mod_lt _ (by decide)⟩ ⟨b%5,Nat.mod_lt _ (by decide)⟩ hunit
  simpa [Nat.add_mod, Nat.mul_mod, Nat.pow_mod] using h

theorem a_mod_seven_cube {A s : ℕ} (hunit : A%7 ≠ 0)
    (h : (17*s^2+2*A^3)%7 = 2) : A^3%7 = 1 := by
  have h' := mod7_cube_table ⟨A%7,Nat.mod_lt _ (by decide)⟩ ⟨s%7,Nat.mod_lt _ (by decide)⟩ hunit
    (by simpa [Nat.add_mod, Nat.mul_mod, Nat.pow_mod] using h)
  simpa [Nat.pow_mod] using h'

/-- Cost in degree of distinct nondistinguished factors, after the
factorization argument supplies the lower bounds. -/
theorem degree_at_least_four (d : ℕ) (h3 : 3 ≤ d) (h7 : 3 ∣ d → 4 ≤ d) : 4 ≤ d := by
  by_contra! h
  have he : d = 3 := by omega
  exact (by omega : ¬ 4 ≤ d) (h7 (by simp [he]))

theorem exponent_budget {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (h : (a+1)*(b+1)*(c+1) ≤ 17) :
    a ≤ 3 ∧ b ≤ 3 ∧ c ≤ 3 ∧ (a=1 ∧ b=1 ∨ a=1 ∧ c=1 ∨ b=1 ∧ c=1) := by
  have ha3 : a ≤ 3 := by
    by_contra! hh
    have h20 := Nat.mul_le_mul (Nat.mul_le_mul (show 5 ≤ a+1 by omega) (show 2 ≤ b+1 by omega)) (show 2 ≤ c+1 by omega)
    omega
  have hb3 : b ≤ 3 := by
    by_contra! hh
    have h20 := Nat.mul_le_mul (Nat.mul_le_mul (show 2 ≤ a+1 by omega) (show 5 ≤ b+1 by omega)) (show 2 ≤ c+1 by omega)
    omega
  have hc3 : c ≤ 3 := by
    by_contra! hh
    have h20 := Nat.mul_le_mul (Nat.mul_le_mul (show 2 ≤ a+1 by omega) (show 2 ≤ b+1 by omega)) (show 5 ≤ c+1 by omega)
    omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num at *

theorem exact_budget {a b c t : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (ht : 2 ≤ t) (h : (a+1)*(b+1)*(c+1)*t ≤ 17) :
    a=1 ∧ b=1 ∧ c=1 ∧ t=2 := by
  have hbase : (a+1)*(b+1)*(c+1) ≤ 17 := by
    have hmul := Nat.mul_le_mul_left ((a+1)*(b+1)*(c+1)) (show 1 ≤ t by omega)
    omega
  obtain ⟨ha3,hb3,hc3,_⟩ := exponent_budget ha hb hc hbase
  interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num at * <;> omega

private theorem two_le_card {u : ℕ} (hu : 1 < u) : 2 ≤ u.divisors.card := by
  have hs : ({1,u} : Finset ℕ) ⊆ u.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
  have hn : (1 : ℕ) ≠ u := by omega
  simpa [hn] using Finset.card_le_card hs

private theorem prime_of_card_two {u : ℕ} (hu : 1 < u) (ht : u.divisors.card = 2) : u.Prime := by
  let p := u.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : u ≠ 1)
  have hpd : p ∣ u := Nat.minFac_dvd u
  by_cases hpu : p = u
  · exact hpu ▸ hp
  have hp2 := hp.two_le
  have hs : ({1,p,u} : Finset ℕ) ⊆ u.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨hpd, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
  have h1p : (1 : ℕ) ≠ p := by omega
  have h1u : (1 : ℕ) ≠ u := by omega
  have h3 : 3 ≤ u.divisors.card := by simpa [h1p,h1u,hpu] using Finset.card_le_card hs
  omega

private theorem card_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p^a).divisors.card = a+1 := by simp [Nat.divisors_prime_pow hp]

/-- The exact count conclusion for a nontrivial residual cofactor.
The size proof ruling out Q=1 and valuations are explicit inputs. -/
theorem prime_cofactor {x l a b c Q : ℕ} (hl : l.Prime)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hQ : 1 < Q)
    (hx : x = 3^a*5^b*l^c*Q)
    (h35 : (3^a).Coprime (5^b)) (hlc : (3^a*5^b).Coprime (l^c))
    (hcop : (3^a*5^b*l^c).Coprime Q) (hbudget : x.divisors.card ≤ 17) :
    Q.Prime ∧ x = 15*l*Q := by
  have hcard : x.divisors.card = (a+1)*(b+1)*(c+1)*Q.divisors.card := by
    rw [hx,hcop.card_divisors_mul,hlc.card_divisors_mul,h35.card_divisors_mul,
      card_prime_pow (by decide : Nat.Prime 3),card_prime_pow (by decide : Nat.Prime 5),card_prime_pow hl]
  rw [hcard] at hbudget
  obtain ⟨rfl,rfl,rfl,ht⟩ := exact_budget ha hb hc (two_le_card hQ) hbudget
  exact ⟨prime_of_card_two hQ ht, by simpa using hx⟩

#print axioms a_mod_three
#print axioms a_mod_five_even
#print axioms a_mod_five_odd
#print axioms a_mod_seven_cube
#print axioms degree_at_least_four
#print axioms exponent_budget
#print axioms exact_budget
#print axioms prime_cofactor
end W13Q17
