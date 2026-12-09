import RegisteredOddFactorForm5236070

/-! Below the square of 523 the complementary factor of an admissible odd exponent
is a single prime. The three possible small factors are 7, 13, and 19. -/

namespace ResidualOddChains6070

/-- A composite nontrivial natural number has a prime factor at most its square root. -/
theorem prime_below_factor_square {limit b : ℕ} (nontrivial : 1 < b)
    (lower : ∀ p : ℕ, p.Prime → p ∣ b → limit ≤ p) (bound : b < limit ^ 2) : b.Prime := by
  by_contra composite
  have small := Nat.minFac_sq_le_self (by omega : 0 < b) composite
  have first := lower b.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd b)
  exact (Nat.not_le_of_gt bound) ((Nat.pow_le_pow_left first 2).trans small)

/-- The factorization below 523 squared has a single large prime factor. -/
theorem small_cofactor_forms {a e b : ℕ} (factorization : a=e*b)
    (limited : e=1 ∨ e=7 ∨ e=13 ∨ e=19) (nontrivial : 1 < b)
    (factors : ∀ p : ℕ, p.Prime → p ∣ b → 523 ≤ p ∧ p%6=1)
    (bound : a < 523 ^ 2) : b.Prime ∧ 523 ≤ b ∧ b%6=1 ∧
    (a=b ∨ a=7*b ∨ a=13*b ∨ a=19*b) := by
  have pos : 0 < e := by omega
  have le : b ≤ a := factorization ▸ Nat.le_mul_of_pos_left b pos
  have primality := prime_below_factor_square nontrivial (fun p hp hd => (factors p hp hd).1) (le.trans_lt bound)
  obtain ⟨large, residue⟩ := factors b primality (dvd_refl b)
  refine ⟨primality,large,residue,?_⟩
  rcases limited with rfl | rfl | rfl | rfl
  · exact Or.inl (by simpa using factorization)
  · exact Or.inr (Or.inl factorization)
  · exact Or.inr (Or.inr (Or.inl factorization))
  · exact Or.inr (Or.inr (Or.inr factorization))

end ResidualOddChains6070

namespace ResidualOddGap6070

theorem registered_odd_below_square_523 {a q k k₀ j : ℕ} (T S : Finset ℕ)
    (hq : q.Prime) (q2 : q ≠ 2) (hk : 2 ≤ k) (ha : Odd a)
    (tp : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (outer : q^j*((1+q^k)*∏ p ∈ T, (1+p)) = 2^k₀*q^k*∏ p ∈ T,p)
    (eligible : 5 ≤ a ∧ k₀ ≤ a ∧ ¬q ∣ 2^a+1 ∧ Squarefree (2^a+1) ∧
      ∀ r ∈ T, ¬r ∣ 2^a+1)
    (admissible : 1 ≤ S.card ∧ S.card ≤ a+1-k₀ ∧
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ p ∉ T) ∧
      (2^a+1 ∣ ∏ p ∈ S,p) ∧ (q^j ∣ ∏ p ∈ S,(1+p)) ∧
      (2^a+1)*(∏ p ∈ S,(1+p)) = 2^(a+1-k₀)*q^j*(∏ p ∈ S,p)) (bound : a < 273529) :
    ∃ p : ℕ, p.Prime ∧ 523 ≤ p ∧ p%6=1 ∧
      (a=p ∨ a=7*p ∨ a=13*p ∨ a=19*p) := by
  obtain ⟨e,b,limited,factor,nontrivial,factors⟩ :=
    registered_odd_factor_form_523 T S hq q2 hk ha tp outer eligible admissible
  exact ⟨b, ResidualOddChains6070.small_cofactor_forms factor limited nontrivial factors bound⟩

theorem registered_odd_prime_below_square_523 {a q k k₀ j : ℕ} (T S : Finset ℕ)
    (hq : q.Prime) (q2 : q ≠ 2) (hk : 2 ≤ k) (ha : Odd a)
    (tp : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (outer : q^j*((1+q^k)*∏ p ∈ T, (1+p)) = 2^k₀*q^k*∏ p ∈ T,p)
    (eligible : 5 ≤ a ∧ k₀ ≤ a ∧ ¬q ∣ 2^a+1 ∧ Squarefree (2^a+1) ∧
      ∀ r ∈ T, ¬r ∣ 2^a+1)
    (admissible : 1 ≤ S.card ∧ S.card ≤ a+1-k₀ ∧
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ p ∉ T) ∧
      (2^a+1 ∣ ∏ p ∈ S,p) ∧ (q^j ∣ ∏ p ∈ S,(1+p)) ∧
      (2^a+1)*(∏ p ∈ S,(1+p)) = 2^(a+1-k₀)*q^j*(∏ p ∈ S,p)) (ordinary : q ≠ 11 ∧ q ≠ 683 ∧ q ≠ 43691)
    (bound : a < 273529) : a.Prime ∧ 523 ≤ a ∧ a%6=1 := by
  obtain ⟨nontrivial,factors⟩ :=
    registered_ordinary_prime_factors_523 T S hq q2 hk ha tp outer eligible admissible ordinary
  have prime : a.Prime := ResidualOddChains6070.prime_below_factor_square nontrivial
    (fun p hp hd => (factors p hp hd).1) (show a < 523^2 from bound)
  exact ⟨prime,factors a prime (dvd_refl a)⟩

end ResidualOddGap6070
