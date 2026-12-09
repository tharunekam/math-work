import ResidualOddGap6070
import ResidualAllPrimeFactors523
import ResidualSmallPrimePredicate523

/-! Remove the sole possible small prime of a registered odd admissible exponent.
The complementary factor has only primes at least 523 congruent to one modulo six. -/

namespace ResidualOddGap6070

theorem registered_odd_factor_form_523 {a q k k₀ j : ℕ} (T S : Finset ℕ)
    (hq : q.Prime) (q2 : q ≠ 2) (hk : 2 ≤ k) (ha : Odd a)
    (tp : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (outer : q^j*((1+q^k)*∏ p ∈ T, (1+p)) = 2^k₀*q^k*∏ p ∈ T,p)
    (eligible : 5 ≤ a ∧ k₀ ≤ a ∧ ¬q ∣ 2^a+1 ∧ Squarefree (2^a+1) ∧
      ∀ r ∈ T, ¬r ∣ 2^a+1)
    (admissible : 1 ≤ S.card ∧ S.card ≤ a+1-k₀ ∧
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ p ∉ T) ∧
      (2^a+1 ∣ ∏ p ∈ S,p) ∧ (q^j ∣ ∏ p ∈ S,(1+p)) ∧
      (2^a+1)*(∏ p ∈ S,(1+p)) = 2^(a+1-k₀)*q^j*(∏ p ∈ S,p)) :
    ∃ e b : ℕ, (e=1 ∨ e=7 ∨ e=13 ∨ e=19) ∧ a=e*b ∧ 1<b ∧
      ∀ p : ℕ, p.Prime → p ∣ b → 523 ≤ p ∧ p % 6 = 1 := by
  have large := registered_odd_gt_127 T S hq q2 hk ha tp outer eligible admissible
  have avoid := eligible.2.2.1
  obtain ⟨_,_,points,supply,_,bal⟩ := admissible
  have pr : ∀ p ∈ S, Nat.Prime p := fun p hp => (points p hp).1
  exact ResidualSmallPrimePredicate523.factor (P := Nat.Prime) (q := q) large
    (fun hp hd => ResidualOddChains6070.all_prime_factors_523 S ha hq avoid pr supply bal hp hd)
    (ResidualOddChains6070.forty_nine_excluded S ha hq avoid pr supply bal)
    (ResidualOddChains6070.index_169_excluded S ha hq avoid pr supply bal)
    (ResidualOddChains6070.index_361_excluded S ha hq avoid pr supply bal)
    (ResidualOddChains6070.seven_forces_eleven S ha hq avoid pr supply bal)
    (ResidualOddChains6070.thirteen_forces_683 S ha hq avoid pr supply bal)
    (ResidualOddChains6070.index_19_forces S ha hq avoid pr supply bal)

theorem registered_odd_factor_with_q_523 {a q k k₀ j : ℕ} (T S : Finset ℕ)
    (hq : q.Prime) (q2 : q ≠ 2) (hk : 2 ≤ k) (ha : Odd a)
    (tp : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (outer : q^j*((1+q^k)*∏ p ∈ T, (1+p)) = 2^k₀*q^k*∏ p ∈ T,p)
    (eligible : 5 ≤ a ∧ k₀ ≤ a ∧ ¬q ∣ 2^a+1 ∧ Squarefree (2^a+1) ∧
      ∀ r ∈ T, ¬r ∣ 2^a+1)
    (admissible : 1 ≤ S.card ∧ S.card ≤ a+1-k₀ ∧
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ p ∉ T) ∧
      (2^a+1 ∣ ∏ p ∈ S,p) ∧ (q^j ∣ ∏ p ∈ S,(1+p)) ∧
      (2^a+1)*(∏ p ∈ S,(1+p)) = 2^(a+1-k₀)*q^j*(∏ p ∈ S,p)) :
    ∃ e b : ℕ, (e=1 ∨ (e=7 ∧ q=11) ∨ (e=13 ∧ q=683) ∨ (e=19 ∧ q=43691)) ∧
      a=e*b ∧ 1<b ∧ ∀ p : ℕ, p.Prime → p ∣ b → 523 ≤ p ∧ p % 6 = 1 := by
  obtain ⟨e,b,he,split,gt,fac⟩ :=
    registered_odd_factor_form_523 T S hq q2 hk ha tp outer eligible admissible
  have avoid := eligible.2.2.1
  obtain ⟨_,_,points,supply,_,bal⟩ := admissible
  have pr : ∀ p ∈ S, Nat.Prime p := fun p hp => (points p hp).1
  have de : e ∣ a := ⟨b,split⟩
  refine ⟨e,b,?_,split,gt,fac⟩
  rcases he with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨rfl,
      ResidualOddChains6070.seven_forces_eleven S ha hq avoid pr supply bal de⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl,
      ResidualOddChains6070.thirteen_forces_683 S ha hq avoid pr supply bal de⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl,
      ResidualOddChains6070.index_19_forces S ha hq avoid pr supply bal de⟩))

theorem registered_ordinary_prime_factors_523 {a q k k₀ j : ℕ} (T S : Finset ℕ)
    (hq : q.Prime) (q2 : q ≠ 2) (hk : 2 ≤ k) (ha : Odd a)
    (tp : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (outer : q^j*((1+q^k)*∏ p ∈ T, (1+p)) = 2^k₀*q^k*∏ p ∈ T,p)
    (eligible : 5 ≤ a ∧ k₀ ≤ a ∧ ¬q ∣ 2^a+1 ∧ Squarefree (2^a+1) ∧
      ∀ r ∈ T, ¬r ∣ 2^a+1)
    (admissible : 1 ≤ S.card ∧ S.card ≤ a+1-k₀ ∧
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ p ∉ T) ∧
      (2^a+1 ∣ ∏ p ∈ S,p) ∧ (q^j ∣ ∏ p ∈ S,(1+p)) ∧
      (2^a+1)*(∏ p ∈ S,(1+p)) = 2^(a+1-k₀)*q^j*(∏ p ∈ S,p))
    (ordinary : q ≠ 11 ∧ q ≠ 683 ∧ q ≠ 43691) :
    1 < a ∧ ∀ p : ℕ, p.Prime → p ∣ a → 523 ≤ p ∧ p % 6 = 1 := by
  obtain ⟨e,b,tag,split,gt,fac⟩ :=
    registered_odd_factor_with_q_523 T S hq q2 hk ha tp outer eligible admissible
  have one : e = 1 := by
    rcases tag with h | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩
    · exact h
    · exact (ordinary.1 h).elim
    · exact (ordinary.2.1 h).elim
    · exact (ordinary.2.2 h).elim
  have ab : a=b := by simpa only [one, one_mul] using split
  exact ab ▸ ⟨gt,fac⟩

end ResidualOddGap6070
