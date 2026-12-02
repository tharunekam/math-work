import Common
import Mathlib.Data.Nat.Prime.Basic

namespace A070251

/-- A composite natural number has a factorization with both factors at least two. -/
private theorem composite_factors {n : ℕ} (hn : 2 ≤ n) (hp : ¬ n.Prime) :
    ∃ d m : ℕ, 2 ≤ d ∧ 2 ≤ m ∧ d * m = n := by
  obtain ⟨d, m, hdn, hmn, hdm⟩ := (Nat.not_prime_iff_exists_mul_eq hn).mp hp
  have hd : 2 ≤ d := by
    by_contra! h
    rcases (by omega : d = 0 ∨ d = 1) with h | h <;> simp_all
  have hm : 2 ≤ m := by
    by_contra! h
    rcases (by omega : m = 0 ∨ m = 1) with h | h <;> simp_all
  exact ⟨d, m, hd, hm, hdm⟩

/-- In the even case, split the composite half and attach the factor two to its smaller factor. -/
private theorem large_composite_factors {n : ℕ} (hn : 9 < n) (hp : ¬ n.Prime)
    (hexc : ¬ ∃ p : ℕ, p.Prime ∧ Odd p ∧ n = 2 * p) :
    ∃ d m : ℕ, 3 ≤ d ∧ 3 ≤ m ∧ d * m = n := by
  by_cases htwo : 2 ∣ n
  · obtain ⟨s, hs⟩ := htwo
    have hs' : ¬ s.Prime := by
      intro hprime
      exact hexc ⟨s, hprime, hprime.odd_of_ne_two (by omega), hs⟩
    obtain ⟨i, j, hi, hj, hij⟩ := composite_factors (by omega : 2 ≤ s) hs'
    by_cases hlarge : 3 ≤ i
    · refine ⟨i, 2*j, hlarge, by omega, ?_⟩
      rw [hs, ← hij]
      ac_rfl
    · have hi' : i = 2 := by omega
      subst i
      exact ⟨j, 4, by omega, by decide, by omega⟩
  · obtain ⟨d, m, hd, hm, hdm⟩ := composite_factors (by omega : 2 ≤ n) hp
    refine ⟨d, m, ?_, ?_, hdm⟩
    · by_contra! h
      have : d = 2 := by omega
      exact htwo ⟨m, by simpa [this] using hdm.symm⟩
    · by_contra! h
      have : m = 2 := by omega
      exact htwo ⟨d, by simpa [this, Nat.mul_comm] using hdm.symm⟩

/-- If two large cofactors are distinct, subtract each from their product.
Both differences are unrelated to the product and carry the two requisite factors. -/
private theorem dvd_from_distinct_factors {n d m : ℕ} (hd : 3 ≤ d) (hm : 3 ≤ m)
    (hprod : d*m = n) (hne : d ≠ m) : n ∣ a n := by
  have hdvd : d ∣ n := ⟨m, hprod.symm⟩
  have hmvd : m ∣ n := ⟨d, by simpa [Nat.mul_comm] using hprod.symm⟩
  have hdx : d ∣ n-d := Nat.dvd_sub hdvd (Nat.dvd_refl d)
  have hmy : m ∣ n-m := Nat.dvd_sub hmvd (Nat.dvd_refl m)
  have h3d : d*3 ≤ n := hprod ▸ Nat.mul_le_mul_left d hm
  have h3m : 3*m ≤ n := hprod ▸ Nat.mul_le_mul_right m hd
  have hx := mem_of_large_factor (by omega : 2 ≤ d) hdvd hdx (by omega) (by omega)
  have hy := mem_of_large_factor (by omega : 2 ≤ m) hmvd hmy (by omega) (by omega)
  have hxy := two_factors_dvd hx hy (by omega)
  simpa only [hprod] using Nat.dvd_trans (Nat.mul_dvd_mul hdx hmy) hxy

/-- For a square, subtract once and twice its square root instead. -/
private theorem dvd_from_square_factor {n d : ℕ} (hd : 5 ≤ d) (hprod : d*d = n) :
    n ∣ a n := by
  have hdvd : d ∣ n := ⟨d, hprod.symm⟩
  have hdx : d ∣ n-d := Nat.dvd_sub hdvd (Nat.dvd_refl d)
  have hdy : d ∣ n-2*d := Nat.dvd_sub hdvd (Nat.dvd_mul_left d 2)
  have h5d : d*5 ≤ n := hprod ▸ Nat.mul_le_mul_left d hd
  have hx := mem_of_large_factor (by omega : 2 ≤ d) hdvd hdx (by omega) (by omega)
  have hy := mem_of_large_factor (by omega : 2 ≤ d) hdvd hdy (by omega) (by omega)
  have hxy := two_factors_dvd hx hy (by omega)
  simpa only [hprod] using Nat.dvd_trans (Nat.mul_dvd_mul hdx hdy) hxy

/-- The divisibility conjecture of Michael De Vlieger for OEIS A070251. -/
theorem composite_dvd_unrelated_factorial (n : ℕ) (hn : 9 < n) (hp : ¬ n.Prime)
    (hexc : ¬ ∃ p : ℕ, p.Prime ∧ Odd p ∧ n = 2 * p) : n ∣ a n := by
  obtain ⟨d, m, hd, hm, hprod⟩ := large_composite_factors hn hp hexc
  by_cases heq : d = m
  · subst m
    by_cases hd5 : 5 ≤ d
    · exact dvd_from_square_factor hd5 hprod
    · rcases (by omega : d = 3 ∨ d = 4) with h | h
      · subst d
        omega
      · subst d
        obtain rfl := hprod.symm
        decide
  · exact dvd_from_distinct_factors hd hm hprod heq

end A070251
