import Mathlib

namespace W13OddPrimeChainPower

-- For x = y+z, the quotient is a positive polynomial.
theorem sum7_factor (y z : ℕ) :
    (y+z)^7+y^7 =
      (y+z+y)*((y+z)^5*z+(y+z)^3*y^2*z+(y+z)*y^4*z+y^6) := by ring

theorem prime_quotient_impossible {D u v c : ℕ}
    (hu : D < u) (hv : D < v) (he : u*v = D*c) : ¬ c.Prime := by
  intro hp
  have hdiv : c ∣ u*v := ⟨D, by simpa [Nat.mul_comm] using he⟩
  rcases hp.dvd_mul.mp hdiv with hd | hd
  · have hc : c ≤ u := Nat.le_of_dvd (by omega) hd
    have h1 := Nat.mul_le_mul_right v hc
    have h2 := Nat.mul_le_mul_left c (show D+1 ≤ v by omega)
    have hpos := hp.pos
    nlinarith
  · have hc : c ≤ v := Nat.le_of_dvd (by omega) hd
    have h1 := Nat.mul_le_mul_left u hc
    have h2 := Nat.mul_le_mul_right c (show D+1 ≤ u by omega)
    have hpos := hp.pos
    nlinarith

private theorem nontrivial_factor {c : ℕ} (hc : 2 ≤ c) (hn : ¬ c.Prime) :
    ∃ a : ℕ, 2 ≤ a ∧ a < c ∧ a ∣ c := by
  by_contra! h
  apply hn
  exact Nat.prime_def_lt'.mpr ⟨hc, by
    intro a ha hlt hd
    exact h a ha hlt hd⟩

private theorem three_divisors {c : ℕ} (hc : 2 ≤ c) (hn : ¬ c.Prime) :
    3 ≤ c.divisors.card := by
  classical
  obtain ⟨a,ha,hal,hd⟩ := nontrivial_factor hc hn
  have hc0 : c ≠ 0 := by omega
  have hsub : ({1,a,c} : Finset ℕ) ⊆ c.divisors := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _,hc0⟩
    · exact Nat.mem_divisors.mpr ⟨hd,hc0⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _,hc0⟩
  have h := Finset.card_le_card hsub
  have h1 : (1:ℕ) ≠ a := by omega
  have h2 : (1:ℕ) ≠ c := by omega
  have h3 : a ≠ c := by omega
  simpa [h1,h2,h3] using h

private theorem four_divisors {c : ℕ} (hc : 2 ≤ c) (hn : ¬ c.Prime)
    (hs : ∀ a : ℕ, a*a ≠ c) : 4 ≤ c.divisors.card := by
  classical
  obtain ⟨a,ha,hal,b,hb⟩ := nontrivial_factor hc hn
  have hb2 : 2 ≤ b := by
    by_contra! h
    interval_cases b <;> simp_all
  have hbl : b < c := by nlinarith
  have hab : a ≠ b := by intro he; subst b; exact hs a hb.symm
  have hc0 : c ≠ 0 := by omega
  have hsub : ({1,a,b,c} : Finset ℕ) ⊆ c.divisors := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _,hc0⟩
    · exact Nat.mem_divisors.mpr ⟨⟨b,hb⟩,hc0⟩
    · exact Nat.mem_divisors.mpr ⟨⟨a,by simpa [Nat.mul_comm] using hb⟩,hc0⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _,hc0⟩
  have h := Finset.card_le_card hsub
  have h1 : (1:ℕ) ≠ a := by omega
  have h2 : (1:ℕ) ≠ b := by omega
  have h3 : (1:ℕ) ≠ c := by omega
  have h4 : a ≠ c := by omega
  have h5 : b ≠ c := by omega
  simpa [h1,h2,h3,hab,h4,h5] using h

-- Explicit square-residue exclusions used at the three prime-chain shifts.
private theorem square_mod3 (x : ℕ) : x*x%3 ≠ 2 := by
  have h := Nat.mul_mod x x 3
  have hlt := Nat.mod_lt x (by decide : 0<3)
  interval_cases x%3 <;> simp_all
private theorem square_mod5 (x : ℕ) : x*x%5 ≠ 2 := by
  have h := Nat.mul_mod x x 5
  have hlt := Nat.mod_lt x (by decide : 0<5)
  interval_cases x%5 <;> simp_all
private theorem square_mod7 (x : ℕ) : x*x%7 ≠ 6 := by
  have h := Nat.mul_mod x x 7
  have hlt := Nat.mod_lt x (by decide : 0<7)
  interval_cases x%7 <;> simp_all

-- Quotient bridges, with exact factorization and coprimality supplied by the
-- ordinary proof. No assertion about the root or the CRT census is made here.
theorem shift8 {m u v c : ℕ} (hm : m=8*c) (he : u*v=m)
    (hu : 8<u) (hv : 8<v) (hc : 2≤c) (hcop : Nat.Coprime 8 c) :
    12 ≤ m.divisors.card := by
  have hn := prime_quotient_impossible hu hv (he.trans hm)
  have ht := three_divisors hc hn
  rw [hm,hcop.card_divisors_mul]
  have h8 : (8:ℕ).divisors.card=4 := by decide
  omega

theorem shift24 {m u v c : ℕ} (hm : m=24*c) (he : u*v=m)
    (hu : 24<u) (hv : 24<v) (hc : 2≤c) (hcop : Nat.Coprime 24 c)
    (hr : c%7=6) : 32 ≤ m.divisors.card := by
  have hn := prime_quotient_impossible hu hv (he.trans hm)
  have hs : ∀ a : ℕ, a*a ≠ c := by
    intro a ha
    exact square_mod7 a (by rwa [ha])
  have ht := four_divisors hc hn hs
  rw [hm,hcop.card_divisors_mul]
  have h24 : (24:ℕ).divisors.card=8 := by decide
  omega

theorem shift16_small {m u v c a : ℕ} (hm : m=2^a*c) (he : u*v=m)
    (hu : 2^a<u) (hv : 2^a<v) (hc : 2≤c) (hcop : Nat.Coprime (2^a) c)
    (ha : 4≤a) (ht : (2^a:ℕ).divisors.card=a+1)
    (h3 : a=4 → c%3=2) (h5 : a=5 → c%5=2) : 20 ≤ m.divisors.card := by
  have hn := prime_quotient_impossible hu hv (he.trans hm)
  rw [hm,hcop.card_divisors_mul,ht]
  by_cases h : 6≤a
  · have hl := three_divisors hc hn
    have hm := Nat.mul_le_mul (show 7 ≤ a+1 by omega) hl
    omega
  · have hs : ∀ b : ℕ, b*b ≠ c := by
      intro b hb
      by_cases h4 : a=4
      · exact square_mod3 b (by rw [hb]; exact h3 h4)
      · have h5' : a=5 := by omega
        exact square_mod5 b (by rw [hb]; exact h5 h5')
    have hl := four_divisors hc hn hs
    have hm := Nat.mul_le_mul (show 5 ≤ a+1 by omega) hl
    omega

theorem shift16_large {m a c : ℕ} (hm : m=2^a*c)
    (ha : 9≤a) (hc : 2≤c.divisors.card)
    (hcop : Nat.Coprime (2^a) c) (ht : (2^a:ℕ).divisors.card=a+1) :
    20 ≤ m.divisors.card := by
  rw [hm,hcop.card_divisors_mul,ht]
  have h := Nat.mul_le_mul (show 10 ≤ a+1 by omega) hc
  omega

theorem actual_score {n j : ℕ} (hj : j<n)
    (h : j+2<(n-j).divisors.card) : n+2<n-j+(n-j).divisors.card := by omega

#print axioms sum7_factor
#print axioms prime_quotient_impossible
#print axioms shift8
#print axioms shift24
#print axioms shift16_small
#print axioms shift16_large
#print axioms actual_score
end W13OddPrimeChainPower
