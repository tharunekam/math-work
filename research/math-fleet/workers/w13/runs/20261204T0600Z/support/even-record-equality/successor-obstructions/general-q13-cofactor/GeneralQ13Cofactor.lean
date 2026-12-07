import Mathlib

/-! Isolated Erdős 647 support draft; not a proof of the root.
The factorization and size hypotheses are supplied by the ordinary proof in README.
Only the divisor-budget and congruence bridges are attempted here. -/
namespace W13GeneralQ13

theorem card_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p ^ a).divisors.card = a + 1 := by
  simp [Nat.divisors_prime_pow hp]

/-- A positive nonsingleton integer with at most three divisors is prime
or a prime square. The proof counts distinct actual divisors. -/
theorem prime_or_prime_square_of_card_le_three {u : ℕ}
    (hu : 1 < u) (ht : u.divisors.card ≤ 3) :
    u.Prime ∨ ∃ p : ℕ, p.Prime ∧ u = p ^ 2 := by
  let p := u.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : u ≠ 1)
  have hpd : p ∣ u := Nat.minFac_dvd u
  by_cases hpu : p = u
  · exact Or.inl (hpu ▸ hp)
  have hp2 := hp.two_le
  have hple : p ≤ u := Nat.le_of_dvd (by omega : 0 < u) hpd
  have hplt : p < u := by omega
  let v := u / p
  have hprod : p * v = u := Nat.mul_div_cancel' hpd
  have hv : 1 < v := by
    by_contra! h
    have hh := Nat.mul_le_mul_left p h
    simp only [Nat.mul_one] at hh
    omega
  have hvlt : v < u := by
    have hh := Nat.mul_le_mul_right v hp2
    omega
  by_cases hpv : p = v
  · right
    refine ⟨p, hp, ?_⟩
    calc
      u = p * v := hprod.symm
      _ = p ^ 2 := by rw [← hpv, pow_two]
  exfalso
  have hvd : v ∣ u := ⟨p, by simpa only [Nat.mul_comm] using hprod.symm⟩
  have h0 : u ≠ 0 := by omega
  have hs : ({1, p, v, u} : Finset ℕ) ⊆ u.divisors := by
    intro t ht'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, h0⟩
    · exact Nat.mem_divisors.mpr ⟨hpd, h0⟩
    · exact Nat.mem_divisors.mpr ⟨hvd, h0⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _, h0⟩
  have h1p : (1 : ℕ) ≠ p := by omega
  have h1v : (1 : ℕ) ≠ v := by omega
  have h1u : (1 : ℕ) ≠ u := by omega
  have hvu : v ≠ u := by omega
  have hfour : 4 ≤ u.divisors.card := by
    simpa [h1p, h1v, h1u, hpv, hpu, hvu] using Finset.card_le_card hs
  omega

/-- Complete small count budget once the residual cofactor exceeds one. -/
theorem quotient_budget (a b u : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hu : 1 < u) (hbudget : (a+1)*(b+1)*u.divisors.card ≤ 13) :
    (u.Prime ∧ ((a = 1 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1))) ∨
    (∃ p : ℕ, p.Prime ∧ u = p ^ 2 ∧ a = 1 ∧ b = 1) := by
  have h4 : 4 ≤ (a+1)*(b+1) :=
    Nat.mul_le_mul (show 2 ≤ a+1 by omega) (show 2 ≤ b+1 by omega)
  have hc : u.divisors.card ≤ 3 := by
    by_contra! h
    have hh := Nat.mul_le_mul h4 (show 4 ≤ u.divisors.card by omega)
    omega
  rcases prime_or_prime_square_of_card_le_three hu hc with hp | ⟨p,hp,he⟩
  · have hu2 : u.divisors.card = 2 := by
      simpa only [pow_one] using card_prime_pow hp 1
    rw [hu2] at hbudget
    have hab : (a+1)*(b+1) ≤ 6 := by omega
    have ha2 : a ≤ 2 := by
      by_contra! h
      have hh := Nat.mul_le_mul (show 4 ≤ a+1 by omega) (show 2 ≤ b+1 by omega)
      omega
    have hb2 : b ≤ 2 := by
      by_contra! h
      have hh := Nat.mul_le_mul (show 2 ≤ a+1 by omega) (show 4 ≤ b+1 by omega)
      omega
    have hnot : ¬ (a=2 ∧ b=2) := by rintro ⟨rfl,rfl⟩; omega
    exact Or.inl ⟨hp, by omega⟩
  · have hu3 : u.divisors.card = 3 := by simpa [he] using card_prime_pow hp 2
    rw [hu3] at hbudget
    have hab : (a+1)*(b+1) ≤ 4 := by omega
    have ha1 : a=1 := by
      by_contra h
      have hh := Nat.mul_le_mul (show 3 ≤ a+1 by omega) (show 2 ≤ b+1 by omega)
      omega
    have hb1 : b=1 := by
      by_contra h
      have hh := Nat.mul_le_mul (show 2 ≤ a+1 by omega) (show 3 ≤ b+1 by omega)
      omega
    exact Or.inr ⟨p,hp,he,ha1,hb1⟩

/-- Actual count multiplicativity transfers the shift-11 budget to the
residual prime/prime-square alternatives. Coprimality and Q>1 are explicit. -/
theorem exact_factor_budget {x l a b Q : ℕ}
    (hl : l.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b) (hQ : 1 < Q)
    (hx : x = 11^a*l^b*Q) (hcop : (11^a).Coprime (l^b))
    (hcopQ : (11^a*l^b).Coprime Q) (hbudget : x.divisors.card ≤ 13) :
    (Q.Prime ∧ ((a = 1 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1))) ∨
    (∃ p : ℕ, p.Prime ∧ Q = p ^ 2 ∧ a = 1 ∧ b = 1) := by
  have hcard : x.divisors.card = (a+1)*(b+1)*Q.divisors.card := by
    rw [hx, hcopQ.card_divisors_mul, hcop.card_divisors_mul,
      card_prime_pow (by decide : Nat.Prime 11), card_prime_pow hl]
  rw [hcard] at hbudget
  exact quotient_budget a b Q ha hb hQ hbudget

/-- The exponent bounds when Q=1, including the even-a improvement. -/
theorem trivial_cofactor_exponents {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : (a+1)*(b+1) ≤ 13) : a+b ≤ 6 ∧ (a%2=0 → a+b≤5) := by
  have ha5 : a ≤ 5 := by
    by_contra! hbad
    have hm := Nat.mul_le_mul (show 7 ≤ a+1 by omega) (show 2 ≤ b+1 by omega)
    omega
  have hb5 : b ≤ 5 := by
    by_contra! hbad
    have hm := Nat.mul_le_mul (show 2 ≤ a+1 by omega) (show 7 ≤ b+1 by omega)
    omega
  interval_cases a <;> interval_cases b <;> norm_num at *

private theorem square_product_mod {m l p x : ℕ} (hx : x=11*l*p^2) :
    x%m = (11*(l%m)*(p%m)^2)%m := by
  have h1 : 11 ≡ 11 [MOD m] := by rfl
  have h2 : l ≡ l%m [MOD m] := by unfold Nat.ModEq; simp
  have h3 : p ≡ p%m [MOD m] := by unfold Nat.ModEq; simp
  have hh := (h1.mul h2).mul (h3.pow 2)
  change (11*l*p^2)%m = (11*(l%m)*(p%m)^2)%m at hh
  simpa only [← hx] using hh

private theorem table8 : ∀ a b : Fin 8,
    (11*a.val*b.val^2)%8=5 → a.val=7 := by decide
private theorem table3 : ∀ a b : Fin 3,
    (11*a.val*b.val^2)%3=1 → a.val=2 := by decide
private theorem table5 : ∀ a b : Fin 5,
    (11*a.val*b.val^2)%5=4 → a.val=1 ∨ a.val=4 := by decide
private theorem table7 : ∀ a b : Fin 7,
    (11*a.val*b.val^2)%7=3 → a.val=3 ∨ a.val=5 ∨ a.val=6 := by decide
private theorem table13 : ∀ a b : Fin 13,
    (11*a.val*b.val^2)%13=2 →
    a.val=1 ∨ a.val=3 ∨ a.val=4 ∨ a.val=9 ∨ a.val=10 ∨ a.val=12 := by decide

/-- The square alternative forces these exact small-prime residue sets. -/
theorem square_alternative_residues {l p x : ℕ} (hx : x=11*l*p^2)
    (h8 : x%8=5) (h3 : x%3=1) (h5 : x%5=4) (h7 : x%7=3) (h13 : x%13=2) :
    l%8=7 ∧ l%3=2 ∧ (l%5=1 ∨ l%5=4) ∧
    (l%7=3 ∨ l%7=5 ∨ l%7=6) ∧
    (l%13=1 ∨ l%13=3 ∨ l%13=4 ∨ l%13=9 ∨ l%13=10 ∨ l%13=12) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact table8 ⟨l%8,Nat.mod_lt _ (by decide)⟩ ⟨p%8,Nat.mod_lt _ (by decide)⟩
      ((square_product_mod (m:=8) hx).symm.trans h8)
  · exact table3 ⟨l%3,Nat.mod_lt _ (by decide)⟩ ⟨p%3,Nat.mod_lt _ (by decide)⟩
      ((square_product_mod (m:=3) hx).symm.trans h3)
  · exact table5 ⟨l%5,Nat.mod_lt _ (by decide)⟩ ⟨p%5,Nat.mod_lt _ (by decide)⟩
      ((square_product_mod (m:=5) hx).symm.trans h5)
  · exact table7 ⟨l%7,Nat.mod_lt _ (by decide)⟩ ⟨p%7,Nat.mod_lt _ (by decide)⟩
      ((square_product_mod (m:=7) hx).symm.trans h7)
  · exact table13 ⟨l%13,Nat.mod_lt _ (by decide)⟩ ⟨p%13,Nat.mod_lt _ (by decide)⟩
      ((square_product_mod (m:=13) hx).symm.trans h13)

/-- Exact lower threshold for the residual prime, allowing equality in the
prime-square case. This only uses the shape and size conclusions. -/
theorem other_prime_threshold {x l P : ℕ} (hlarge : 11*l^3 < x)
    (hshape : x ≤ 11*l^2*P ∨ x = 11*l*P^2) :
    l < P ∧ x ≤ 11*l*P^2 := by
  have hlt : l < P := by
    by_contra! h
    rcases hshape with h1 | h2
    · have hm := Nat.mul_le_mul_left (11*l^2) h
      have he : 11*l^2*l = 11*l^3 := by ring
      omega
    · have hm := Nat.mul_le_mul_left (11*l) (Nat.mul_le_mul h h)
      have he : 11*l*(l*l) = 11*l^3 := by ring
      rw [pow_two] at h2
      omega
  refine ⟨hlt, ?_⟩
  rcases hshape with h1 | h2
  · calc
      x ≤ 11*l^2*P := h1
      _ = 11*l*(l*P) := by ring
      _ ≤ 11*l*(P*P) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right P hlt.le)
      _ = 11*l*P^2 := by ring
  · omega

#print axioms card_prime_pow
#print axioms prime_or_prime_square_of_card_le_three
#print axioms quotient_budget
#print axioms exact_factor_budget
#print axioms trivial_cofactor_exponents
#print axioms square_alternative_residues
#print axioms other_prime_threshold
end W13GeneralQ13
