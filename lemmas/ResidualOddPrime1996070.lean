import ResidualOddDichotomy6070

/-!
The six possible small prime factors of an odd admissible exponent between
139 and 199 all violate either the successor law or the support residue
constraint. The radix-16 Lucas verifier is adapted from the W154 and
ResidualOddTableCases6070 certificates. The prime-factor selection argument
is from ResidualOddExponentSieve6070.
-/

namespace ResidualOddChains6070

private theorem prime_two_mod_three {n : ℕ} (h : n % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 3 = 2 := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime p hp => exact ⟨p, hp, dvd_refl _, h⟩
  | mul x y ihx ihy =>
    by_cases hx : x % 3 = 2
    · obtain ⟨p, hp, hd, hm⟩ := ihx hx
      exact ⟨p, hp, dvd_mul_of_dvd_left hd y, hm⟩
    have hy : y % 3 = 2 := by
      by_contra hn
      rw [Nat.mul_mod] at h
      rcases (show x % 3 = 0 ∨ x % 3 = 1 by omega) with h₁ | h₁ <;>
        rcases (show y % 3 = 0 ∨ y % 3 = 1 by omega) with h₂ | h₂ <;>
        simp [h₁, h₂] at h
    obtain ⟨p, hp, hd, hm⟩ := ihy hy
    exact ⟨p, hp, dvd_mul_of_dvd_right hd x, hm⟩

private theorem powMod_eq (v b : ℕ) : ∀ (f e : ℕ), e < 16 ^ f →
    @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v)
      (fun _ ih n => (ih (n / 16)) ^ 16 * b ^ (n % 16) % v) f e = b ^ e % v
  | 0, e, h => by
    have he : e = 0 := by rw [pow_zero] at h; omega
    rw [he, pow_zero]
    rfl
  | f + 1, e, h => by
    have hlt : e / 16 < 16 ^ f := by rw [pow_succ] at h; omega
    change (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v)
      (fun _ ih n => (ih (n / 16)) ^ 16 * b ^ (n % 16) % v) f (e / 16)) ^ 16 * b ^ (e % 16) % v = b ^ e % v
    rw [powMod_eq v b f (e / 16) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 16, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

private theorem prime_dvd_prod_pow {q : ℕ} (hq : q.Prime) :
    ∀ (es : List (ℕ × ℕ)), (∀ e ∈ es, e.1.Prime) → q ∣ (es.map (fun e => e.1 ^ e.2)).prod →
      ∃ e ∈ es, q = e.1
  | [], _, hd => by
    rw [List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    exact absurd hd hq.ne_one
  | e :: t, hp, hd => by
    rw [List.map_cons, List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h1 | h2
    · exact ⟨e, List.mem_cons_self,
        (Nat.prime_dvd_prime_iff_eq hq (hp e List.mem_cons_self)).mp (hq.dvd_of_dvd_pow h1)⟩
    · obtain ⟨x, hx, rfl⟩ := prime_dvd_prod_pow hq t (fun a ha => hp a (List.mem_cons_of_mem _ ha)) h2
      exact ⟨x, List.mem_cons_of_mem _ hx, rfl⟩

private theorem prime_of_lucas (p g fuel : ℕ) (es : List (ℕ × ℕ)) (hp2 : 2 ≤ p) (hlt : p < 16 ^ fuel)
    (hfac : p - 1 = (es.map (fun e => e.1 ^ e.2)).prod)
    (hpr : ∀ e ∈ es, e.1.Prime)
    (hferm : @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % p)
      (fun _ ih n => (ih (n / 16)) ^ 16 * g ^ (n % 16) % p) fuel (p - 1) = 1)
    (hord : es.all (fun e =>
      @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % p)
        (fun _ ih n => (ih (n / 16)) ^ 16 * g ^ (n % 16) % p) fuel ((p - 1) / e.1) != 1) = true) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  have hcast : ∀ e : ℕ, (g : ZMod p) ^ e = 1 ↔ g ^ e % p = 1 := fun e => by
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    change g ^ e % p = 1 % p ↔ g ^ e % p = 1
    rw [h1p]
  refine lucas_primality p (g : ZMod p) ?_ ?_
  · rw [hcast, ← powMod_eq p g fuel (p - 1) (by omega)]
    exact hferm
  · intro q hq hqd
    rw [hfac] at hqd
    obtain ⟨e, he, rfl⟩ := prime_dvd_prod_pow hq es hpr hqd
    have hne := List.all_eq_true.mp hord e he
    rw [bne_iff_ne] at hne
    intro heq
    rw [hcast, ← powMod_eq p g fuel ((p - 1) / e.1) (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))] at heq
    exact hne heq


private theorem prime_4506937 : Nat.Prime 4506937 :=
  prime_of_lucas 4506937 11 6 [(2, 3), (3, 1), (7, 1), (139, 1), (193, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 139)
      · exact (by norm_num : Nat.Prime 193))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1367 : Nat.Prime 1367 :=
  prime_of_lucas 1367 5 3 [(2, 1), (683, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 683))
    (by decide +kernel) (by decide +kernel)

private theorem prime_18717738334417 : Nat.Prime 18717738334417 :=
  prime_of_lucas 18717738334417 5 12 [(2, 4), (3, 2), (11, 1), (19, 1), (23, 1), (131, 1), (151, 1), (1367, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 131)
      · exact (by norm_num : Nat.Prime 151)
      · exact prime_1367)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2351 : Nat.Prime 2351 :=
  prime_of_lucas 2351 13 3 [(2, 1), (5, 2), (47, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 47))
    (by decide +kernel) (by decide +kernel)

private theorem prime_158927 : Nat.Prime 158927 :=
  prime_of_lucas 158927 5 5 [(2, 1), (229, 1), (347, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 229)
      · exact (by norm_num : Nat.Prime 347))
    (by decide +kernel) (by decide +kernel)

private theorem prime_64206509 : Nat.Prime 64206509 :=
  prime_of_lucas 64206509 2 7 [(2, 2), (101, 1), (158927, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 101)
      · exact prime_158927)
    (by decide +kernel) (by decide +kernel)

private theorem prime_3980803559 : Nat.Prime 3980803559 :=
  prime_of_lucas 3980803559 13 8 [(2, 1), (31, 1), (64206509, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 31)
      · exact prime_64206509)
    (by decide +kernel) (by decide +kernel)

/-- A component divisor congruent to 2 modulo 3 contains a forbidden supported prime. -/
theorem component_two_mod_three_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) {d m : ℕ} (hm : m % 3 = 2)
    (comp : m ∣ 2^d+1) : ¬d ∣ a := by
  intro hd
  obtain ⟨p, hp, pm, res⟩ := prime_two_mod_three hm
  exact support_residue S ha hq avoid pr bal (seed_mem S ha hd pr supply hp (pm.trans comp)) res

theorem index_139_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) : ¬139 ∣ a := by
  intro hd
  have mem : 4506937 ∈ S := seed_mem S ha hd pr supply prime_4506937 (by decide)
  have f := successor_forces S ha hq avoid pr bal mem (by norm_num : Nat.Prime 17) (by decide) (by decide) (by decide)
  have g := successor_forces S ha hq avoid pr bal mem (by norm_num : Nat.Prime 71) (by decide) (by decide) (by decide)
  omega

theorem index_151_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) : ¬151 ∣ a := by
  intro hd
  have mem : 18717738334417 ∈ S := seed_mem S ha hd pr supply prime_18717738334417 (by decide)
  have f := successor_forces S ha hq avoid pr bal mem prime_2351 (by decide) (by decide) (by decide)
  have g := successor_forces S ha hq avoid pr bal mem prime_3980803559 (by decide) (by decide) (by decide)
  omega

theorem index_157_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) : ¬157 ∣ a :=
  component_two_mod_three_excluded S ha hq avoid pr supply bal
    (m := 17751783757817897) (by decide) (by decide)

theorem index_163_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) : ¬163 ∣ a :=
  component_two_mod_three_excluded S ha hq avoid pr supply bal
    (m := 1023398150341859) (by decide) (by decide)

theorem index_181_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) : ¬181 ∣ a :=
  component_two_mod_three_excluded S ha hq avoid pr supply bal
    (m := 1811) (by decide) (by decide)

theorem index_193_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) : ¬193 ∣ a :=
  component_two_mod_three_excluded S ha hq avoid pr supply bal
    (m := 6563) (by decide) (by decide)

theorem residual_prime_at_least_199 {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) (large : 127 < a) :
    ∃ p : ℕ, p.Prime ∧ 199 ≤ p ∧ p % 6 = 1 ∧ p ∣ a := by
  obtain ⟨p, hp, lb, res, pa⟩ := residual_prime_at_least_139 S ha hq avoid pr supply bal large
  refine ⟨p, hp, ?_, res, pa⟩
  by_contra bad
  have choices : p = 139 ∨ p = 145 ∨ p = 151 ∨ p = 157 ∨ p = 163 ∨ p = 169 ∨ p = 175 ∨ p = 181 ∨ p = 187 ∨ p = 193 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact index_139_excluded S ha hq avoid pr supply bal pa
  · exact (by norm_num : ¬ Nat.Prime 145) hp
  · exact index_151_excluded S ha hq avoid pr supply bal pa
  · exact index_157_excluded S ha hq avoid pr supply bal pa
  · exact index_163_excluded S ha hq avoid pr supply bal pa
  · exact (by norm_num : ¬ Nat.Prime 169) hp
  · exact (by norm_num : ¬ Nat.Prime 175) hp
  · exact index_181_excluded S ha hq avoid pr supply bal pa
  · exact (by norm_num : ¬ Nat.Prime 187) hp
  · exact index_193_excluded S ha hq avoid pr supply bal pa

theorem residual_odd_dichotomy_199 {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    a = 1 ∨ a = 7 ∨ a = 13 ∨ a = 19 ∨
      ∃ p : ℕ, p.Prime ∧ 199 ≤ p ∧ p % 6 = 1 ∧ p ∣ a := by
  by_cases small : a ≤ 127
  · rcases sharp_divisors_through_127 S ha hq avoid pr supply bal (dvd_refl a) small with
      h | h | h | h <;> simp [h]
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      (residual_prime_at_least_199 S ha hq avoid pr supply bal (by omega)))))

end ResidualOddChains6070
