import ResidualOddChains6070
import Mathlib.NumberTheory.LucasPrimality

/-!
Explicit successor chains exclude odd-exponent indices 31, 49 and 67.
The Lucas certificates use the radix-16 verifier adapted from W154's
Repeated53Levels and the swarm's registered level-18 catalogue.
-/

namespace ResidualOddChains6070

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

private theorem prime_715827883 : Nat.Prime 715827883 :=
  prime_of_lucas 715827883 5 8 [(2, 1), (3, 1), (7, 1), (11, 1), (31, 1), (151, 1), (331, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 31)
      · exact (by norm_num : Nat.Prime 151)
      · exact (by norm_num : Nat.Prime 331))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2179 : Nat.Prime 2179 :=
  prime_of_lucas 2179 7 3 [(2, 1), (3, 2), (11, 2)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3033169 : Nat.Prime 3033169 :=
  prime_of_lucas 3033169 7 6 [(2, 4), (3, 1), (29, 1), (2179, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 29)
      · exact prime_2179)
    (by decide +kernel) (by decide +kernel)

private theorem prime_5419 : Nat.Prime 5419 :=
  prime_of_lucas 5419 3 4 [(2, 1), (3, 2), (7, 1), (43, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 43))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4363953127297 : Nat.Prime 4363953127297 :=
  prime_of_lucas 4363953127297 5 11 [(2, 7), (3, 1), (7, 2), (127, 1), (337, 1), (5419, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 127)
      · exact (by norm_num : Nat.Prime 337)
      · exact prime_5419)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1058389 : Nat.Prime 1058389 :=
  prime_of_lucas 1058389 2 6 [(2, 2), (3, 1), (89, 1), (991, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 89)
      · exact (by norm_num : Nat.Prime 991))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2385608807 : Nat.Prime 2385608807 :=
  prime_of_lucas 2385608807 5 8 [(2, 1), (7, 2), (23, 1), (1058389, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 23)
      · exact prime_1058389)
    (by decide +kernel) (by decide +kernel)

private theorem prime_6713103182899 : Nat.Prime 6713103182899 :=
  prime_of_lucas 6713103182899 19 11 [(2, 1), (3, 1), (7, 1), (67, 1), (2385608807, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 67)
      · exact prime_2385608807)
    (by decide +kernel) (by decide +kernel)

theorem thirty_one_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    ¬31 ∣ a := by
  intro hd
  have seed : 715827883 ∈ S := seed_mem S ha hd pr supply prime_715827883 (by decide)
  have forced : q = 59 :=
    successor_forces S ha hq avoid pr bal seed (by norm_num) (by decide) (by decide) (by decide)
  have mid : 3033169 ∈ S := (successor_mem_or_eq S hq pr bal seed prime_3033169
    (by decide) (by decide)).resolve_right (by omega)
  have other : q = 5 :=
    successor_forces S ha hq avoid pr bal mid (by norm_num) (by decide) (by decide) (by decide)
  omega

theorem forty_nine_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    ¬49 ∣ a := by
  intro hd
  have forced := seven_forces_eleven S ha hq avoid pr supply bal ((by decide : 7 ∣ 49).trans hd)
  have seed : 4363953127297 ∈ S := seed_mem S ha hd pr supply prime_4363953127297 (by decide)
  have mid : 19 ∈ S := (successor_mem_or_eq S hq pr bal seed (by norm_num : Nat.Prime 19)
    (by decide) (by decide)).resolve_right (by omega)
  have other : q = 5 :=
    successor_forces S ha hq avoid pr bal mid (by norm_num) (by decide) (by decide) (by decide)
  omega

theorem sixty_seven_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    ¬67 ∣ a := by
  intro hd
  have seed : 6713103182899 ∈ S := seed_mem S ha hd pr supply prime_6713103182899 (by decide)
  have forced : q = 5 :=
    successor_forces S ha hq avoid pr bal seed (by norm_num) (by decide) (by decide) (by decide)
  have other : q = 521 :=
    successor_forces S ha hq avoid pr bal seed (by norm_num) (by decide) (by decide) (by decide)
  omega

end ResidualOddChains6070
