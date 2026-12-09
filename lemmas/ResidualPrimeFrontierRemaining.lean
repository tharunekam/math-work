import ResidualPrimeFrontier199

/-!
Successor conflicts at the four remaining eligible prime indices below 523.
The prime tests use fully factored Lucas certificates and the radix-16
verification argument of W154's Repeated53Levels.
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


private theorem prime_16417 : Nat.Prime 16417 :=
  prime_of_lucas 16417 10 4 [(2, 5), (3, 3), (19, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 19))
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

private theorem prime_4703 : Nat.Prime 4703 :=
  prime_of_lucas 4703 5 4 [(2, 1), (2351, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_2351)
    (by decide +kernel) (by decide +kernel)

private theorem prime_25792643401363 : Nat.Prime 25792643401363 :=
  prime_of_lucas 25792643401363 3 12 [(2, 1), (3, 2), (67, 1), (277, 1), (16417, 1), (4703, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 67)
      · exact (by norm_num : Nat.Prime 277)
      · exact prime_16417
      · exact prime_4703)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1249 : Nat.Prime 1249 :=
  prime_of_lucas 1249 7 3 [(2, 5), (3, 1), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1613 : Nat.Prime 1613 :=
  prime_of_lucas 1613 3 3 [(2, 2), (13, 1), (31, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 31))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2731 : Nat.Prime 2731 :=
  prime_of_lucas 2731 3 3 [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3121 : Nat.Prime 3121 :=
  prime_of_lucas 3121 7 3 [(2, 4), (3, 1), (5, 1), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem prime_8191 : Nat.Prime 8191 :=
  prime_of_lucas 8191 17 4 [(2, 1), (3, 2), (5, 1), (7, 1), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem prime_21841 : Nat.Prime 21841 :=
  prime_of_lucas 21841 11 4 [(2, 4), (3, 1), (5, 1), (7, 1), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem prime_121369 : Nat.Prime 121369 :=
  prime_of_lucas 121369 7 5 [(2, 3), (3, 1), (13, 1), (389, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 389))
    (by decide +kernel) (by decide +kernel)

private theorem prime_858001 : Nat.Prime 858001 :=
  prime_of_lucas 858001 17 5 [(2, 4), (3, 1), (5, 3), (11, 1), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem prime_22366891 : Nat.Prime 22366891 :=
  prime_of_lucas 22366891 3 7 [(2, 1), (3, 2), (5, 1), (7, 1), (13, 1), (2731, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 13)
      · exact prime_2731)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1237 : Nat.Prime 1237 :=
  prime_of_lucas 1237 2 3 [(2, 2), (3, 1), (103, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 103))
    (by decide +kernel) (by decide +kernel)

private theorem prime_49481 : Nat.Prime 49481 :=
  prime_of_lucas 49481 3 4 [(2, 3), (5, 1), (1237, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_1237)
    (by decide +kernel) (by decide +kernel)

private theorem prime_308761441 : Nat.Prime 308761441 :=
  prime_of_lucas 308761441 17 8 [(2, 5), (3, 1), (5, 1), (13, 1), (49481, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 13)
      · exact prime_49481)
    (by decide +kernel) (by decide +kernel)

private theorem prime_90841 : Nat.Prime 90841 :=
  prime_of_lucas 90841 17 5 [(2, 3), (3, 1), (5, 1), (757, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 757))
    (by decide +kernel) (by decide +kernel)

private theorem prime_137089 : Nat.Prime 137089 :=
  prime_of_lucas 137089 11 5 [(2, 7), (3, 2), (7, 1), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

private theorem prime_84159375948762099254554456081 : Nat.Prime 84159375948762099254554456081 :=
  prime_of_lucas 84159375948762099254554456081 83 25 [(2, 4), (3, 2), (5, 1), (7, 1), (13, 1), (17, 1), (97, 1), (257, 1), (421, 1), (673, 1), (859, 1), (90841, 1), (137089, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 97)
      · exact (by norm_num : Nat.Prime 257)
      · exact (by norm_num : Nat.Prime 421)
      · exact (by norm_num : Nat.Prime 673)
      · exact (by norm_num : Nat.Prime 859)
      · exact prime_90841
      · exact prime_137089)
    (by decide +kernel) (by decide +kernel)

private theorem prime_5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 : Nat.Prime 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 :=
  prime_of_lucas 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 7 78 [(2, 1), (3, 1), (5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (79, 1), (157, 1), (241, 1), (313, 1), (1249, 1), (1613, 1), (2731, 1), (3121, 1), (8191, 1), (21841, 1), (121369, 1), (858001, 1), (22366891, 1), (308761441, 1), (84159375948762099254554456081, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 53)
      · exact (by norm_num : Nat.Prime 79)
      · exact (by norm_num : Nat.Prime 157)
      · exact (by norm_num : Nat.Prime 241)
      · exact (by norm_num : Nat.Prime 313)
      · exact prime_1249
      · exact prime_1613
      · exact prime_2731
      · exact prime_3121
      · exact prime_8191
      · exact prime_21841
      · exact prime_121369
      · exact prime_858001
      · exact prime_22366891
      · exact prime_308761441
      · exact prime_84159375948762099254554456081)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2837017 : Nat.Prime 2837017 :=
  prime_of_lucas 2837017 15 6 [(2, 3), (3, 2), (7, 1), (13, 1), (433, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 433))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4903 : Nat.Prime 4903 :=
  prime_of_lucas 4903 3 4 [(2, 1), (3, 1), (19, 1), (43, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 43))
    (by decide +kernel) (by decide +kernel)

private theorem prime_12301 : Nat.Prime 12301 :=
  prime_of_lucas 12301 2 4 [(2, 2), (3, 1), (5, 2), (41, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 41))
    (by decide +kernel) (by decide +kernel)

private theorem prime_45957593887 : Nat.Prime 45957593887 :=
  prime_of_lucas 45957593887 3 9 [(2, 1), (3, 1), (127, 1), (4903, 1), (12301, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 127)
      · exact prime_4903
      · exact prime_12301)
    (by decide +kernel) (by decide +kernel)

private theorem prime_25644337388947 : Nat.Prime 25644337388947 :=
  prime_of_lucas 25644337388947 2 12 [(2, 1), (3, 2), (31, 1), (45957593887, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 31)
      · exact prime_45957593887)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1203329 : Nat.Prime 1203329 :=
  prime_of_lucas 1203329 3 6 [(2, 7), (7, 1), (17, 1), (79, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 79))
    (by decide +kernel) (by decide +kernel)

private theorem prime_6733 : Nat.Prime 6733 :=
  prime_of_lucas 6733 2 4 [(2, 2), (3, 2), (11, 1), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

private theorem prime_16111 : Nat.Prime 16111 :=
  prime_of_lucas 16111 7 4 [(2, 1), (3, 2), (5, 1), (179, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 179))
    (by decide +kernel) (by decide +kernel)

private theorem prime_99759313 : Nat.Prime 99759313 :=
  prime_of_lucas 99759313 7 7 [(2, 4), (3, 2), (43, 1), (16111, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 43)
      · exact prime_16111)
    (by decide +kernel) (by decide +kernel)

private theorem prime_53870029021 : Nat.Prime 53870029021 :=
  prime_of_lucas 53870029021 10 9 [(2, 2), (3, 3), (5, 1), (99759313, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_99759313)
    (by decide +kernel) (by decide +kernel)

private theorem prime_6224050496636423881 : Nat.Prime 6224050496636423881 :=
  prime_of_lucas 6224050496636423881 19 16 [(2, 3), (3, 1), (5, 1), (11, 1), (13, 1), (6733, 1), (53870029021, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 13)
      · exact prime_6733
      · exact prime_53870029021)
    (by decide +kernel) (by decide +kernel)

private theorem prime_86937537337017568769809 : Nat.Prime 86937537337017568769809 :=
  prime_of_lucas 86937537337017568769809 7 20 [(2, 4), (3, 2), (97, 1), (6224050496636423881, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 97)
      · exact prime_6224050496636423881)
    (by decide +kernel) (by decide +kernel)

private theorem prime_8159927869564849092796028544559 : Nat.Prime 8159927869564849092796028544559 :=
  prime_of_lucas 8159927869564849092796028544559 3 26 [(2, 1), (3, 1), (13, 1), (1203329, 1), (86937537337017568769809, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact prime_1203329
      · exact prime_86937537337017568769809)
    (by decide +kernel) (by decide +kernel)

private theorem prime_6885357560205319573060633896800918448254904729193 : Nat.Prime 6885357560205319573060633896800918448254904729193 :=
  prime_of_lucas 6885357560205319573060633896800918448254904729193 5 41 [(2, 3), (3, 2), (457, 1), (25644337388947, 1), (8159927869564849092796028544559, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 457)
      · exact prime_25644337388947
      · exact prime_8159927869564849092796028544559)
    (by decide +kernel) (by decide +kernel)

private theorem prime_39439 : Nat.Prime 39439 :=
  prime_of_lucas 39439 3 4 [(2, 1), (3, 2), (7, 1), (313, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 313))
    (by decide +kernel) (by decide +kernel)

private theorem prime_6203 : Nat.Prime 6203 :=
  prime_of_lucas 6203 2 4 [(2, 1), (7, 1), (443, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 443))
    (by decide +kernel) (by decide +kernel)

private theorem prime_148873 : Nat.Prime 148873 :=
  prime_of_lucas 148873 11 5 [(2, 3), (3, 1), (6203, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_6203)
    (by decide +kernel) (by decide +kernel)

private theorem prime_88079 : Nat.Prime 88079 :=
  prime_of_lucas 88079 31 5 [(2, 1), (47, 1), (937, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 47)
      · exact (by norm_num : Nat.Prime 937))
    (by decide +kernel) (by decide +kernel)

private theorem prime_516319099 : Nat.Prime 516319099 :=
  prime_of_lucas 516319099 2 8 [(2, 1), (3, 1), (977, 1), (88079, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 977)
      · exact prime_88079)
    (by decide +kernel) (by decide +kernel)

private theorem prime_104179 : Nat.Prime 104179 :=
  prime_of_lucas 104179 2 5 [(2, 1), (3, 1), (97, 1), (179, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 97)
      · exact (by norm_num : Nat.Prime 179))
    (by decide +kernel) (by decide +kernel)

private theorem prime_6667457 : Nat.Prime 6667457 :=
  prime_of_lucas 6667457 3 6 [(2, 6), (104179, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_104179)
    (by decide +kernel) (by decide +kernel)

private theorem prime_441710011 : Nat.Prime 441710011 :=
  prime_of_lucas 441710011 2 8 [(2, 1), (3, 4), (5, 1), (7, 2), (31, 1), (359, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 31)
      · exact (by norm_num : Nat.Prime 359))
    (by decide +kernel) (by decide +kernel)

private theorem prime_17670495028872163 : Nat.Prime 17670495028872163 :=
  prime_of_lucas 17670495028872163 2 14 [(2, 1), (3, 1), (6667457, 1), (441710011, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_6667457
      · exact prime_441710011)
    (by decide +kernel) (by decide +kernel)

private theorem prime_32027 : Nat.Prime 32027 :=
  prime_of_lucas 32027 2 4 [(2, 1), (67, 1), (239, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 67)
      · exact (by norm_num : Nat.Prime 239))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4871 : Nat.Prime 4871 :=
  prime_of_lucas 4871 11 4 [(2, 1), (5, 1), (487, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 487))
    (by decide +kernel) (by decide +kernel)

private theorem prime_126311 : Nat.Prime 126311 :=
  prime_of_lucas 126311 23 5 [(2, 1), (5, 1), (17, 1), (743, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 743))
    (by decide +kernel) (by decide +kernel)

private theorem prime_406072181461 : Nat.Prime 406072181461 :=
  prime_of_lucas 406072181461 2 10 [(2, 2), (3, 1), (5, 1), (11, 1), (4871, 1), (126311, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact prime_4871
      · exact prime_126311)
    (by decide +kernel) (by decide +kernel)

private theorem prime_42007034230754173811 : Nat.Prime 42007034230754173811 :=
  prime_of_lucas 42007034230754173811 2 17 [(2, 1), (5, 1), (17, 1), (19, 1), (32027, 1), (406072181461, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 19)
      · exact prime_32027
      · exact prime_406072181461)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1031 : Nat.Prime 1031 :=
  prime_of_lucas 1031 14 3 [(2, 1), (5, 1), (103, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 103))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2063 : Nat.Prime 2063 :=
  prime_of_lucas 2063 5 3 [(2, 1), (1031, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_1031)
    (by decide +kernel) (by decide +kernel)

private theorem prime_337837 : Nat.Prime 337837 :=
  prime_of_lucas 337837 5 5 [(2, 2), (3, 1), (47, 1), (599, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 47)
      · exact (by norm_num : Nat.Prime 599))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1393915463 : Nat.Prime 1393915463 :=
  prime_of_lucas 1393915463 5 8 [(2, 1), (2063, 1), (337837, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_2063
      · exact prime_337837)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1262887409479 : Nat.Prime 1262887409479 :=
  prime_of_lucas 1262887409479 6 11 [(2, 1), (3, 1), (151, 1), (1393915463, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 151)
      · exact prime_1393915463)
    (by decide +kernel) (by decide +kernel)

private theorem prime_4441 : Nat.Prime 4441 :=
  prime_of_lucas 4441 21 4 [(2, 3), (3, 1), (5, 1), (37, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 37))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2671 : Nat.Prime 2671 :=
  prime_of_lucas 2671 7 3 [(2, 1), (3, 1), (5, 1), (89, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 89))
    (by decide +kernel) (by decide +kernel)

private theorem prime_363257 : Nat.Prime 363257 :=
  prime_of_lucas 363257 3 5 [(2, 3), (17, 1), (2671, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 17)
      · exact prime_2671)
    (by decide +kernel) (by decide +kernel)

private theorem prime_810861401403659 : Nat.Prime 810861401403659 :=
  prime_of_lucas 810861401403659 2 13 [(2, 1), (11, 2), (31, 1), (67, 1), (4441, 1), (363257, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 31)
      · exact (by norm_num : Nat.Prime 67)
      · exact prime_4441
      · exact prime_363257)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1292321638187455252994177180183 : Nat.Prime 1292321638187455252994177180183 :=
  prime_of_lucas 1292321638187455252994177180183 5 26 [(2, 1), (631, 1), (1262887409479, 1), (810861401403659, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 631)
      · exact prime_1262887409479
      · exact prime_810861401403659)
    (by decide +kernel) (by decide +kernel)

private theorem prime_21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 : Nat.Prime 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 :=
  prime_of_lucas 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 7 74 [(2, 3), (3, 1), (311, 1), (39439, 1), (148873, 1), (516319099, 1), (17670495028872163, 1), (42007034230754173811, 1), (1292321638187455252994177180183, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 311)
      · exact prime_39439
      · exact prime_148873
      · exact prime_516319099
      · exact prime_17670495028872163
      · exact prime_42007034230754173811
      · exact prime_1292321638187455252994177180183)
    (by decide +kernel) (by decide +kernel)

private theorem coprime_successors_impossible {a q j b v r t : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S,p)) (vm : v ∈ S)
    (rm : r%3=2) (ro : ¬2 ∣ r) (rd : r ∣ 1+v) (tm : t%3=2) (todd : ¬2 ∣ t)
    (td : t ∣ 1+v) (cop : r.Coprime t) : False := by
  have qr := (forced_factor_of_successor S ha hq avoid pr bal vm rm ro rd).1
  have qt := (forced_factor_of_successor S ha hq avoid pr bal vm tm todd td).1
  have v := Nat.dvd_gcd qr qt
  rw [cop] at v
  exact hq.ne_one (Nat.dvd_one.mp v)

theorem index_277_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) : ¬277 ∣ a := by
  intro hd
  have component : 25792643401363 ∣ 2^277+1 := by
    refine ⟨9414840028199037052033893154627868307617631404861535384607003037468571,?_⟩
    calc
      (2:ℕ)^277+1 = 2^138*2^139+1 := by rw [←pow_add]
      _ = _ := by decide
  have mem : 25792643401363 ∈ S := seed_mem S ha hd pr supply prime_25792643401363 component
  exact coprime_successors_impossible S ha hq avoid pr bal mem (r:=113) (t:=131)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem index_313_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) : ¬313 ∣ a := by
  intro hd
  have component : 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 ∣ 2^313+1 := by
    refine ⟨3,?_⟩
    calc
      (2:ℕ)^313+1 = 2^156*2^157+1 := by rw [←pow_add]
      _ = _ := by decide
  have mem : 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 ∈ S := seed_mem S ha hd pr supply prime_5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 component
  obtain ⟨div,res⟩ := forced_factor_of_successor S ha hq avoid pr bal mem (D := 64067) (by decide) (by decide) (by decide)
  have diff : q ≠ 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 := by rintro rfl; norm_num at res
  have mid : 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 ∈ S := (successor_mem_or_eq S hq pr bal mem prime_21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 (by decide) (by decide)).resolve_right diff
  have five := successor_forces S ha hq avoid pr bal mid (by norm_num : Nat.Prime 5) (by decide) (by decide) (by decide)
  exact (by decide : ¬5 ∣ 64067) (five ▸ div)

theorem index_433_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) : ¬433 ∣ a := by
  intro hd
  have component : 2837017 ∣ 2^433+1 := by
    refine ⟨7818549396414092293640578633524109875792600679871334081312814355683089125812430797672271702578136339958177792974532255052329,?_⟩
    calc
      (2:ℕ)^433+1 = 2^216*2^217+1 := by rw [←pow_add]
      _ = _ := by decide
  have mem : 2837017 ∈ S := seed_mem S ha hd pr supply prime_2837017 component
  exact coprime_successors_impossible S ha hq avoid pr bal mem (r:=71) (t:=19979)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem index_457_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) : ¬457 ∣ a := by
  intro hd
  have component : 6885357560205319573060633896800918448254904729193 ∣ 2^457+1 := by
    refine ⟨54048235488913892705085513064012293080730516243216531141981816640082750281379378427916761,?_⟩
    calc
      (2:ℕ)^457+1 = 2^228*2^229+1 := by rw [←pow_add]
      _ = _ := by decide
  have mem : 6885357560205319573060633896800918448254904729193 ∈ S := seed_mem S ha hd pr supply prime_6885357560205319573060633896800918448254904729193 component
  exact coprime_successors_impossible S ha hq avoid pr bal mem (r:=1451) (t:=1529776463693)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end ResidualOddChains6070
