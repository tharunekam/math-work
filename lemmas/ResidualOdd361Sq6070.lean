import ResidualOddTableCases6070

/-!
Successor of a prime dividing the index 361 component excludes every
multiple of 361 from the residual odd-exponent balance. The radix-16
Lucas verifier is adapted from W154 Repeated53Levels and the established
ResidualOddTableCases6070 certificates.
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


private theorem prime_56393 : Nat.Prime 56393 :=
  prime_of_lucas 56393 3 4 [(2, 3), (7, 1), (19, 1), (53, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 53))
    (by decide +kernel) (by decide +kernel)

private theorem prime_112787 : Nat.Prime 112787 :=
  prime_of_lucas 112787 2 5 [(2, 1), (56393, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_56393)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1087 : Nat.Prime 1087 :=
  prime_of_lucas 1087 3 3 [(2, 1), (3, 1), (181, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 181))
    (by decide +kernel) (by decide +kernel)

private theorem prime_358711 : Nat.Prime 358711 :=
  prime_of_lucas 358711 3 5 [(2, 1), (3, 1), (5, 1), (11, 1), (1087, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact prime_1087)
    (by decide +kernel) (by decide +kernel)

private theorem prime_4304533 : Nat.Prime 4304533 :=
  prime_of_lucas 4304533 2 6 [(2, 2), (3, 1), (358711, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_358711)
    (by decide +kernel) (by decide +kernel)

private theorem prime_17218133 : Nat.Prime 17218133 :=
  prime_of_lucas 17218133 2 7 [(2, 2), (4304533, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_4304533)
    (by decide +kernel) (by decide +kernel)

private theorem prime_19419815666711 : Nat.Prime 19419815666711 :=
  prime_of_lucas 19419815666711 11 12 [(2, 1), (5, 1), (112787, 1), (17218133, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_112787
      · exact prime_17218133)
    (by decide +kernel) (by decide +kernel)

private theorem prime_3091013220039056449 : Nat.Prime 3091013220039056449 :=
  prime_of_lucas 3091013220039056449 13 16 [(2, 6), (3, 1), (829, 1), (19419815666711, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 829)
      · exact prime_19419815666711)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1109 : Nat.Prime 1109 :=
  prime_of_lucas 1109 2 3 [(2, 2), (277, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 277))
    (by decide +kernel) (by decide +kernel)

private theorem prime_53233 : Nat.Prime 53233 :=
  prime_of_lucas 53233 5 4 [(2, 4), (3, 1), (1109, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_1109)
    (by decide +kernel) (by decide +kernel)

private theorem prime_5494301 : Nat.Prime 5494301 :=
  prime_of_lucas 5494301 2 6 [(2, 2), (5, 2), (7, 1), (47, 1), (167, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 47)
      · exact (by norm_num : Nat.Prime 167))
    (by decide +kernel) (by decide +kernel)

private theorem prime_472509887 : Nat.Prime 472509887 :=
  prime_of_lucas 472509887 5 8 [(2, 1), (43, 1), (5494301, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 43)
      · exact prime_5494301)
    (by decide +kernel) (by decide +kernel)

private theorem prime_32039950417697 : Nat.Prime 32039950417697 :=
  prime_of_lucas 32039950417697 3 12 [(2, 5), (13, 1), (163, 1), (472509887, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 163)
      · exact prime_472509887)
    (by decide +kernel) (by decide +kernel)

private theorem prime_3411165361170528803 : Nat.Prime 3411165361170528803 :=
  prime_of_lucas 3411165361170528803 2 16 [(2, 1), (53233, 1), (32039950417697, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_53233
      · exact prime_32039950417697)
    (by decide +kernel) (by decide +kernel)

private theorem prime_6874301617534827509350575768454356245025403 : Nat.Prime 6874301617534827509350575768454356245025403 :=
  prime_of_lucas 6874301617534827509350575768454356245025403 3 36 [(2, 1), (3, 1), (7, 1), (19, 2), (43, 1), (3091013220039056449, 1), (3411165361170528803, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 43)
      · exact prime_3091013220039056449
      · exact prime_3411165361170528803)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1051 : Nat.Prime 1051 :=
  prime_of_lucas 1051 7 3 [(2, 1), (3, 1), (5, 2), (7, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7))
    (by decide +kernel) (by decide +kernel)

private theorem prime_12613 : Nat.Prime 12613 :=
  prime_of_lucas 12613 2 4 [(2, 2), (3, 1), (1051, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_1051)
    (by decide +kernel) (by decide +kernel)

private theorem prime_126131 : Nat.Prime 126131 :=
  prime_of_lucas 126131 2 5 [(2, 1), (5, 1), (12613, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_12613)
    (by decide +kernel) (by decide +kernel)

set_option exponentiation.threshold 361 in
theorem index_361_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) : ¬361 ∣ a := by
  intro hd
  have first := index_19_forces S ha hq avoid pr supply bal ((by decide : 19 ∣ 361).trans hd)
  have mem : 6874301617534827509350575768454356245025403 ∈ S :=
    seed_mem S ha hd pr supply prime_6874301617534827509350575768454356245025403 (by decide)
  have next := successor_forces S ha hq avoid pr bal mem prime_126131
    (by decide) (by decide) (by decide)
  omega

theorem nineteen_powers_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) {t : ℕ} (ht : 2 ≤ t) : ¬19^t ∣ a :=
  fun h => index_361_excluded S ha hq avoid pr supply bal ((pow_dvd_pow 19 ht).trans h)

end ResidualOddChains6070
