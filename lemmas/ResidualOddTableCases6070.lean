import ResidualOddFurther6070
import ResidualOddExponentSieve6070
import Mathlib.NumberTheory.LucasPrimality

/-!
Prime successor chains constrain every divisor through 127 of an admissible odd exponent.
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


private theorem prime_174763 : Nat.Prime 174763 :=
  prime_of_lucas 174763 17 5 [(2, 1), (3, 2), (7, 1), (19, 1), (73, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 73))
    (by decide +kernel) (by decide +kernel)

private theorem prime_43691 : Nat.Prime 43691 :=
  prime_of_lucas 43691 6 4 [(2, 1), (5, 1), (17, 1), (257, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 257))
    (by decide +kernel) (by decide +kernel)

private theorem prime_116131 : Nat.Prime 116131 :=
  prime_of_lucas 116131 2 5 [(2, 1), (3, 1), (5, 1), (7, 2), (79, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 79))
    (by decide +kernel) (by decide +kernel)

private theorem prime_25781083 : Nat.Prime 25781083 :=
  prime_of_lucas 25781083 5 7 [(2, 1), (3, 1), (37, 1), (116131, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 37)
      · exact prime_116131)
    (by decide +kernel) (by decide +kernel)

private theorem prime_8221 : Nat.Prime 8221 :=
  prime_of_lucas 8221 2 4 [(2, 2), (3, 1), (5, 1), (137, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 137))
    (by decide +kernel) (by decide +kernel)

private theorem prime_920753 : Nat.Prime 920753 :=
  prime_of_lucas 920753 3 5 [(2, 4), (7, 1), (8221, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_8221)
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

private theorem prime_2932031007403 : Nat.Prime 2932031007403 :=
  prime_of_lucas 2932031007403 3 11 [(2, 1), (3, 1), (7, 2), (43, 1), (127, 1), (337, 1), (5419, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 43)
      · exact (by norm_num : Nat.Prime 127)
      · exact (by norm_num : Nat.Prime 337)
      · exact prime_5419)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1123 : Nat.Prime 1123 :=
  prime_of_lucas 1123 2 3 [(2, 1), (3, 1), (11, 1), (17, 1)]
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

private theorem prime_2991673 : Nat.Prime 2991673 :=
  prime_of_lucas 2991673 7 6 [(2, 3), (3, 2), (37, 1), (1123, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 37)
      · exact prime_1123)
    (by decide +kernel) (by decide +kernel)

private theorem prime_8831418697 : Nat.Prime 8831418697 :=
  prime_of_lucas 8831418697 15 9 [(2, 3), (3, 2), (41, 1), (2991673, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 41)
      · exact prime_2991673)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1321 : Nat.Prime 1321 :=
  prime_of_lucas 1321 13 3 [(2, 3), (3, 1), (5, 1), (11, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11))
    (by decide +kernel) (by decide +kernel)

private theorem prime_768614336404564651 : Nat.Prime 768614336404564651 :=
  prime_of_lucas 768614336404564651 3 15 [(2, 1), (3, 1), (5, 2), (7, 1), (11, 1), (13, 1), (31, 1), (41, 1), (61, 1), (151, 1), (331, 1), (1321, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 31)
      · exact (by norm_num : Nat.Prime 41)
      · exact (by norm_num : Nat.Prime 61)
      · exact (by norm_num : Nat.Prime 151)
      · exact (by norm_num : Nat.Prime 331)
      · exact prime_1321)
    (by decide +kernel) (by decide +kernel)

private theorem prime_20897 : Nat.Prime 20897 :=
  prime_of_lucas 20897 3 4 [(2, 5), (653, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 653))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1824726041 : Nat.Prime 1824726041 :=
  prime_of_lucas 1824726041 3 8 [(2, 3), (5, 1), (37, 1), (59, 1), (20897, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 37)
      · exact (by norm_num : Nat.Prime 59)
      · exact prime_20897)
    (by decide +kernel) (by decide +kernel)

private theorem prime_37171 : Nat.Prime 37171 :=
  prime_of_lucas 37171 3 4 [(2, 1), (3, 2), (5, 1), (7, 1), (59, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 59))
    (by decide +kernel) (by decide +kernel)

private theorem prime_9293 : Nat.Prime 9293 :=
  prime_of_lucas 9293 2 4 [(2, 2), (23, 1), (101, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 101))
    (by decide +kernel) (by decide +kernel)

private theorem prime_12377 : Nat.Prime 12377 :=
  prime_of_lucas 12377 6 4 [(2, 3), (7, 1), (13, 1), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2647 : Nat.Prime 2647 :=
  prime_of_lucas 2647 3 3 [(2, 1), (3, 3), (7, 2)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7))
    (by decide +kernel) (by decide +kernel)

private theorem prime_408485041 : Nat.Prime 408485041 :=
  prime_of_lucas 408485041 14 8 [(2, 4), (3, 1), (5, 1), (643, 1), (2647, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 643)
      · exact prime_2647)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1795918038741070627 : Nat.Prime 1795918038741070627 :=
  prime_of_lucas 1795918038741070627 3 16 [(2, 1), (3, 1), (73, 1), (811, 1), (12377, 1), (408485041, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 73)
      · exact (by norm_num : Nat.Prime 811)
      · exact prime_12377
      · exact prime_408485041)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1553 : Nat.Prime 1553 :=
  prime_of_lucas 1553 3 3 [(2, 4), (97, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 97))
    (by decide +kernel) (by decide +kernel)

private theorem prime_7019 : Nat.Prime 7019 :=
  prime_of_lucas 7019 2 4 [(2, 1), (11, 2), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 29))
    (by decide +kernel) (by decide +kernel)

private theorem prime_20846431 : Nat.Prime 20846431 :=
  prime_of_lucas 20846431 3 7 [(2, 1), (3, 3), (5, 1), (11, 1), (7019, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact prime_7019)
    (by decide +kernel) (by decide +kernel)

private theorem prime_194247044059 : Nat.Prime 194247044059 :=
  prime_of_lucas 194247044059 10 10 [(2, 1), (3, 1), (1553, 1), (20846431, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_1553
      · exact prime_20846431)
    (by decide +kernel) (by decide +kernel)

private theorem prime_448979509685267657 : Nat.Prime 448979509685267657 :=
  prime_of_lucas 448979509685267657 3 15 [(2, 3), (59, 2), (83, 1), (194247044059, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 59)
      · exact (by norm_num : Nat.Prime 83)
      · exact prime_194247044059)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1753 : Nat.Prime 1753 :=
  prime_of_lucas 1753 7 3 [(2, 3), (3, 1), (73, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 73))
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

private theorem prime_201487636602438195784363 : Nat.Prime 201487636602438195784363 :=
  prime_of_lucas 201487636602438195784363 3 20 [(2, 1), (3, 1), (7, 1), (79, 1), (2731, 1), (8191, 1), (121369, 1), (22366891, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 79)
      · exact prime_2731
      · exact prime_8191
      · exact prime_121369
      · exact prime_22366891)
    (by decide +kernel) (by decide +kernel)

private theorem prime_104124649 : Nat.Prime 104124649 :=
  prime_of_lucas 104124649 7 7 [(2, 3), (3, 1), (53, 1), (109, 1), (751, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 53)
      · exact (by norm_num : Nat.Prime 109)
      · exact (by norm_num : Nat.Prime 751))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3067 : Nat.Prime 3067 :=
  prime_of_lucas 3067 2 3 [(2, 1), (3, 1), (7, 1), (73, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 73))
    (by decide +kernel) (by decide +kernel)

private theorem prime_92737 : Nat.Prime 92737 :=
  prime_of_lucas 92737 5 5 [(2, 6), (3, 2), (7, 1), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1289 : Nat.Prime 1289 :=
  prime_of_lucas 1289 6 3 [(2, 3), (7, 1), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

private theorem prime_649657 : Nat.Prime 649657 :=
  prime_of_lucas 649657 5 5 [(2, 3), (3, 2), (7, 1), (1289, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_1289)
    (by decide +kernel) (by decide +kernel)

private theorem prime_699053 : Nat.Prime 699053 :=
  prime_of_lucas 699053 2 5 [(2, 2), (174763, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_174763)
    (by decide +kernel) (by decide +kernel)

private theorem prime_77158673929 : Nat.Prime 77158673929 :=
  prime_of_lucas 77158673929 11 10 [(2, 3), (3, 3), (7, 1), (73, 1), (699053, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 73)
      · exact prime_699053)
    (by decide +kernel) (by decide +kernel)

private theorem prime_56713727820156410577229101238628035243 : Nat.Prime 56713727820156410577229101238628035243 :=
  prime_of_lucas 56713727820156410577229101238628035243 3 32 [(2, 1), (3, 2), (7, 2), (19, 1), (43, 1), (73, 1), (127, 1), (337, 1), (5419, 1), (92737, 1), (649657, 1), (77158673929, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 43)
      · exact (by norm_num : Nat.Prime 73)
      · exact (by norm_num : Nat.Prime 127)
      · exact (by norm_num : Nat.Prime 337)
      · exact prime_5419
      · exact prime_92737
      · exact prime_649657
      · exact prime_77158673929)
    (by decide +kernel) (by decide +kernel)

theorem index_19_forces {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    19 ∣ a → q = 43691 := by
  intro hd
  have seed0 : 174763 ∈ S := seed_mem S ha hd pr supply prime_174763 (by decide)
  have forced0 : q = 43691 := successor_forces S ha hq avoid pr bal seed0
    prime_43691 (by decide) (by decide) (by decide)
  exact forced0

theorem index_37_forces {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    37 ∣ a → q = 920753 := by
  intro hd
  have seed0 : 25781083 ∈ S := seed_mem S ha hd pr supply prime_25781083 (by decide)
  have forced0 : q = 920753 := successor_forces S ha hq avoid pr bal seed0
    prime_920753 (by decide) (by decide) (by decide)
  exact forced0

theorem index_43_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    ¬43 ∣ a := by
  intro hd
  have seed0 : 2932031007403 ∈ S := seed_mem S ha hd pr supply prime_2932031007403 (by decide)
  have forced0 : q = 83 := successor_forces S ha hq avoid pr bal seed0
    (by norm_num : Nat.Prime 83) (by decide) (by decide) (by decide)
  have member8831418697 : 8831418697 ∈ S := (successor_mem_or_eq S hq pr bal seed0 prime_8831418697
    (by decide) (by decide)).resolve_right (by omega)
  have forced1 : q = 23 := successor_forces S ha hq avoid pr bal member8831418697
    (by norm_num : Nat.Prime 23) (by decide) (by decide) (by decide)
  omega

theorem index_61_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    ¬61 ∣ a := by
  intro hd
  have seed0 : 768614336404564651 ∈ S := seed_mem S ha hd pr supply prime_768614336404564651 (by decide)
  have forced0 : q = 1824726041 := successor_forces S ha hq avoid pr bal seed0
    prime_1824726041 (by decide) (by decide) (by decide)
  have member37171 : 37171 ∈ S := (successor_mem_or_eq S hq pr bal seed0 prime_37171
    (by decide) (by decide)).resolve_right (by omega)
  have forced1 : q = 9293 := successor_forces S ha hq avoid pr bal member37171
    prime_9293 (by decide) (by decide) (by decide)
  omega

theorem index_73_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    ¬73 ∣ a := by
  intro hd
  have seed0 : 1795918038741070627 ∈ S := seed_mem S ha hd pr supply prime_1795918038741070627 (by decide)
  have forced0 : q = 448979509685267657 := successor_forces S ha hq avoid pr bal seed0
    prime_448979509685267657 (by decide) (by decide) (by decide)
  have seed1 : 1753 ∈ S := seed_mem S ha hd pr supply prime_1753 (by decide)
  have member877 : 877 ∈ S := (successor_mem_or_eq S hq pr bal seed1 (by norm_num : Nat.Prime 877)
    (by decide) (by decide)).resolve_right (by omega)
  have member439 : 439 ∈ S := (successor_mem_or_eq S hq pr bal member877 (by norm_num : Nat.Prime 439)
    (by decide) (by decide)).resolve_right (by omega)
  have forced1 : q = 5 := successor_forces S ha hq avoid pr bal member439
    (by norm_num : Nat.Prime 5) (by decide) (by decide) (by decide)
  omega

theorem index_79_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    ¬79 ∣ a := by
  intro hd
  have seed0 : 201487636602438195784363 ∈ S := seed_mem S ha hd pr supply prime_201487636602438195784363 (by decide)
  have forced0 : q = 617 := successor_forces S ha hq avoid pr bal seed0
    (by norm_num : Nat.Prime 617) (by decide) (by decide) (by decide)
  have forced1 : q = 683 := successor_forces S ha hq avoid pr bal seed0
    (by norm_num : Nat.Prime 683) (by decide) (by decide) (by decide)
  omega

theorem index_109_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    ¬109 ∣ a := by
  intro hd
  have seed0 : 104124649 ∈ S := seed_mem S ha hd pr supply prime_104124649 (by decide)
  have forced0 : q = 5 := successor_forces S ha hq avoid pr bal seed0
    (by norm_num : Nat.Prime 5) (by decide) (by decide) (by decide)
  have member3067 : 3067 ∈ S := (successor_mem_or_eq S hq pr bal seed0 prime_3067
    (by decide) (by decide)).resolve_right (by omega)
  have forced1 : q = 59 := successor_forces S ha hq avoid pr bal member3067
    (by norm_num : Nat.Prime 59) (by decide) (by decide) (by decide)
  omega

theorem index_127_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    ¬127 ∣ a := by
  intro hd
  have seed0 : 56713727820156410577229101238628035243 ∈ S := seed_mem S ha hd pr supply prime_56713727820156410577229101238628035243 (by decide)
  have forced0 : q = 11 := successor_forces S ha hq avoid pr bal seed0
    (by norm_num : Nat.Prime 11) (by decide) (by decide) (by decide)
  have forced1 : q = 251 := successor_forces S ha hq avoid pr bal seed0
    (by norm_num : Nat.Prime 251) (by decide) (by decide) (by decide)
  omega

private theorem prime_product_squarefree (S : Finset ℕ) (pr : ∀ p ∈ S, Nat.Prime p) :
    Squarefree (∏ p ∈ S, p) := by
  -- The prime-support induction also appears in @lettucrisp's R4 reduction.
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx]
    have px := pr x (Finset.mem_insert_self x s)
    have ps : ∀ p ∈ s, Nat.Prime p := fun p hp => pr p (Finset.mem_insert_of_mem hp)
    have cop : x.Coprime (∏ p ∈ s, p) :=
      Nat.coprime_prod_right_iff.mpr fun p hp =>
        px.coprime_iff_not_dvd.mpr fun h => hx (((ps p hp).dvd_iff_eq px.ne_one).mp h ▸ hp)
    exact (Nat.squarefree_mul cop).mpr ⟨px.squarefree, ih ps⟩

/-- Exactly one factor of 3 can occur in the balance. -/
private theorem nine_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a) (hq : q.Prime)
    (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    ¬9 ∣ (2^a+1)*(∏ p ∈ S, (1+p)) := by
  have three : 3 ∣ 2^a+1 := by simpa only [one_pow] using ha.nat_add_dvd_pow_add_pow 2 1
  have cq : Nat.Coprime 3 q := Nat.prime_three.coprime_iff_not_dvd.mpr fun h =>
    avoid (((hq.dvd_iff_eq (by decide : 3 ≠ 1)).mp h).symm ▸ three)
  have cop : Nat.Coprime 9 (2^b*q^j) :=
    ((show Nat.Coprime 9 2 by decide).pow_right b).mul_right ((cq.pow_left 2).pow_right j)
  rw [bal]
  intro h
  have bad := (prime_product_squarefree S pr) 3 (cop.dvd_of_dvd_mul_left h)
  exact (by decide : (3:ℕ) ≠ 1) (Nat.isUnit_iff.mp bad)


theorem support_residue {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) {p : ℕ} (mem : p ∈ S) : p % 3 ≠ 2 := by
  intro bad
  have first : 3 ∣ 2^a+1 := by simpa only [one_pow] using ha.nat_add_dvd_pow_add_pow 2 1
  have next : 3 ∣ 1+p := by omega
  have second := next.trans (Finset.dvd_prod_of_mem (fun x : ℕ => 1+x) mem)
  exact nine_excluded S ha hq avoid pr bal (Nat.mul_dvd_mul first second)

theorem index_97_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) : ¬97 ∣ a := by
  intro hd
  have mem : 971 ∈ S := seed_mem S ha hd pr supply (by norm_num) (by decide)
  exact support_residue S ha hq avoid pr bal mem (by decide)

end ResidualOddChains6070
