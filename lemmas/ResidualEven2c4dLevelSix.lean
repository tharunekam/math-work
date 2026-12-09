import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime
import ResidualEven2c4dSupply

/-!
# The sixth binary level in the stripped Euler balance

The radix-16 Lucas verifier below is the three-lemma certificate verifier from
session 6070's `ResidualOddFurther6070`, attributed there to W154's
`Repeated53Levels` and the registered level-18 catalogue.
-/

namespace ResidualEven2c4d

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

private theorem large_seed_prime : Nat.Prime 67280421310721 :=
  prime_of_lucas 67280421310721 3 12 [(2, 8), (5, 1), (47, 1), (373, 1), (2998279, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 47)
      · exact (by norm_num : Nat.Prime 373)
      · exact (by norm_num : Nat.Prime 2998279))
    (by decide +kernel) (by decide +kernel)

/-- If `a = 64*u` with `u` odd, both prime divisors of the sixth Fermat number
belong to the support. The larger prime forces `q = 3`, while the smaller
prime forces two different suppliers of 5. -/
theorem no_binary_level_six {a q b j u : ℕ} {S : Finset ℕ} (B : Balance a q b j S)
    (ha : a = 64*u) (hu : Odd u) : False := by
  have large : 67280421310721 ∈ S := B.seed ha hu large_seed_prime (by decide +kernel)
  have hq : q = 3 := by
    by_contra ne
    exact B.no_successor_square large Nat.prime_three (by decide) ne (by decide +kernel)
  subst q
  have small : 274177 ∈ S := B.seed ha hu (by norm_num : Nat.Prime 274177) (by decide +kernel)
  have first : 137089 ∈ S := B.successor small (by norm_num : Nat.Prime 137089)
    (by decide) (by decide) (by decide +kernel)
  have second : 13709 ∈ S := B.successor first (by norm_num : Nat.Prime 13709)
    (by decide) (by decide) (by decide +kernel)
  have collision := B.unique_supplier first second (by norm_num : Nat.Prime 5)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact (by decide : (137089 : ℕ) ≠ 13709) collision

#print axioms no_binary_level_six

end ResidualEven2c4d
