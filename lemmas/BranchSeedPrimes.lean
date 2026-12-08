import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Pow

/-! Pratt certificates for the level-18 supplier path.
The radix-16 powering and Lucas certificate lemmas below are the W154
Repeated53Levels implementation (blob 95456554e3cf51df74272fadec2e7688e4425dea),
adapted there from the upstream repeated-53 reduction (blob
62df27658fd5c07e046fa9f7d20d6fa6e48c7708). -/
namespace BranchSeedPrimes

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

private theorem prime_1223953 : Nat.Prime 1223953 :=
  prime_of_lucas 1223953 5 6 [(2, 4), (3, 1), (43, 1), (593, 1)] (by decide) (by decide)
    (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 43)
      · exact (by norm_num : Nat.Prime 593))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4058371 : Nat.Prime 4058371 :=
  prime_of_lucas 4058371 7 6 [(2, 1), (3, 3), (5, 1), (15031, 1)] (by decide) (by decide)
    (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 15031))
    (by decide +kernel) (by decide +kernel)

theorem prime_183593 : Nat.Prime 183593 :=
  prime_of_lucas 183593 3 5 [(2, 3), (53, 1), (433, 1)] (by decide) (by decide)
    (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 53)
      · exact (by norm_num : Nat.Prime 433))
    (by decide +kernel) (by decide +kernel)

theorem prime_7343719 : Nat.Prime 7343719 :=
  prime_of_lucas 7343719 3 6 [(2, 1), (3, 1), (1223953, 1)] (by decide) (by decide)
    (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_1223953)
    (by decide +kernel) (by decide +kernel)

theorem prime_308436197 : Nat.Prime 308436197 :=
  prime_of_lucas 308436197 2 8 [(2, 2), (19, 1), (4058371, 1)] (by decide) (by decide)
    (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 19)
      · exact prime_4058371)
    (by decide +kernel) (by decide +kernel)

theorem prime_146198757377 : Nat.Prime 146198757377 :=
  prime_of_lucas 146198757377 3 10 [(2, 21), (7, 1), (23, 1), (433, 1)] (by decide) (by decide)
    (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 433))
    (by decide +kernel) (by decide +kernel)

end BranchSeedPrimes

