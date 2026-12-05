import Mathlib

/-! Twelve exclusions for the dyadic valuation of the exponent on 53. The modular
power and Lucas soundness lemmas below are adapted from the canonical repeated-53
reduction `...H2.R3.H4.R1.H1.R3`, Git blob 62df27658fd5c07e046fa9f7d20d6fa6e48c7708.
The witnesses for levels 19 and 20 were published by @betaww in upstream PR 89869.
The certificate depth is generalized to accommodate primes up to 63 bits. -/
namespace Repeated53Levels

theorem powMod_eq (v b : ℕ) : ∀ (f e : ℕ), e < 16 ^ f →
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

theorem prime_dvd_prod_pow {q : ℕ} (hq : q.Prime) :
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

theorem prime_of_lucas (p g fuel : ℕ) (es : List (ℕ × ℕ)) (hp2 : 2 ≤ p) (hlt : p < 16 ^ fuel)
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

theorem dvd_pow_add_one_of_powMod (b e q f : ℕ) (he : e < 16 ^ f) (hq : 1 ≤ q)
    (hmod : @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % q)
      (fun _ ih n => (ih (n / 16)) ^ 16 * b ^ (n % 16) % q) f e = q - 1) :
    q ∣ b ^ e + 1 := by
  rw [powMod_eq q b f e he] at hmod
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hmod]
  rcases eq_or_lt_of_le hq with rfl | hgt
  · simp
  · rw [Nat.mod_eq_of_lt hgt, Nat.sub_add_cancel hq, Nat.mod_self]

theorem pow53_dvd {e k : ℕ} (h : e % (2 * 2 ^ k) = 2 ^ k) :
    53 ^ (2 ^ k) + 1 ∣ 1 + 53 ^ e := by
  have he : e = 2 ^ k * (2 * (e / (2 * 2 ^ k)) + 1) := by
    have hdm := Nat.div_add_mod e (2 * 2 ^ k)
    rw [h] at hdm
    calc e = 2 * 2 ^ k * (e / (2 * 2 ^ k)) + 2 ^ k := hdm.symm
      _ = 2 ^ k * (2 * (e / (2 * 2 ^ k)) + 1) := by ring
  have hodd : Odd (2 * (e / (2 * 2 ^ k)) + 1) := ⟨e / (2 * 2 ^ k), rfl⟩
  have key := Odd.nat_add_dvd_pow_add_pow (53 ^ (2 ^ k)) 1 hodd
  rw [one_pow, ← pow_mul, ← he] at key
  rwa [add_comm 1]

private theorem prime_78137786369 : Nat.Prime 78137786369 :=
  prime_of_lucas 78137786369 3 16 [(2, 21), (19, 1), (37, 1), (53, 1)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

private theorem prime_815611772929 : Nat.Prime 815611772929 :=
  prime_of_lucas 815611772929 13 16 [(2, 22), (3, 1), (53, 1), (1223, 1)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

private theorem prime_534639542273 : Nat.Prime 534639542273 :=
  prime_of_lucas 534639542273 3 16 [(2, 24), (11, 1), (2897, 1)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

private theorem prime_75161927681 : Nat.Prime 75161927681 :=
  prime_of_lucas 75161927681 3 16 [(2, 31), (5, 1), (7, 1)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

private theorem prime_3221225472001 : Nat.Prime 3221225472001 :=
  prime_of_lucas 3221225472001 7 16 [(2, 33), (3, 1), (5, 3)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

private theorem prime_12232066859009 : Nat.Prime 12232066859009 :=
  prime_of_lucas 12232066859009 3 16 [(2, 37), (89, 1)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2754276627578881 : Nat.Prime 2754276627578881 :=
  prime_of_lucas 2754276627578881 14 16 [(2, 40), (3, 1), (5, 1), (167, 1)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

private theorem prime_425583017960931329 : Nat.Prime 425583017960931329 :=
  prime_of_lucas 425583017960931329 3 16 [(2, 39), (774131, 1)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

private theorem prime_6597069766657 : Nat.Prime 6597069766657 :=
  prime_of_lucas 6597069766657 5 16 [(2, 41), (3, 1)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

private theorem prime_7664123811180052481 : Nat.Prime 7664123811180052481 :=
  prime_of_lucas 7664123811180052481 3 16 [(2, 44), (5, 1), (11, 1), (89, 2)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

private theorem prime_50524758319562753 : Nat.Prime 50524758319562753 :=
  prime_of_lucas 50524758319562753 3 16 [(2, 47), (359, 1)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1449033180106457089 : Nat.Prime 1449033180106457089 :=
  prime_of_lucas 1449033180106457089 41 16 [(2, 50), (3, 2), (11, 1), (13, 1)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1610612736001 : Nat.Prime 1610612736001 :=
  prime_of_lucas 1610612736001 14 16 [(2, 32), (3, 1), (5, 3)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

private theorem prime_46004029 : Nat.Prime 46004029 :=
  prime_of_lucas 46004029 2 16 [(2, 2), (3, 1), (7, 1), (257, 1), (2131, 1)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

/-- `P` is the set of all odd prime factors, including 53, in the unitary-perfect application.
The first hypothesis supplies odd prime factors of the 53-seed, the second follows
chains through the divisor of a simple-prime power, and the third is the regional
residue hypothesis. No divisibility assumption on the exponent at 2 is used. -/
theorem twelve_levels {e : ℕ} {P : Set ℕ}
    (seed : ∀ {q : ℕ}, q.Prime → q ≠ 2 → q ∣ 1 + 53^e → q ∈ P)
    (step : ∀ {q r : ℕ}, q ∈ P → q ≠ 53 → r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ P)
    (residue : ∀ {q : ℕ}, q ∈ P → q ≠ 2 → q ≠ 3 → q ≠ 5 → q ≠ 53 →
      q % 3 = 1 ∧ q % 5 ≠ 4) :
    ∀ k ∈ ([19, 20, 21, 29, 32, 34, 36, 38, 40, 43, 45, 49] : List ℕ),
      e % (2 * 2^k) ≠ 2^k := by
  intro k hk he
  have source : ∀ {q : ℕ}, q.Prime → q ≠ 2 → q ∣ 53^(2^k)+1 → q ∈ P :=
    fun hq hq2 hd => seed hq hq2 (hd.trans (pow53_dvd he))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h0 : 78137786369 ∈ P := source prime_78137786369 (by decide)
      (dvd_pow_add_one_of_powMod 53 (2^19) 78137786369 16 (by norm_num) (by norm_num) (by decide +kernel))
    have hr := residue h0 (by decide) (by decide) (by decide) (by decide)
    exact (by decide : ¬ (78137786369 % 3 = 1)) hr.1
  · have h0 : 815611772929 ∈ P := source prime_815611772929 (by decide)
      (dvd_pow_add_one_of_powMod 53 (2^20) 815611772929 16 (by norm_num) (by norm_num) (by decide +kernel))
    have hr := residue h0 (by decide) (by decide) (by decide) (by decide)
    exact hr.2 (by decide)
  · have h0 : 534639542273 ∈ P := source prime_534639542273 (by decide)
      (dvd_pow_add_one_of_powMod 53 (2^21) 534639542273 16 (by norm_num) (by norm_num) (by decide +kernel))
    have hr := residue h0 (by decide) (by decide) (by decide) (by decide)
    exact (by decide : ¬ (534639542273 % 3 = 1)) hr.1
  · have h0 : 75161927681 ∈ P := source prime_75161927681 (by decide)
      (dvd_pow_add_one_of_powMod 53 (2^29) 75161927681 16 (by norm_num) (by norm_num) (by decide +kernel))
    have hr := residue h0 (by decide) (by decide) (by decide) (by decide)
    exact (by decide : ¬ (75161927681 % 3 = 1)) hr.1
  · have h0 : 3221225472001 ∈ P := source prime_3221225472001 (by decide)
      (dvd_pow_add_one_of_powMod 53 (2^32) 3221225472001 16 (by norm_num) (by norm_num) (by decide +kernel))
    have h1 : 1610612736001 ∈ P := step h0 (by decide) prime_1610612736001 (by decide) (by decide +kernel)
    have h2 : 37 ∈ P := step h1 (by decide) (by norm_num) (by decide) (by decide +kernel)
    have h3 : 19 ∈ P := step h2 (by decide) (by norm_num) (by decide) (by decide +kernel)
    have hr := residue h3 (by decide) (by decide) (by decide) (by decide)
    exact hr.2 (by decide)
  · have h0 : 12232066859009 ∈ P := source prime_12232066859009 (by decide)
      (dvd_pow_add_one_of_powMod 53 (2^34) 12232066859009 16 (by norm_num) (by norm_num) (by decide +kernel))
    have hr := residue h0 (by decide) (by decide) (by decide) (by decide)
    exact (by decide : ¬ (12232066859009 % 3 = 1)) hr.1
  · have h0 : 2754276627578881 ∈ P := source prime_2754276627578881 (by decide)
      (dvd_pow_add_one_of_powMod 53 (2^36) 2754276627578881 16 (by norm_num) (by norm_num) (by decide +kernel))
    have h1 : 2099 ∈ P := step h0 (by decide) (by norm_num) (by decide) (by decide +kernel)
    have hr := residue h1 (by decide) (by decide) (by decide) (by decide)
    exact (by decide : ¬ (2099 % 3 = 1)) hr.1
  · have h0 : 425583017960931329 ∈ P := source prime_425583017960931329 (by decide)
      (dvd_pow_add_one_of_powMod 53 (2^38) 425583017960931329 16 (by norm_num) (by norm_num) (by decide +kernel))
    have hr := residue h0 (by decide) (by decide) (by decide) (by decide)
    exact (by decide : ¬ (425583017960931329 % 3 = 1)) hr.1
  · have h0 : 6597069766657 ∈ P := source prime_6597069766657 (by decide)
      (dvd_pow_add_one_of_powMod 53 (2^40) 6597069766657 16 (by norm_num) (by norm_num) (by decide +kernel))
    have h1 : 46004029 ∈ P := step h0 (by decide) prime_46004029 (by decide) (by decide +kernel)
    have hr := residue h1 (by decide) (by decide) (by decide) (by decide)
    exact hr.2 (by decide)
  · have h0 : 7664123811180052481 ∈ P := source prime_7664123811180052481 (by decide)
      (dvd_pow_add_one_of_powMod 53 (2^43) 7664123811180052481 16 (by norm_num) (by norm_num) (by decide +kernel))
    have hr := residue h0 (by decide) (by decide) (by decide) (by decide)
    exact (by decide : ¬ (7664123811180052481 % 3 = 1)) hr.1
  · have h0 : 50524758319562753 ∈ P := source prime_50524758319562753 (by decide)
      (dvd_pow_add_one_of_powMod 53 (2^45) 50524758319562753 16 (by norm_num) (by norm_num) (by decide +kernel))
    have hr := residue h0 (by decide) (by decide) (by decide) (by decide)
    exact (by decide : ¬ (50524758319562753 % 3 = 1)) hr.1
  · have h0 : 1449033180106457089 ∈ P := source prime_1449033180106457089 (by decide)
      (dvd_pow_add_one_of_powMod 53 (2^49) 1449033180106457089 16 (by norm_num) (by norm_num) (by decide +kernel))
    have hr := residue h0 (by decide) (by decide) (by decide) (by decide)
    exact hr.2 (by decide)

end Repeated53Levels
