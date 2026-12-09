import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib.NumberTheory.LucasPrimality

namespace MixedResidual

theorem mem_pf {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (h : p ∣ n) : p ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hp, h, hn⟩

theorem odd_dvd {n x : ℕ} (hx : Nat.Coprime x 2) (h : x ∣ 2 * n) : x ∣ n :=
  hx.dvd_of_dvd_mul_left h

theorem single_dvd {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hq : q ∈ n.primeFactors) :
    1 + q ^ n.factorization q ∣ 2 * n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h]
  exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hq

theorem pair_dvd {n q r : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hq : q ∈ n.primeFactors)
    (hr : r ∈ n.primeFactors) (hqr : q ≠ r) :
    (1 + q ^ n.factorization q) * (1 + r ^ n.factorization r) ∣ 2 * n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h]
  have hsub : ({q, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) hsub
  rwa [Finset.prod_pair hqr] at this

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


abbrev component (n q : ℕ) := 1 + q ^ n.factorization q

theorem bin_edge {n p u r : ℕ} (factor : n.factorization 2 = (2*p)*u)
    (ou : Odd u) (hr : r ∣ 2^(2*p)+1) : r ∣ component n 2 := by
  have lift := Odd.nat_add_dvd_pow_add_pow (2^(2*p)) 1 ou
  rw [one_pow, ← pow_mul, ← factor] at lift
  simpa only [component, Nat.add_comm 1] using hr.trans lift

/-- The four possible repeated odd primes in the finite-index reduction. -/
abbrev IsExceptional (q : ℕ) : Prop := q = 23 ∨ q = 41 ∨ q = 53 ∨ q = 97

theorem ordinary_edge {n q r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ x : ℕ, x.Prime → x ≠ 2 → x^2 ∣ n → IsExceptional x) (qm : q ∈ n.primeFactors)
    (q2 : q ≠ 2) (ordinary : ¬ IsExceptional q) (divisor : r ∣ q+1) : r ∣ component n q := by
  have hq := Nat.prime_of_mem_primeFactors qm
  have positive := (hq.dvd_iff_one_le_factorization h.2.ne').mp (Nat.dvd_of_mem_primeFactors qm)
  have one : n.factorization q = 1 := by
    by_contra ne
    exact ordinary (uniq q hq q2 ((hq.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)))
  simpa only [component, one, pow_one, Nat.add_comm 1] using divisor

theorem successor {n q r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (qm : q ∈ n.primeFactors) (rp : r.Prime) (r2 : r ≠ 2) (edge : r ∣ component n q) :
    r ∈ n.primeFactors :=
  mem_pf h.2.ne' rp (odd_dvd ((Nat.coprime_primes rp Nat.prime_two).mpr r2)
    (edge.trans (single_dvd h qm)))

theorem no_square {n r : ℕ}
    (uniq : ∀ x : ℕ, x.Prime → x ≠ 2 → x^2 ∣ n → IsExceptional x)
    (rp : r.Prime) (r2 : r ≠ 2) (ordinary : ¬ IsExceptional r) (sq : r^2 ∣ 2*n) : False :=
  ordinary (uniq r rp r2 (odd_dvd (((Nat.coprime_primes rp Nat.prime_two).mpr r2).pow_left 2) sq))

theorem double_edge {n q z r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (qm : q ∈ n.primeFactors) (zm : z ∈ n.primeFactors) (dif : q ≠ z)
    (left : r ∣ component n q) (right : r ∣ component n z) : r^2 ∣ 2*n := by
  rw [sq]
  exact (mul_dvd_mul left right).trans (pair_dvd h qm zm dif)



theorem two_mem {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (binary : n.factorization 2 = 2*m) (om : Odd m) : 2 ∈ n.primeFactors := by
  obtain ⟨u, hu⟩ := om
  apply mem_pf h.2.ne' Nat.prime_two
  exact (Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mpr (by omega)

theorem index_edge {n m d q : ℕ} (binary : n.factorization 2 = 2*m) (om : Odd m)
    (hd : d ∣ m) (hq : q ∣ 2^(2*d)+1) : q ∣ component n 2 := by
  obtain ⟨u, hu⟩ := hd
  apply bin_edge (u := u) (p := d) (by rw [binary, hu, Nat.mul_assoc]) _ hq
  exact (Nat.odd_mul.mp (show Odd (d*u) by rwa [← hu])).2

end MixedResidual
