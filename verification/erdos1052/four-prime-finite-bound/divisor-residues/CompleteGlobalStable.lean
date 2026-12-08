import Mathlib

namespace Erdos1052

/-- A proper unitary divisor of $n$ is a divisor $d$ of $n$
such that $d$ is coprime to $n/d$, and $d < n$. -/
def properUnitaryDivisors (n : ℕ) : Finset ℕ :=
  {d ∈ Finset.Ico 1 n | d ∣ n ∧ d.Coprime (n / d)}

/-- A number $n > 0$ is a unitary perfect number if it is the sum of its proper unitary divisors. -/
def IsUnitaryPerfect (n : ℕ) : Prop :=
  ∑ i ∈ properUnitaryDivisors n, i = n ∧ 0 < n


end Erdos1052

namespace OMA.R_Erdos1052_erdos_1052_R1

theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs


end OMA.R_Erdos1052_erdos_1052_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1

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

theorem fac_one {n p : ℕ} (hn : n ≠ 0) (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (hp : p ∈ n.primeFactors) (h2 : p ≠ 2) (hz : p ≠ 53) : n.factorization p = 1 := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have h1 : 1 ≤ n.factorization p :=
    (hpr.dvd_iff_one_le_factorization hn).mp (Nat.dvd_of_mem_primeFactors hp)
  by_contra hne
  have h2le : 2 ≤ n.factorization p := by omega
  have hsq : p ^ 2 ∣ n := (hpr.pow_dvd_iff_le_factorization hn).mpr h2le
  exact hz ((hS p).mp ⟨hpr, h2, hsq⟩)
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1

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

end Repeated53Levels

namespace BinaryResidualTripleExclusions

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1 (mem_pf odd_dvd single_dvd pair_dvd)

private abbrev Supported (n : ℕ) (S : ℕ → Prop) := ∀ q : ℕ, q.Prime → q ≠ 2 → q^2 ∣ n → S q
private abbrev C (n q : ℕ) := 1 + q ^ n.factorization q

private theorem simple {n q : ℕ} {S : ℕ → Prop} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n S) (mem : q ∈ n.primeFactors) (q2 : q ≠ 2) (qz : ¬ S q) :
    n.factorization q = 1 := by
  have pr := Nat.prime_of_mem_primeFactors mem
  have pos := (pr.dvd_iff_one_le_factorization h.2.ne').mp (Nat.dvd_of_mem_primeFactors mem)
  by_contra ne
  exact qz (only q pr q2 ((pr.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)))

private theorem source {n m d q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : n.factorization 2 = 2*m) (om : Odd m) (dm : d ∣ m)
    (pq : q.Prime) (q2 : q ≠ 2) (seed : q ∣ 2^(2*d)+1) : q ∈ n.primeFactors := by
  obtain ⟨u, eq⟩ := dm
  have ou : Odd u := (Nat.odd_mul.mp (show Odd (d*u) by rwa [← eq])).2
  have positive : 0 < m := by obtain ⟨v, hv⟩ := om; omega
  have hf : n.factorization 2 = (2*d)*u := by
    rw [hb, eq, Nat.mul_assoc]
  have div2 : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mpr (by
    rw [hb]
    omega)
  have value := single_dvd h (mem_pf h.2.ne' Nat.prime_two div2)
  rw [Nat.add_comm 1] at value
  have lift := Odd.nat_add_dvd_pow_add_pow (2^(2*d)) 1 ou
  rw [one_pow, ← pow_mul, ← hf] at lift
  exact mem_pf h.2.ne' pq (odd_dvd ((Nat.coprime_primes pq Nat.prime_two).mpr q2)
    ((seed.trans lift).trans value))

private theorem edge {n q r : ℕ} {S : ℕ → Prop} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n S) (qm : q ∈ n.primeFactors) (q2 : q ≠ 2) (qz : ¬ S q)
    (divisor : r ∣ q+1) : r ∣ C n q := by
  simpa only [C, simple h only qm q2 qz, pow_one, Nat.add_comm 1] using divisor

private theorem child {n q r : ℕ} {S : ℕ → Prop} (h : Erdos1052.IsUnitaryPerfect n) (only : Supported n S)
    (qm : q ∈ n.primeFactors) (q2 : q ≠ 2) (qz : ¬ S q)
    (pr : r.Prime) (r2 : r ≠ 2) (divisor : r ∣ q+1) : r ∈ n.primeFactors :=
  mem_pf h.2.ne' pr (odd_dvd ((Nat.coprime_primes pr Nat.prime_two).mpr r2)
    ((edge h only qm q2 qz divisor).trans (single_dvd h qm)))

private theorem collide {n q s r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (qm : q ∈ n.primeFactors) (sm : s ∈ n.primeFactors) (qs : q ≠ s) (pr : r.Prime)
    (r2 : r ≠ 2) (left : r ∣ C n q) (right : r ∣ C n s) : r^2 ∣ n := by
  apply odd_dvd (((Nat.coprime_primes pr Nat.prime_two).mpr r2).pow_left 2)
  rw [sq]
  exact (mul_dvd_mul left right).trans (pair_dvd h qm sm qs)

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

private theorem prime11374631 : Nat.Prime 11374631 :=
  Repeated53Levels.prime_of_lucas 11374631 7 6 [(2,1), (5,1), (41,1), (27743,1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 41)
      · exact (by norm_num : Nat.Prime 27743))
    (by decide +kernel) (by decide +kernel)

private theorem prime159421 : Nat.Prime 159421 :=
  Repeated53Levels.prime_of_lucas 159421 6 5 [(2,2), (3,1), (5,1), (2657,1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 2657))
    (by decide +kernel) (by decide +kernel)

private theorem prime235734677622601 : Nat.Prime 235734677622601 :=
  Repeated53Levels.prime_of_lucas 235734677622601 7 12 [(2,3), (3,1), (5,2), (13,1), (2657,1), (11374631,1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 2657)
      · exact prime11374631)
    (by decide +kernel) (by decide +kernel)

private theorem prime781505713 : Nat.Prime 781505713 :=
  Repeated53Levels.prime_of_lucas 781505713 5 8 [(2,4), (3,3), (13,1), (37,1), (3761,1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 37)
      · exact (by norm_num : Nat.Prime 3761))
    (by decide +kernel) (by decide +kernel)

private theorem prime45605887 : Nat.Prime 45605887 :=
  Repeated53Levels.prime_of_lucas 45605887 3 7 [(2,1), (3,1), (43,1), (47,1), (3761,1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 43)
      · exact (by norm_num : Nat.Prime 47)
      · exact (by norm_num : Nat.Prime 3761))
    (by decide +kernel) (by decide +kernel)

private theorem prime91211773 : Nat.Prime 91211773 :=
  Repeated53Levels.prime_of_lucas 91211773 5 7 [(2,2), (3,1), (43,1), (47,1), (3761,1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 43)
      · exact (by norm_num : Nat.Prime 47)
      · exact (by norm_num : Nat.Prime 3761))
    (by decide +kernel) (by decide +kernel)

/-- The first binary seed at index 7971 excludes that index whenever its
ordinary chain and its repeated recipient avoid the allowed support. -/
theorem excludes_7971_of_support {n m : ℕ} {S : ℕ → Prop} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime → q ≠ 2 → q^2 ∣ n → S q)
    (hb : n.factorization 2 = 2*m) (om : Odd m)
    (ordinary : ¬ S 159421 ∧ ¬ S 79 ∧ ¬ S 1009 ∧ ¬ S 5) : ¬7971 ∣ m := by
  rintro hd
  obtain ⟨h159421, h79, h1009, h5⟩ := ordinary
  have m159421 : 159421 ∈ n.primeFactors := source h hb om hd prime159421 (by decide) (by decide +kernel)
  have m79 : 79 ∈ n.primeFactors := child h only m159421 (by decide) h159421 (by norm_num : Nat.Prime 79) (by decide) (by decide)
  have m1009 : 1009 ∈ n.primeFactors := child h only m159421 (by decide) h159421 (by norm_num : Nat.Prime 1009) (by decide) (by decide)
  have sqr : 5^2 ∣ n := collide h m79 m1009 (by decide) (by norm_num : Nat.Prime 5) (by decide)
    (edge h only m79 (by decide) h79 (by decide))
    (edge h only m1009 (by decide) h1009 (by decide))
  exact h5 (only 5 (by norm_num : Nat.Prime 5) (by decide) sqr)

/-- The first binary seed at index 11283 excludes that index whenever its
ordinary chain and its repeated recipient avoid the allowed support. -/
theorem excludes_11283_of_support {n m : ℕ} {S : ℕ → Prop} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime → q ≠ 2 → q^2 ∣ n → S q)
    (hb : n.factorization 2 = 2*m) (om : Odd m)
    (ordinary : ¬ S 781505713 ∧ ¬ S 12539 ∧ ¬ S 11) : ¬11283 ∣ m := by
  rintro hd
  obtain ⟨h781505713, h12539, h11⟩ := ordinary
  have m781505713 : 781505713 ∈ n.primeFactors := source h hb om hd prime781505713 (by decide) (by decide +kernel)
  have m12539 : 12539 ∈ n.primeFactors := child h only m781505713 (by decide) h781505713 (by norm_num : Nat.Prime 12539) (by decide) (by decide)
  have sqr : 11^2 ∣ n := collide h m781505713 m12539 (by decide) (by norm_num : Nat.Prime 11) (by decide)
    (edge h only m781505713 (by decide) h781505713 (by decide))
    (edge h only m12539 (by decide) h12539 (by decide))
  exact h11 (only 11 (by norm_num : Nat.Prime 11) (by decide) sqr)

/-- Both triple residuals are excluded for every possible repeated odd prime. -/
theorem exclusions {n m z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime → q ≠ 2 → q^2 ∣ n → q = z)
    (hb : n.factorization 2 = 2*m) (om : Odd m) : (¬7971 ∣ m) ∧ (¬11283 ∣ m) := by
  constructor
  · intro hd
    by_cases good : 159421 ≠ z ∧ 79 ≠ z ∧ 1009 ≠ z ∧ 5 ≠ z
    · exact excludes_7971_of_support (S := fun q => q = z) h only hb om good hd
    ·
      have m235734677622601 : 235734677622601 ∈ n.primeFactors := source h hb om hd prime235734677622601 (by decide) (by decide +kernel)
      have m17 : 17 ∈ n.primeFactors := child h only m235734677622601 (by decide) (by omega) (by norm_num : Nat.Prime 17) (by decide) (by decide)
      have sqr : 3^2 ∣ n := odd_dvd (by decide : Nat.Coprime (3^2) 2)
        ((edge h only m17 (by decide) (by omega) (by decide : 3^2 ∣ 17+1)).trans (single_dvd h m17))
      have := only 3 Nat.prime_three (by decide) sqr
      omega
  · intro hd
    by_cases good : 781505713 ≠ z ∧ 12539 ≠ z ∧ 11 ≠ z
    · exact excludes_11283_of_support (S := fun q => q = z) h only hb om good hd
    ·
      have m91211773 : 91211773 ∈ n.primeFactors := source h hb om hd prime91211773 (by decide) (by decide +kernel)
      have m45605887 : 45605887 ∈ n.primeFactors := child h only m91211773 (by decide) (by omega) prime45605887 (by decide) (by decide)
      have m44537 : 44537 ∈ n.primeFactors := child h only m45605887 (by decide) (by omega) (by norm_num : Nat.Prime 44537) (by decide) (by decide)
      have m571 : 571 ∈ n.primeFactors := child h only m44537 (by decide) (by omega) (by norm_num : Nat.Prime 571) (by decide) (by decide)
      have sqr : 13^2 ∣ n := collide h m44537 m571 (by decide) (by norm_num : Nat.Prime 13) (by decide)
        (edge h only m44537 (by decide) (by omega) (by decide))
        (edge h only m571 (by decide) (by omega) (by decide))
      have := only 13 (by norm_num : Nat.Prime 13) (by decide) sqr
      omega

end BinaryResidualTripleExclusions


namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1

namespace EventAurif

private theorem prime_two_mod_three (n : ℕ) :
    n % 3 = 2 → ∃ p : ℕ, p.Prime ∧ p % 3 = 2 ∧ p ∣ n := by
  induction n using Nat.recOnMul with
  | zero => intro h; omega
  | one => intro h; omega
  | prime p hp => exact fun h => ⟨p, hp, h, dvd_rfl⟩
  | mul a b ha hb =>
    intro h
    have hor : a % 3 = 2 ∨ b % 3 = 2 := by
      rw [Nat.mul_mod] at h
      by_contra! hf
      have hex : a % 3 = 0 ∨ a % 3 = 1 := by omega
      have hey : b % 3 = 0 ∨ b % 3 = 1 := by omega
      rcases hex with hx | hx <;> rcases hey with hy | hy <;> simp [hx, hy] at h
    rcases hor with h | h
    · obtain ⟨p, hp, hm, hd⟩ := ha h
      exact ⟨p, hp, hm, dvd_mul_of_dvd_left hd b⟩
    · obtain ⟨p, hp, hm, hd⟩ := hb h
      exact ⟨p, hp, hm, dvd_mul_of_dvd_right hd a⟩

private theorem from_factor {m n : ℕ} (h3 : m % 3 = 2) (h5 : m % 5 ≠ 0)
    (h : m ∣ n) : ∃ p : ℕ, p.Prime ∧ p ≠ 5 ∧ p % 3 = 2 ∧ p ∣ n := by
  obtain ⟨p, hp, hm, hd⟩ := prime_two_mod_three m h3
  refine ⟨p, hp, ?_, hm, hd.trans h⟩
  rintro rfl
  exact h5 (Nat.mod_eq_zero_of_dvd hd)

theorem aurif_prime (d : ℕ) (hr : d % 8 = 5 ∨ d % 8 = 7) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 5 ∧ p % 3 = 2 ∧ p ∣ 2 ^ (2 * d) + 1 := by
  let k := d / 8
  let j := 16 ^ k / 15
  have hmod : 16 ^ k ≡ 1 [MOD 15] := by
    simpa using (show 16 ≡ 1 [MOD 15] by decide).pow k
  have hrep : 16 ^ k = 15 * j + 1 := by
    change 16 ^ k % 15 = 1 % 15 at hmod
    dsimp [j]
    omega
  rcases hr with h | h
  · let m := 7200 * j^2 + 1080 * j + 41
    apply from_factor (m := m)
    · dsimp [m]; omega
    · dsimp [m]; omega
    · refine ⟨7200 * j^2 + 840 * j + 25, ?_⟩
      have hex : 2 * d = (4 * k) * 4 + 10 := by dsimp [k]; omega
      rw [hex, pow_add, pow_mul, pow_mul]
      change (16 ^ k) ^ 4 * 1024 + 1 = m * _
      rw [hrep]
      dsimp [m]
      ring
  · let m := 28800 * j^2 + 3600 * j + 113
    apply from_factor (m := m)
    · dsimp [m]; omega
    · dsimp [m]; omega
    · refine ⟨28800 * j^2 + 4080 * j + 145, ?_⟩
      have hex : 2 * d = (4 * k) * 4 + 14 := by dsimp [k]; omega
      rw [hex, pow_add, pow_mul, pow_mul]
      change (16 ^ k) ^ 4 * 16384 + 1 = m * _
      rw [hrep]
      dsimp [m]
      ring

end EventAurif
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3
theorem four_mul_prime_dvd_pred {p q : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hq : q.Prime)
    (hq5 : q ≠ 5) (hdvd : q ∣ 4 ^ p + 1) : 4 * p ∣ q - 1 := by
  have := Fact.mk hq
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h24 : 2 ∣ 4 ^ p := dvd_trans (by norm_num : 2 ∣ 4) (dvd_pow_self 4 (by omega))
    exact absurd ((Nat.dvd_add_right h24).mp hdvd) (by norm_num)
  have hq3 : q ≠ 3 := by
    rintro rfl
    have hmod : (4 ^ p + 1) % 3 = 2 := by
      rw [Nat.add_mod, Nat.pow_mod]
      norm_num
    have := Nat.mod_eq_zero_of_dvd hdvd
    omega
  have hdvd2 : q ∣ 2 ^ (2 * p) + 1 := by
    rwa [pow_mul, show 2 ^ 2 = 4 by norm_num]
  have h1 : (2 : ZMod q) ^ (2 * p) = -1 := by
    have h0 := (ZMod.natCast_eq_zero_iff (2 ^ (2 * p) + 1) q).mpr hdvd2
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hne0 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have h0' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h0
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp h0'))
  have hnot2p : (2 : ZMod q) ^ (2 * p) ≠ 1 := by
    rw [h1]
    intro h11
    apply hne0
    linear_combination (-1 : ZMod q) * h11
  have hfin : (2 : ZMod q) ^ (4 * p) = 1 := by
    rw [show 4 * p = 2 * p + 2 * p by omega, pow_add, h1]
    norm_num
  have hnot4 : (2 : ZMod q) ^ 4 ≠ 1 := by
    intro h4
    have h15 : ((15 : ℕ) : ZMod q) = 0 := by
      have hsub : (2 : ZMod q) ^ 4 - 1 = 0 := sub_eq_zero.mpr h4
      norm_num at hsub
      exact_mod_cast hsub
    have hd15 : q ∣ 15 := (ZMod.natCast_eq_zero_iff 15 q).mp h15
    have hle15 : q ≤ 15 := Nat.le_of_dvd (by norm_num) hd15
    interval_cases q <;> contradiction
  set d := orderOf (2 : ZMod q)
  have hd4p : d ∣ 4 * p := orderOf_dvd_iff_pow_eq_one.mpr hfin
  have hnd2p : ¬ d ∣ 2 * p := mt orderOf_dvd_iff_pow_eq_one.mp hnot2p
  have hnd4 : ¬ d ∣ 4 := mt orderOf_dvd_iff_pow_eq_one.mp hnot4
  have hpd : p ∣ d := by
    by_contra hnp
    have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hnp).symm
    rw [mul_comm 4 p] at hd4p
    exact hnd4 (hcop.dvd_of_dvd_mul_left hd4p)
  obtain ⟨c, hdc⟩ := hpd
  rw [hdc, mul_comm 4 p] at hd4p
  have hc4 : c ∣ 4 := (mul_dvd_mul_iff_left hp.ne_zero).mp hd4p
  have hc2 : ¬ c ∣ 2 := fun h => hnd2p (by rw [hdc, mul_comm 2 p]; exact mul_dvd_mul_left p h)
  have hcle4 : c ≤ 4 := Nat.le_of_dvd (by norm_num) hc4
  have hc_eq : c = 4 := by
    interval_cases c
    · norm_num at hc4
    · norm_num at hc2
    · norm_num at hc2
    · norm_num at hc4
    · rfl
  have hd_eq : d = 4 * p := by rw [hdc, hc_eq, mul_comm]
  rw [← hd_eq]
  exact ZMod.orderOf_dvd_card_sub_one hne0


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3


namespace BinarySmallResidues

-- The ordinary source and collision lemmas are the ones used for the residual multiplicity exclusions.
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1 (mem_pf odd_dvd single_dvd pair_dvd)

private abbrev Supported (n : ℕ) (S : ℕ → Prop) := ∀ q : ℕ, q.Prime → q ≠ 2 → q^2 ∣ n → S q
private abbrev C (n q : ℕ) := 1 + q ^ n.factorization q

private theorem simple {n q : ℕ} {S : ℕ → Prop} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n S) (mem : q ∈ n.primeFactors) (q2 : q ≠ 2) (qz : ¬ S q) :
    n.factorization q = 1 := by
  have pr := Nat.prime_of_mem_primeFactors mem
  have pos := (pr.dvd_iff_one_le_factorization h.2.ne').mp (Nat.dvd_of_mem_primeFactors mem)
  by_contra ne
  exact qz (only q pr q2 ((pr.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)))

private theorem source {n m d q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : n.factorization 2 = 2*m) (om : Odd m) (dm : d ∣ m)
    (pq : q.Prime) (q2 : q ≠ 2) (seed : q ∣ 2^(2*d)+1) : q ∈ n.primeFactors := by
  obtain ⟨u, eq⟩ := dm
  have ou : Odd u := (Nat.odd_mul.mp (show Odd (d*u) by rwa [← eq])).2
  have positive : 0 < m := by obtain ⟨v, hv⟩ := om; omega
  have hf : n.factorization 2 = (2*d)*u := by
    rw [hb, eq, Nat.mul_assoc]
  have div2 : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mpr (by
    rw [hb]
    omega)
  have value := single_dvd h (mem_pf h.2.ne' Nat.prime_two div2)
  rw [Nat.add_comm 1] at value
  have lift := Odd.nat_add_dvd_pow_add_pow (2^(2*d)) 1 ou
  rw [one_pow, ← pow_mul, ← hf] at lift
  exact mem_pf h.2.ne' pq (odd_dvd ((Nat.coprime_primes pq Nat.prime_two).mpr q2)
    ((seed.trans lift).trans value))

private theorem edge {n q r : ℕ} {S : ℕ → Prop} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n S) (qm : q ∈ n.primeFactors) (q2 : q ≠ 2) (qz : ¬ S q)
    (divisor : r ∣ q+1) : r ∣ C n q := by
  simpa only [C, simple h only qm q2 qz, pow_one, Nat.add_comm 1] using divisor

private theorem collide {n q s r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (qm : q ∈ n.primeFactors) (sm : s ∈ n.primeFactors) (qs : q ≠ s) (pr : r.Prime)
    (r2 : r ≠ 2) (left : r ∣ C n q) (right : r ∣ C n s) : r^2 ∣ n := by
  apply odd_dvd (((Nat.coprime_primes pr Nat.prime_two).mpr r2).pow_left 2)
  rw [sq]
  exact (mul_dvd_mul left right).trans (pair_dvd h qm sm qs)

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

private abbrev exceptional (r : ℕ) : Prop := r = 23 ∨ r = 41 ∨ r = 53 ∨ r = 97

private theorem excludes_of_seed {n m d q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n exceptional) (hb : n.factorization 2 = 2*m) (om : Odd m)
    (pq : q.Prime) (q2 : q ≠ 2) (q5 : q ≠ 5) (ordinary : ¬ exceptional q)
    (res : 3 ∣ q+1) (seed : q ∣ 2^(2*d)+1) : ¬ d ∣ m := by
  intro hd
  have mq := source h hb om hd pq q2 seed
  have m5 : 5 ∈ n.primeFactors :=
    source (d := 1) h hb om (one_dvd m) (by norm_num : Nat.Prime 5) (by decide) (by decide)
  have sqr : 3^2 ∣ n := collide h mq m5 q5 Nat.prime_three (by decide)
    (edge h only mq q2 ordinary res)
    (edge h only m5 (by decide) (by decide : ¬ exceptional 5) (by decide))
  exact (by decide : ¬ exceptional 3) (only 3 Nat.prime_three (by decide) sqr)

-- From the corresponding modulus-three lemma of the registered ancestor.
private theorem o25_list_prod_mod_three_eq_one : ∀ l : List ℕ, (∀ p ∈ l, p % 3 = 1) → l.prod % 3 = 1
  | [], _ => by simp
  | p :: l, h => by
    have hp := h p (by simp)
    have hl := o25_list_prod_mod_three_eq_one l (fun q hq => h q (by simp [hq]))
    rw [List.prod_cons, Nat.mul_mod, hp, hl]

-- From the corresponding modulus-three lemma of the registered ancestor.
private theorem o25_exists_prime_two_mod_three {n : ℕ} (hn : n % 3 = 2) :
    ∃ r, r.Prime ∧ r ∣ n ∧ r % 3 = 2 := by
  by_contra hcon
  push Not at hcon
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have key := o25_list_prod_mod_three_eq_one n.primeFactorsList (fun p hp => by
    have hpp := Nat.prime_of_mem_primeFactorsList hp
    have hd := Nat.dvd_of_mem_primeFactorsList hp
    have h2 := hcon p hpp hd
    have h0 : p % 3 ≠ 0 := by
      intro h0
      have : 3 ∣ n := (Nat.dvd_of_mod_eq_zero h0).trans hd
      omega
    omega)
  rw [Nat.prod_primeFactorsList hn0] at key
  omega


/-- A binary source congruent to two modulo three would supply a second three. -/
theorem no_seed_two_mod_three {n m d q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ r : ℕ, r.Prime → r ≠ 2 → r^2 ∣ n → r=23 ∨ r=41 ∨ r=53 ∨ r=97)
    (hb : n.factorization 2 = 2*m) (om : Odd m) (hd : d ∣ m)
    (pq : q.Prime) (q2 : q ≠ 2) (q5 : q ≠ 5)
    (ordinary : ¬ (q=23 ∨ q=41 ∨ q=53 ∨ q=97)) (res : 3 ∣ q+1)
    (seed : q ∣ 2^(2*d)+1) : False :=
  excludes_of_seed h only hb om pq q2 q5 ordinary res seed hd

private theorem composite_seed {n m d F : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n exceptional) (hb : n.factorization 2 = 2*m) (om : Odd m)
    (hF : F ∣ 2^(2*d)+1) (res : F % 3 = 2)
    (cop : Nat.Coprime F (2*5*23*41*53*97)) : ¬ d ∣ m := by
  obtain ⟨q, pq, qF, q3⟩ := o25_exists_prime_two_mod_three res
  have avoid : ¬ q ∣ 2*5*23*41*53*97 := by
    intro hd
    have hg := Nat.dvd_gcd qF hd
    rw [Nat.coprime_iff_gcd_eq_one.mp cop] at hg
    exact pq.ne_one (Nat.dvd_one.mp hg)
  have q2 : q ≠ 2 := by rintro rfl; exact avoid (by decide)
  have q5 : q ≠ 5 := by rintro rfl; exact avoid (by decide)
  have ordinary : ¬ exceptional q := by
    rintro (rfl | rfl | rfl | rfl) <;> exact avoid (by decide)
  exact excludes_of_seed h only hb om pq q2 q5 ordinary (by omega) (qF.trans hF)

private theorem mem_two {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : n.factorization 2 = 2*m) (om : Odd m) : 2 ∈ n.primeFactors := by
  have pos : 0 < m := by obtain ⟨v, eq⟩ := om; omega
  exact mem_pf h.2.ne' Nat.prime_two
    ((Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mpr (by omega))

private theorem binary_part {n m d : ℕ} (hb : n.factorization 2 = 2*m)
    (om : Odd m) (dm : d ∣ m) : 2^(2*d)+1 ∣ C n 2 := by
  obtain ⟨u, eq⟩ := dm
  have ou : Odd u := (Nat.odd_mul.mp (show Odd (d*u) by rwa [← eq])).2
  have hf : n.factorization 2 = (2*d)*u := by rw [hb, eq, Nat.mul_assoc]
  have lift := Odd.nat_add_dvd_pow_add_pow (2^(2*d)) 1 ou
  rw [one_pow, ← pow_mul, ← hf] at lift
  simpa only [C, Nat.add_comm 1] using lift

private theorem child {n q r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n exceptional) (qm : q ∈ n.primeFactors) (q2 : q ≠ 2)
    (ordinary : ¬ exceptional q) (pr : r.Prime) (r2 : r ≠ 2) (hr : r ∣ q+1) :
    r ∈ n.primeFactors := by
  exact mem_pf h.2.ne' pr (odd_dvd ((Nat.coprime_primes pr Nat.prime_two).mpr r2)
    ((edge h only qm q2 ordinary hr).trans (single_dvd h qm)))

private theorem no_second_five {n m q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n exceptional) (hb : n.factorization 2 = 2*m) (om : Odd m)
    (qm : q ∈ n.primeFactors) (q2 : q ≠ 2) (ordinary : ¬ exceptional q)
    (hr : 5 ∣ q+1) : False := by
  have tb : 5 ∣ C n 2 :=
    (show 5 ∣ 2^(2*1)+1 by decide).trans (binary_part hb om (one_dvd m))
  have sqr := collide h qm (mem_two h hb om) q2 (by decide : Nat.Prime 5) (by decide)
    (edge h only qm q2 ordinary hr) tb
  exact (by decide : ¬ exceptional 5) (only 5 (by decide) (by decide) sqr)

private theorem no_five {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n exceptional) (hb : n.factorization 2 = 2*m) (om : Odd m)
    (hd : 5 ∣ m) : False := by
  have tb : 5^2 ∣ C n 2 :=
    (show 5^2 ∣ 2^(2*5)+1 by decide).trans (binary_part hb om hd)
  have sqr : 5^2 ∣ n := odd_dvd (by decide : Nat.Coprime (5^2) 2)
    (tb.trans (single_dvd h (mem_two h hb om)))
  exact (by decide : ¬ exceptional 5) (only 5 (by decide) (by decide) sqr)

private def witness : ℕ → ℕ
  | 7 => 29
  | 13 => 1613
  | 17 => 137
  | 23 => 1013
  | 29 => 536903681
  | 31 => 8681
  | 37 => 149
  | 41 => 10169
  | 43 => 173
  | 47 => 3761
  | 53 => 586477649
  | 59 => 1181
  | 61 => 1709
  | 67 => 269
  | 71 => 569
  | 73 => 293
  | 79 => 317
  | 97 => 389
  | 101 => 809
  | 103 => 41201
  | 107 => 857
  | 109 => 5669
  | 127 => 509
  | _ => 1

private theorem witness_checked : ∀ i : Fin 128, i.val.Prime → i.val ≠ 2 → i.val ≠ 3 → i.val ≠ 5 → i.val ≠ 11 → i.val ≠ 19 → i.val ≠ 83 → i.val ≠ 89 → i.val ≠ 113 →
    (witness i.val ∣ 2^(2*i.val)+1) ∧ witness i.val % 3 = 2 ∧
      Nat.Coprime (witness i.val) (2*5*23*41*53*97) := by
  intro i hp h2 h3 h5 h11 h19 h83 h89 h113
  have table : (List.range 128).all (fun x =>
      decide (x.minFac ≠ x) || ([0,1,2,3,5,11,19,83,89,113] : List ℕ).contains x ||
      decide (witness x ∣ 2^(2*x)+1 ∧ witness x % 3 = 2 ∧ Nat.Coprime (witness x) (2*5*23*41*53*97))) = true := by
    decide +kernel
  have ok := List.all_eq_true.mp table i.val (List.mem_range.mpr i.isLt)
  simp only [Bool.or_eq_true_iff, decide_eq_true_eq, List.contains_iff_mem, or_assoc] at ok
  rcases ok with composite | special | result
  · exact (composite hp.minFac_eq).elim
  · have lb := hp.two_le
    simp only [List.mem_cons, List.not_mem_nil, or_false] at special
    omega
  · exact result


private theorem exclude11 {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n exceptional) (hb : n.factorization 2 = 2*m) (om : Odd m) (hd : 11 ∣ m) : False := by
  have root : 397 ∈ n.primeFactors := source (d := 11) (q := 397) h hb om hd (by norm_num) (by decide) (by decide +kernel)
  have leaf : 199 ∈ n.primeFactors := child (q := 397) (r := 199) h only root (by decide) (by decide) (by norm_num) (by decide) (by decide)
  exact no_second_five h only hb om leaf (by decide) (by decide) (by decide)

#print axioms exclude11

private theorem exclude19 {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n exceptional) (hb : n.factorization 2 = 2*m) (om : Odd m) (hd : 19 ∣ m) : False := by
  have root : 229 ∈ n.primeFactors := source (d := 19) (q := 229) h hb om hd (by norm_num) (by decide) (by decide +kernel)
  exact no_second_five h only hb om root (by decide) (by decide) (by decide)

#print axioms exclude19

private theorem exclude83 {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n exceptional) (hb : n.factorization 2 = 2*m) (om : Odd m) (hd : 83 ∣ m) : False := by
  have root : 997 ∈ n.primeFactors := source (d := 83) (q := 997) h hb om hd (by norm_num) (by decide) (by decide +kernel)
  have leaf : 499 ∈ n.primeFactors := child (q := 997) (r := 499) h only root (by decide) (by decide) (by norm_num) (by decide) (by decide)
  exact no_second_five h only hb om leaf (by decide) (by decide) (by decide)

#print axioms exclude83

private theorem exclude89 {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n exceptional) (hb : n.factorization 2 = 2*m) (om : Odd m) (hd : 89 ∣ m) : False := by
  have root : 1069 ∈ n.primeFactors := source (d := 89) (q := 1069) h hb om hd (by norm_num) (by decide) (by decide +kernel)
  exact no_second_five h only hb om root (by decide) (by decide) (by decide)

#print axioms exclude89

private theorem exclude113 {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n exceptional) (hb : n.factorization 2 = 2*m) (om : Odd m) (hd : 113 ∣ m) : False := by
  have root : 58309 ∈ n.primeFactors := source (d := 113) (q := 58309) h hb om hd (by norm_num) (by decide) (by decide +kernel)
  exact no_second_five h only hb om root (by decide) (by decide) (by decide)

#print axioms exclude113

/-- Under four-prime repeated support, three is the only possible prime divisor
of the odd binary half-exponent through 127. -/
theorem small_prime_eq_three {n m r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime → q ≠ 2 → q^2 ∣ n → q=23 ∨ q=41 ∨ q=53 ∨ q=97)
    (hb : n.factorization 2 = 2*m) (om : Odd m) (hp : r.Prime) (hd : r ∣ m)
    (hle : r ≤ 127) : r = 3 := by
  by_cases h2 : r = 2
  · subst r
    obtain ⟨v, hv⟩ := om
    omega
  by_cases h3 : r = 3
  · exact h3
  by_cases h5 : r = 5
  · subst r
    exact (no_five h only hb om hd).elim
  by_cases h11 : r = 11
  · subst r
    exact (exclude11 h only hb om hd).elim
  by_cases h19 : r = 19
  · subst r
    exact (exclude19 h only hb om hd).elim
  by_cases h83 : r = 83
  · subst r
    exact (exclude83 h only hb om hd).elim
  by_cases h89 : r = 89
  · subst r
    exact (exclude89 h only hb om hd).elim
  by_cases h113 : r = 113
  · subst r
    exact (exclude113 h only hb om hd).elim
  obtain ⟨dvd, res, cop⟩ := witness_checked ⟨r, by omega⟩ hp h2 h3 h5 h11 h19 h83 h89 h113
  exact (composite_seed (d := r) (F := witness r) h only hb om dvd res cop hd).elim


theorem no_bad_prime_le127 {n m p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime → q ≠ 2 → q^2 ∣ n → q=23 ∨ q=41 ∨ q=53 ∨ q=97)
    (hb : n.factorization 2 = 2*m) (om : Odd m) (hp : p.Prime) (hd : p ∣ m)
    (hle : p ≤ 127) (bad : p%8 = 5 ∨ p%8 = 7) : False := by
  have eq := small_prime_eq_three h only hb om hp hd hle
  omega

/-- A prime factor of the cofactor remaining after either residual prime
is removed exceeds 127, without requiring that the repeated odd prime be unique. -/
theorem cofactor_prime_gt_127 {n m p k r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime → q ≠ 2 → q^2 ∣ n → q=23 ∨ q=41 ∨ q=53 ∨ q=97)
    (hb : n.factorization 2 = 2*m) (om : Odd m) (hp : p = 2657 ∨ p = 3761)
    (hm : m = p*k) (hr : r.Prime) (hd : r ∣ k) : 127 < r := by
  by_contra! le
  have drm : r ∣ m := by rw [hm]; exact hd.trans (dvd_mul_left k p)
  have eq := small_prime_eq_three h only hb om hr drm le
  subst r
  obtain ⟨a, ha⟩ := hd
  rcases hp with rfl | rfl
  · apply BinaryResidualTripleExclusions.excludes_7971_of_support (S := exceptional) h only hb om (by decide)
    exact ⟨a, by rw [hm, ha]; omega⟩
  · apply BinaryResidualTripleExclusions.excludes_11283_of_support (S := exceptional) h only hb om (by decide)
    exact ⟨a, by rw [hm, ha]; omega⟩

end BinarySmallResidues

/-!
Every divisor of the odd binary half-exponent is 1 or 3 modulo 8 when all
repeated odd primes lie in {23, 41, 53, 97}. The public Aurifeuillean prime
witness is due to @PiggeryStudio. The exact order bound is the one in the
canonical reduction of the fixed-large-prime binary exponent problem.
-/

namespace BinaryDivisorResidues

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.EventAurif
  (aurif_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3
  (four_mul_prime_dvd_pred)

/-- Bad prime indices generate an ordinary prime greater than every exception. -/
private theorem no_bad_large_prime {n m p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime → q ≠ 2 → q ^ 2 ∣ n → q = 23 ∨ q = 41 ∨ q = 53 ∨ q = 97)
    (hb : n.factorization 2 = 2 * m) (om : Odd m) (hp : p.Prime) (hd : p ∣ m)
    (large : 127 < p) (bad : p % 8 = 5 ∨ p % 8 = 7) : False := by
  obtain ⟨q, hq, q5, q3, seed⟩ := aurif_prime p bad
  have seed4 : q ∣ 4 ^ p + 1 := by
    simpa only [pow_mul, show (2 : ℕ) ^ 2 = 4 by decide] using seed
  have order := four_mul_prime_dvd_pred hp (by omega) hq q5 seed4
  have qpos := hq.two_le
  have lower : 4 * p ≤ q - 1 := Nat.le_of_dvd (by omega) order
  have ordinary : ¬ (q = 23 ∨ q = 41 ∨ q = 53 ∨ q = 97) := by omega
  exact BinarySmallResidues.no_seed_two_mod_three h only hb om hd hq (by omega) q5
    ordinary (by omega) seed

theorem prime_residue {n m p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime → q ≠ 2 → q ^ 2 ∣ n → q = 23 ∨ q = 41 ∨ q = 53 ∨ q = 97)
    (hb : n.factorization 2 = 2 * m) (om : Odd m) (hp : p.Prime) (hd : p ∣ m) :
    p % 8 = 1 ∨ p % 8 = 3 := by
  obtain ⟨u, huv⟩ := hd
  have oddp : Odd p := (Nat.odd_mul.mp (show Odd (p * u) by rwa [← huv])).1
  have parity := Nat.odd_iff.mp oddp
  by_contra hn
  have bad : p % 8 = 5 ∨ p % 8 = 7 := by omega
  by_cases small : p ≤ 127
  · exact BinarySmallResidues.no_bad_prime_le127 h only hb om hp ⟨u, huv⟩ small bad
  · exact no_bad_large_prime h only hb om hp ⟨u, huv⟩ (by omega) bad

private theorem product_residue (l : List ℕ)
    (good : ∀ p ∈ l, p % 8 = 1 ∨ p % 8 = 3) :
    l.prod % 8 = 1 ∨ l.prod % 8 = 3 := by
  induction l with
  | nil => decide
  | cons a l ih =>
    have ha := good a List.mem_cons_self
    have hl := ih (fun p hp => good p (List.mem_cons_of_mem _ hp))
    rw [List.prod_cons, Nat.mul_mod]
    rcases ha with ha | ha <;> rcases hl with hl | hl <;> simp [ha, hl]

/-- The complete divisor restriction, including composite indices and multiplicity. -/
theorem divisor_residue {n m d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime → q ≠ 2 → q ^ 2 ∣ n → q = 23 ∨ q = 41 ∨ q = 53 ∨ q = 97)
    (hb : n.factorization 2 = 2 * m) (om : Odd m) (hd : d ∣ m) :
    d % 8 = 1 ∨ d % 8 = 3 := by
  have mpos : m ≠ 0 := by obtain ⟨u, hu⟩ := om; omega
  have dpos : d ≠ 0 := fun hz => mpos (zero_dvd_iff.mp (hz ▸ hd))
  have good : ∀ p ∈ d.primeFactorsList, p % 8 = 1 ∨ p % 8 = 3 := by
    intro p hp
    exact prime_residue h only hb om (Nat.prime_of_mem_primeFactorsList hp)
      ((Nat.dvd_of_mem_primeFactorsList hp).trans hd)
  simpa only [Nat.prod_primeFactorsList dpos] using product_residue d.primeFactorsList good

end BinaryDivisorResidues

namespace BinaryResidualCofactorGap

theorem cofactor_eq_one_or_ge_131 {k : ℕ} (hk : 0 < k)
    (large : ∀ r : ℕ, r.Prime → r ∣ k → 127 < r) : k = 1 ∨ 131 ≤ k := by
  by_cases unit : k = 1
  · exact Or.inl unit
  right
  let r := k.minFac
  have prime : r.Prime := Nat.minFac_prime unit
  have lower : 127 < r := large r prime (Nat.minFac_dvd k)
  have endpoint : 131 ≤ r := by
    by_contra! smaller
    have choices : r = 128 ∨ r = 129 ∨ r = 130 := by omega
    rcases choices with e | e | e <;> rw [e] at prime <;> norm_num at prime
  exact endpoint.trans (Nat.le_of_dvd hk (Nat.minFac_dvd k))

theorem binary_gap {a p k : ℕ} (ha : a = 2 * (p * k)) (hk : 0 < k)
    (large : ∀ r : ℕ, r.Prime → r ∣ k → 127 < r) :
    a = 2 * p ∨ 2 * (p * 131) ≤ a := by
  rcases cofactor_eq_one_or_ge_131 hk large with e | h
  · left
    simpa [e] using ha
  · right
    rw [ha]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left p h)

end BinaryResidualCofactorGap

namespace BinaryResidualCofactorGap

theorem residual_binary_gap {n m p k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ r : ℕ, r.Prime → r ≠ 2 → r^2 ∣ n → r = 23 ∨ r = 41 ∨ r = 53 ∨ r = 97)
    (binary : padicValNat 2 n = 2*m) (om : Odd m)
    (hp : p = 2657 ∨ p = 3761) (hm : m = p*k) :
    padicValNat 2 n = 2*p ∨ 2*(p*131) ≤ padicValNat 2 n := by
  have hb : n.factorization 2 = 2*m := (show n.factorization 2 = padicValNat 2 n by rw [Nat.factorization_def n Nat.prime_two, Nat.padicValNat_def]).trans binary
  have hk : 0 < k := by
    by_contra! hz
    have zero : k = 0 := by omega
    simp [zero] at hm
    obtain ⟨x, hx⟩ := om
    omega
  apply binary_gap (k := k) (by simpa [hm] using binary) hk
  intro r pr dv
  exact BinarySmallResidues.cofactor_prime_gt_127 h only hb om hp hm pr dv

end BinaryResidualCofactorGap

#print axioms BinarySmallResidues.small_prime_eq_three
#print axioms BinarySmallResidues.cofactor_prime_gt_127
#print axioms BinaryResidualCofactorGap.residual_binary_gap

#print axioms BinaryDivisorResidues.divisor_residue
