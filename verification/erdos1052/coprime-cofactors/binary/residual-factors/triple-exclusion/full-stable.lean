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

private abbrev Only (n z : ℕ) := ∀ q : ℕ, q.Prime → q ≠ 2 → q^2 ∣ n → q = z
private abbrev C (n q : ℕ) := 1 + q ^ n.factorization q

private theorem simple {n z q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Only n z) (mem : q ∈ n.primeFactors) (q2 : q ≠ 2) (qz : q ≠ z) :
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

private theorem edge {n z q r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Only n z) (qm : q ∈ n.primeFactors) (q2 : q ≠ 2) (qz : q ≠ z)
    (divisor : r ∣ q+1) : r ∣ C n q := by
  simpa only [C, simple h only qm q2 qz, pow_one, Nat.add_comm 1] using divisor

private theorem child {n z q r : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Only n z)
    (qm : q ∈ n.primeFactors) (q2 : q ≠ 2) (qz : q ≠ z)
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

/-- Both triple residuals are excluded for every possible repeated odd prime. -/
theorem exclusions {n m z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime → q ≠ 2 → q^2 ∣ n → q = z)
    (hb : n.factorization 2 = 2*m) (om : Odd m) : (¬7971 ∣ m) ∧ (¬11283 ∣ m) := by
  constructor
  · intro hd
    by_cases good : 159421 ≠ z ∧ 79 ≠ z ∧ 1009 ≠ z ∧ 5 ≠ z
    ·
      have m159421 : 159421 ∈ n.primeFactors := source h hb om hd prime159421 (by decide) (by decide +kernel)
      have m79 : 79 ∈ n.primeFactors := child h only m159421 (by decide) (by omega) (by norm_num : Nat.Prime 79) (by decide) (by decide)
      have m1009 : 1009 ∈ n.primeFactors := child h only m159421 (by decide) (by omega) (by norm_num : Nat.Prime 1009) (by decide) (by decide)
      have sqr : 5^2 ∣ n := collide h m79 m1009 (by decide) (by norm_num : Nat.Prime 5) (by decide)
        (edge h only m79 (by decide) (by omega) (by decide))
        (edge h only m1009 (by decide) (by omega) (by decide))
      have := only 5 (by norm_num : Nat.Prime 5) (by decide) sqr
      omega
    ·
      have m235734677622601 : 235734677622601 ∈ n.primeFactors := source h hb om hd prime235734677622601 (by decide) (by decide +kernel)
      have m17 : 17 ∈ n.primeFactors := child h only m235734677622601 (by decide) (by omega) (by norm_num : Nat.Prime 17) (by decide) (by decide)
      have sqr : 3^2 ∣ n := odd_dvd (by decide : Nat.Coprime (3^2) 2)
        ((edge h only m17 (by decide) (by omega) (by decide : 3^2 ∣ 17+1)).trans (single_dvd h m17))
      have := only 3 Nat.prime_three (by decide) sqr
      omega
  · intro hd
    by_cases good : 781505713 ≠ z ∧ 12539 ≠ z ∧ 11 ≠ z
    ·
      have m781505713 : 781505713 ∈ n.primeFactors := source h hb om hd prime781505713 (by decide) (by decide +kernel)
      have m12539 : 12539 ∈ n.primeFactors := child h only m781505713 (by decide) (by omega) (by norm_num : Nat.Prime 12539) (by decide) (by decide)
      have sqr : 11^2 ∣ n := collide h m781505713 m12539 (by decide) (by norm_num : Nat.Prime 11) (by decide)
        (edge h only m781505713 (by decide) (by omega) (by decide))
        (edge h only m12539 (by decide) (by omega) (by decide))
      have := only 11 (by norm_num : Nat.Prime 11) (by decide) sqr
      omega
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

#print axioms BinaryResidualTripleExclusions.exclusions
