import OMAReductions.R_Erdos1052_erdos_1052_R49_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Exclusion of the exceptional prime 167772161 in the single repeated odd-prime case.
The phantom-prime exclusion is due to M. Hargrave (Theorem 5.7, Zenodo 24713536).
This file formalizes it using an explicit finite search, a uniform bound for all
remaining simple primes, and a kernel-checked compositeness certificate.
-/

-- Product formula and simple-prime closure lemmas adapted from @adammcarter,
-- in canonical reductions Erdos1052.erdos_1052.R1.H2.R1.H1.R1 and
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1 (Apache-2.0).
namespace OMA.W95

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

theorem prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs

theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

theorem S_mem {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem S_sq {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (m + 1) * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

theorem facts {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ 2 ^ m + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * ((2 ^ m + 1) * ∏ p ∈ P, (p + 1)) = (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      (2 ^ m + 1)
    rwa [← mul_assoc] at h

theorem kernel_balance {n : ℕ} {N : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ N → n.factorization r = 1) :
    (2 ^ n.factorization 2 + 1) *
        (∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), (1 + z ^ n.factorization z)) *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), (p + 1) =
      2 ^ (n.factorization 2 + 1) *
        (∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z) *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), p := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hprod := prod_eq_two_mul h
  have hself := prod_primeFactors_pow_self hn0
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩
  rw [← Finset.mul_prod_erase _ _ h2mem,
    ← Finset.prod_filter_mul_prod_filter_not (n.primeFactors.erase 2) (fun r => r ∈ N)] at hprod hself
  have hPs : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), n.factorization p = 1 :=
    fun p hp => by
      obtain ⟨h1, hpN⟩ := Finset.mem_filter.mp hp
      exact hs p (Finset.mem_of_mem_erase h1) (Finset.ne_of_mem_erase h1) hpN
  have e1 : ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), (1 + p ^ n.factorization p) =
      ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), (p + 1) :=
    Finset.prod_congr rfl fun p hp => by rw [hPs p hp, pow_one, add_comm]
  have e2 : ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), p ^ n.factorization p =
      ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), p :=
    Finset.prod_congr rfl fun p hp => by rw [hPs p hp, pow_one]
  rw [e1] at hprod
  rw [e2] at hself
  rw [pow_succ]
  linarith

theorem two_dvd_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : 2 ∣ n := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hprod := prod_eq_two_mul h
  by_contra h2
  have hev : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := fun e => h2 (e ▸ Nat.dvd_of_mem_primeFactors hp)
    have hpo : Odd p := hpp.odd_of_ne_two hp2
    have := (hpo.pow (n := n.factorization p)).add_one
    rw [add_comm]
    exact even_iff_two_dvd.mp this
  have h2k : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hprod, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hev
  have hcard : n.primeFactors.card ≤ 1 := by
    by_contra hc
    have h4 : 2 ^ 2 ∣ 2 * n := (pow_dvd_pow 2 (by omega)).trans h2k
    norm_num at h4
    omega
  rcases Nat.lt_or_ge n.primeFactors.card 1 with hc | hc
  · have h0 : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    have hself := prod_primeFactors_pow_self hn0
    rw [h0, Finset.prod_empty] at hprod hself
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : n.primeFactors.card = 1)
    have hself := prod_primeFactors_pow_self hn0
    rw [hp, Finset.prod_singleton] at hprod hself
    have h1 : n = 1 := by omega
    rw [h1] at hp
    simp at hp

theorem filter_mem_singleton {n z : ℕ} (hz : z ∈ n.primeFactors) (hz2 : z ≠ 2) :
    (n.primeFactors.erase 2).filter (fun r => r ∈ ({z} : Finset ℕ)) = {z} := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro ⟨-, rfl⟩
    rfl
  · rintro rfl
    exact ⟨⟨hz2, hz⟩, rfl⟩

theorem kernel_balance_one {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z ∈ n.primeFactors)
    (hz2 : z ≠ 2) (hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1) :
    (∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), p.Prime ∧ p ≠ 2) ∧
    (2 ^ n.factorization 2 + 1) * (1 + z ^ n.factorization z) *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), (p + 1) =
      2 ^ (n.factorization 2 + 1) * z ^ n.factorization z *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), p := by
  have h2 := two_dvd_of_isUnitaryPerfect h
  have hs' : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ ({z} : Finset ℕ) → n.factorization r = 1 :=
    fun r hr hr2 hrN => hs r hr hr2 (fun e => hrN (Finset.mem_singleton.mpr e))
  have E := kernel_balance (N := {z}) h h2 hs'
  rw [filter_mem_singleton hz hz2, Finset.prod_singleton, Finset.prod_singleton] at E
  refine ⟨fun p hp => ?_, E⟩
  have h1 := (Finset.mem_filter.mp hp).1
  exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩

theorem simple_of_unique_repeated {n z : ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) :
    z ∣ n ∧ ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1 := by
  refine ⟨(dvd_pow_self z two_ne_zero).trans ((hS z).mpr rfl).2.2, fun r hr hr2 hrz => ?_⟩
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrd := Nat.dvd_of_mem_primeFactors hr
  have hpos : 0 < n.factorization r := hrp.factorization_pos_of_dvd hn hrd
  by_contra hne
  have h2 : 2 ≤ n.factorization r := by omega
  have : r ^ 2 ∣ n := (hrp.pow_dvd_iff_le_factorization hn).mpr h2
  exact hrz ((hS r).mp ⟨hrp, hr2, this⟩)

/-- Algebraic input for the finite search in the exceptional v₂(a) = 23 case. -/
structure SimplePart (z : ℕ) where
  a : ℕ
  e : ℕ
  primes : Finset ℕ
  exceptional_prime : z.Prime
  exponent_ge : 2 ≤ e
  valuation : padicValNat 2 a = 23
  a_ge : 2 ^ 23 ≤ a
  elementary : ∀ p ∈ primes, p.Prime ∧ p ≠ 2
  disjoint : z ∉ primes
  balance :
    (2 ^ a + 1) * (1 + z ^ e) * ∏ p ∈ primes, (p + 1) =
      2 ^ (a + 1) * z ^ e * ∏ p ∈ primes, p

theorem exists_simplePart {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (ht : padicValNat 2 (padicValNat 2 n) = 23) :
    ∃ C : SimplePart z, C.a = padicValNat 2 n ∧ C.e = n.factorization z := by
  obtain ⟨hz, hz2, hsq⟩ := (unique z).mpr rfl
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' unique
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, hE⟩ := kernel_balance_one h hzpf hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at hE
  have ha0 : padicValNat 2 n ≠ 0 := by
    intro heq
    rw [heq, padicValNat_zero_right] at ht
    contradiction
  have ha : 2 ^ 23 ∣ padicValNat 2 n := by
    rw [← ht]
    exact pow_padicValNat_dvd
  exact ⟨{ a := padicValNat 2 n
           e := n.factorization z
           primes := (n.primeFactors.erase 2).filter (fun p => p ∉ ({z} : Finset ℕ))
           exceptional_prime := hz
           exponent_ge := (hz.pow_dvd_iff_le_factorization h.2.ne').mp hsq
           valuation := ht
           a_ge := Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) ha
           elementary := hP
           disjoint := by simp
           balance := hE }, rfl, rfl⟩

namespace SimplePart

private theorem prime_in_kernel {z : ℕ} (C : SimplePart z) (q : ℕ)
    (hq : q.Prime) (h : q ∣ z ^ C.e) : q ∈ ({z} : Finset ℕ) :=
  Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq C.exceptional_prime).mp (hq.dvd_of_dvd_pow h))

theorem close_next {z q p : ℕ} (C : SimplePart z) (hq : q.Prime)
    (hq2 : q ≠ 2) (hqz : q ≠ z) (hp : p ∈ C.primes) (hd : q ∣ p + 1) : q ∈ C.primes := by
  apply S_mem C.elementary C.prime_in_kernel C.balance hq hq2 (by simpa using hqz)
  exact (hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _

theorem close_kernel {z q : ℕ} (C : SimplePart z) (hq : q.Prime)
    (hq2 : q ≠ 2) (hqz : q ≠ z) (hd : q ∣ z ^ C.e + 1) : q ∈ C.primes := by
  apply S_mem C.elementary C.prime_in_kernel C.balance hq hq2 (by simpa using hqz)
  rw [Nat.add_comm 1 (z ^ C.e)]
  exact (hd.mul_left _).mul_right _

theorem no_square {z q : ℕ} (C : SimplePart z) (hq : q.Prime)
    (hq2 : q ≠ 2) (hqz : q ≠ z) :
    ¬ q ^ 2 ∣ (z ^ C.e + 1) * ∏ p ∈ C.primes, (p + 1) := by
  intro hd
  apply S_sq C.elementary C.prime_in_kernel C.balance hq hq2 (by simpa using hqz)
  simpa only [pow_two, Nat.add_comm (z ^ C.e) 1, mul_assoc] using hd.mul_left (2 ^ C.a + 1)

theorem unique_parent {z q p s : ℕ} (C : SimplePart z) (hq : q.Prime)
    (hq2 : q ≠ 2) (hqz : q ≠ z) (hp : p ∈ C.primes) (hs : s ∈ C.primes)
    (hqp : q ∣ p + 1) (hqs : q ∣ s + 1) : p = s := by
  have rules := facts C.elementary C.prime_in_kernel C.balance
  exact rules.2.2.1 q hq hq2 (by simpa using hqz) p hp s hs hqp hqs

end SimplePart

end OMA.W95
namespace OMA.W95.SimplePart

/-- The sharp search window is expressed by cross-multiplication over the naturals. -/
private theorem ratio_window (A Z N D : ℕ)
    (ha : 5000000000000 ≤ A) (hz : 5000000000000 ≤ Z) (hd : 0 < D)
    (h : (A + 1) * (Z + 1) * N = 2 * A * Z * D) :
    1999999999999 * D < 1000000000000 * N ∧ N < 2 * D := by
  have gap : 1999999999999 * (A + 1) * (Z + 1) < 2000000000000 * A * Z := by
    have h1 := Nat.mul_le_mul_left A hz
    have h2 := Nat.mul_le_mul_left Z ha
    nlinarith only [h1, h2, ha, hz]
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := (A + 1) * (Z + 1))
    calc
      1999999999999 * D * ((A + 1) * (Z + 1)) = 1999999999999 * (A + 1) * (Z + 1) * D := by ring
      _ < 2000000000000 * A * Z * D := Nat.mul_lt_mul_of_pos_right gap hd
      _ = 1000000000000 * ((A + 1) * (Z + 1) * N) := by rw [h]; ring
      _ = 1000000000000 * N * ((A + 1) * (Z + 1)) := by ring
  · apply Nat.lt_of_mul_lt_mul_right (a := (A + 1) * (Z + 1))
    have g : A * Z < (A + 1) * (Z + 1) := by nlinarith
    calc
      N * ((A + 1) * (Z + 1)) = 2 * A * Z * D := by simpa [mul_comm N] using h
      _ = (2 * D) * (A * Z) := by ring
      _ < 2 * D * ((A + 1) * (Z + 1)) := Nat.mul_lt_mul_of_pos_left g (by omega)

theorem window (C : OMA.W95.SimplePart 167772161) :
    1999999999999 * (∏ p ∈ C.primes, p) < 1000000000000 * (∏ p ∈ C.primes, (p + 1)) ∧
      (∏ p ∈ C.primes, (p + 1)) < 2 * (∏ p ∈ C.primes, p) := by
  apply ratio_window (2 ^ C.a) (167772161 ^ C.e)
  · exact (show 5000000000000 ≤ (2 : ℕ) ^ 43 by decide).trans <|
      Nat.pow_le_pow_right (by decide) ((show 43 ≤ (2 : ℕ) ^ 23 by decide).trans C.a_ge)
  · exact (show 5000000000000 ≤ (167772161 : ℕ) ^ 2 by decide).trans <|
      Nat.pow_le_pow_right (by decide) C.exponent_ge
  · exact Nat.pos_of_ne_zero <| Finset.prod_ne_zero_iff.mpr fun p hp => (C.elementary p hp).1.ne_zero
  · simpa only [pow_succ, Nat.add_comm 1 (167772161 ^ C.e), mul_comm (2 ^ C.a) 2] using C.balance

end OMA.W95.SimplePart
namespace OMA.W95.SimplePart

/-- Unconsumed ordinary prime divisors available after the prefix. -/
def roots (P : Finset ℕ) : Finset ℕ := P.filter fun q => ∀ s ∈ P, ¬ q ∣ s+1

/-- Odd prime factors of a successor, after removing the exceptional prime. -/
def children (z p : ℕ) : Finset ℕ := ((p+1).primeFactors.erase 2).erase z

theorem child_spec {z p q : ℕ} (C : OMA.W95.SimplePart z) (hp : p ∈ C.primes)
    (hq : q ∈ children z p) :
    q ∈ C.primes ∧ q < p ∧ q ∣ p+1 ∧ (p+1).factorization q = 1 ∧
      ∀ s ∈ C.primes, s < p → ¬q ∣ s+1 := by
  obtain ⟨hqz, hq0⟩ := Finset.mem_erase.mp hq
  obtain ⟨hq2,hq'⟩ := Finset.mem_erase.mp hq0
  have prime := Nat.prime_of_mem_primeFactors hq'
  have dvd := Nat.dvd_of_mem_primeFactors hq'
  have hs := C.close_next prime hq2 hqz hp dvd
  have hpp := C.elementary p hp
  have h1 := OMA.W95.two_mul_le prime hq2 hpp.1 hpp.2 dvd
  have h2 := prime.two_le
  refine ⟨hs, by omega, dvd, ?_, ?_⟩
  · have hpos := prime.factorization_pos_of_dvd (by omega : p+1 ≠ 0) dvd
    have hn : ¬ 2 ≤ (p+1).factorization q := by
      intro h
      have sq := (prime.pow_dvd_iff_le_factorization (by omega : p+1 ≠ 0)).mpr h
      have rules := OMA.W95.facts C.elementary C.prime_in_kernel C.balance
      exact rules.2.2.2.2.2.1 q prime hq2 (by simpa using hqz) p hp (by simpa [pow_two] using sq)
    omega
  · intro s hs' hsp hd
    exact (ne_of_lt hsp) (C.unique_parent prime hq2 hqz hs' hp hd dvd)

theorem children_eq_roots {z p : ℕ} (C : OMA.W95.SimplePart z) (hp : p ∈ C.primes)
    (P : Finset ℕ) (hP : ∀ q, q ∈ P ↔ q ∈ C.primes ∧ q < p) :
    children z p = (roots P).filter (fun q => q ∣ p+1) := by
  ext q
  constructor
  · intro hq
    obtain ⟨hs, hlt, hd, _, unused⟩ := C.child_spec hp hq
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(hP q).mpr ⟨hs,hlt⟩, ?_⟩, hd⟩
    intro s hs'
    obtain ⟨hs1, hs2⟩ := (hP s).mp hs'
    exact unused s hs1 hs2
  · intro hq
    obtain ⟨hr, hd⟩ := Finset.mem_filter.mp hq
    have hs := ((hP q).mp (Finset.mem_filter.mp hr).1).1
    obtain ⟨prime, hne⟩ := C.elementary q hs
    have hqz : q ≠ z := fun h => C.disjoint (h ▸ hs)
    exact Finset.mem_erase.mpr ⟨hqz, Finset.mem_erase.mpr ⟨hne, Nat.mem_primeFactors.mpr
      ⟨prime, hd, by omega⟩⟩⟩

theorem factor_children {z p : ℕ} (C : OMA.W95.SimplePart z) (hz2 : z ≠ 2) (hp : p ∈ C.primes) :
    1 ≤ (p+1).factorization 2 ∧
    p+1 = 2 ^ (p+1).factorization 2 * z ^ (p+1).factorization z * ∏ q ∈ children z p, q := by
  let n := p+1
  have hn : n ≠ 0 := by dsimp [n]; omega
  have hpp := C.elementary p hp
  have heven : 2 ∣ n := by
    rcases hpp.1.eq_two_or_odd with heq | hodd
    · exact (hpp.2 heq).elim
    · dsimp [n]; omega
  have h2mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, heven, hn⟩
  refine ⟨(Nat.prime_two.dvd_iff_one_le_factorization hn).mp heven, ?_⟩
  let f : ℕ → ℕ := fun q => q ^ n.factorization q
  have root : n = 2 ^ n.factorization 2 * ∏ q ∈ n.primeFactors.erase 2, f q := by
    calc
      n = ∏ q ∈ n.primeFactors, f q := (OMA.W95.prod_primeFactors_pow_self hn).symm
      _ = _ := (Finset.mul_prod_erase n.primeFactors f h2mem).symm
  have next : (∏ q ∈ n.primeFactors.erase 2, f q) = f z * ∏ q ∈ children z p, f q := by
    by_cases hz : z ∈ n.primeFactors.erase 2
    · exact (Finset.mul_prod_erase (n.primeFactors.erase 2) f hz).symm
    · have hzn : ¬ z ∣ n := fun h => hz <| Finset.mem_erase.mpr
        ⟨hz2,Nat.mem_primeFactors.mpr ⟨C.exceptional_prime, h, hn⟩⟩
      have hfz : f z = 1 := by simp [f,Nat.factorization_eq_zero_of_not_dvd hzn]
      change _ = f z * ∏ q ∈ (n.primeFactors.erase 2).erase z, f q
      simp [hfz, Finset.erase_eq_of_notMem hz]
  have hprod : (∏ q ∈ children z p, f q) = ∏ q ∈ children z p, q := by
    apply Finset.prod_congr rfl
    intro q hq
    have hq1 := (C.child_spec hp hq).2.2.2.1
    dsimp [f, n]
    rw [hq1,pow_one]
  change n = 2 ^ n.factorization 2 * f z * ∏ q ∈ children z p, q
  calc
    n = _ := root
    _ = _ := by rw [next, hprod, mul_assoc]

end OMA.W95.SimplePart
namespace OMA.W95.SimplePart

theorem roots_insert {z p : ℕ} (C : OMA.W95.SimplePart z) (hp : p ∈ C.primes)
    (P : Finset ℕ) (hP : ∀ q, q ∈ P ↔ q ∈ C.primes ∧ q < p) :
    roots (insert p P) = insert p (roots P \ children z p) := by
  have hp_prime := C.elementary p hp
  have hpnew : p ∈ roots (insert p P) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_insert_self p P, ?_⟩
    intro s hs hd
    rcases Finset.mem_insert.mp hs with rfl | hs
    · have := OMA.W95.two_mul_le hp_prime.1 hp_prime.2 hp_prime.1 hp_prime.2 hd
      have := hp_prime.1.two_le
      omega
    · obtain ⟨hs', hsp⟩ := (hP s).mp hs
      have hps := C.elementary s hs'
      have := OMA.W95.two_mul_le hp_prime.1 hp_prime.2 hps.1 hps.2 hd
      omega
  ext q
  by_cases hqp : q = p
  · subst q
    exact iff_of_true hpnew (Finset.mem_insert_self _ _)
  rw [Finset.mem_insert, or_iff_right hqp, Finset.mem_sdiff]
  rw [C.children_eq_roots hp P hP]
  constructor
  · intro h
    obtain ⟨hmember, hfree⟩ := Finset.mem_filter.mp h
    have hqP : q ∈ P := (Finset.mem_insert.mp hmember).resolve_left hqp
    refine ⟨Finset.mem_filter.mpr ⟨hqP, fun s hs => hfree s (Finset.mem_insert_of_mem hs)⟩, ?_⟩
    exact fun hbad => hfree p (Finset.mem_insert_self _ _) (Finset.mem_filter.mp hbad).2
  · rintro ⟨hr, hnc⟩
    obtain ⟨hqP, hfree⟩ := Finset.mem_filter.mp hr
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_insert_of_mem hqP, ?_⟩
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact fun hd => hnc (Finset.mem_filter.mpr ⟨hr,hd⟩)
    · exact hfree _ hs

end OMA.W95.SimplePart

/-! Arithmetic checker for the fixed phantom prime. The interval pruning design is
adapted from M. Hargrave's archive (Zenodo 24713536), ThmAChecker.lean and
proofs/verify-thmC/zsearch.py. The fixed abundance window, linear tail bound,
and explicit divisor-witness certificate are specific to this file. -/
namespace Phantom167

def z : Nat := 167772161
def scale : Nat := 1000000000000

inductive Cert where
  | over
  | tail
  | advance (next : Nat) (ws : List Nat) (rest : Cert)
  | choose (yes no : Cert)

def subproducts : List Nat → List Nat
  | [] => [1]
  | r :: rs => let ds := subproducts rs; ds ++ ds.map (r * ·)

def candTest (y l h : Nat) (ws : List Nat) : Bool :=
  decide (y < l ∨ h ≤ y ∨ y = z) ||
    ws.any fun f => decide (1 < f ∧ f < y ∧ y % f = 0)

def candLoop (D l h : Nat) (ws : List Nat) : Nat → Bool
  | 0 => true
  | b + 1 => decide (2 ^ (b+1) * D ≤ l) ||
     (candTest (2 ^ (b+1) * D - 1) l h ws && candLoop D l h ws b)

def gap (roots : List Nat) (l h : Nat) (ws : List Nat) : Bool :=
  decide (l ≤ h ∧ h ≤ z ^ 2) &&
    (subproducts roots).all fun d =>
      [d, z * d].all fun v =>
        candLoop v l h ws (Nat.log2 (h / v) + 1)

def tailOK (roots : List Nat) (num den l : Nat) : Bool :=
  let M := l-1
  let k := 2 * roots.length + 12
  decide (k < M ∧ 2*M ≤ z^2 ∧ num*M*scale < den*(M-k)*(2*scale-1))

def takeRoots (roots : List Nat) (x : Nat) : List Nat :=
  roots.filter (fun r => decide ((x+1) % r ≠ 0)) ++ [x]

def check : Cert → List Nat → Nat → Nat → Nat → Bool
  | .over, _, n, d, _ => decide (2*d ≤ n)
  | .tail, rs, n, d, l => tailOK rs n d l
  | .advance h ws t, rs, n, d, l => gap rs l h ws && check t rs n d h
  | .choose t u, rs, n, d, l =>
      check t (takeRoots rs l) (n*(l+1)) (d*l) (l+1) && check u rs n d (l+1)

end Phantom167

namespace Phantom167

theorem advance_checked {rs n d l h ws t} (hp : gap rs l h ws = true)
    (ht : check t rs n d h = true) : check (.advance h ws t) rs n d l = true :=
  by simp [check, hp, ht]

theorem choose_checked {rs n d l t u} (hyes : check t (takeRoots rs l) (n*(l+1)) (d*l) (l+1) = true)
    (hno : check u rs n d (l+1) = true) : check (.choose t u) rs n d l = true :=
  by simp [check, hyes, hno]

end Phantom167

namespace Phantom167

/-- If all candidate slots below a bound were eliminated, any slot hit by a
represented number has passed the local compositeness test. -/
theorem candLoop_sound {D l h : Nat} {ws : List Nat} (hd : 0 < D) :
    ∀ B, candLoop D l h ws B = true → ∀ b, 0 < b → b ≤ B →
      l ≤ 2 ^ b * D - 1 → candTest (2 ^ b * D - 1) l h ws = true := by
  intro B
  induction B with
  | zero => intro _ b hb hb'; omega
  | succ B ih =>
    intro hl b hb hb' hLb
    have hpos : 0 < 2 ^ b * D := Nat.mul_pos (Nat.two_pow_pos _) hd
    have hmono : 2 ^ b * D ≤ 2 ^ (B+1) * D :=
      Nat.mul_le_mul_right D (Nat.pow_le_pow_right (by decide) hb')
    simp only [candLoop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hl
    rcases hl with hl | ⟨ht,hl⟩
    · omega
    · by_cases heq : b=B+1
      · simpa [heq] using ht
      · exact ih hl b hb (by omega) hLb

theorem candTest_no_prime {y l h : Nat} {ws : List Nat} (hp : y.Prime)
    (hl : l ≤ y) (hh : y < h) (hn : y ≠ z) : candTest y l h ws = false := by
  simp only [candTest, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_or,
    not_lt.mpr hl, not_le.mpr hh, hn, not_false_eq_true, and_self, true_and]
  apply List.any_eq_false.mpr
  intro f hf
  have hnot : ¬(1 < f ∧ f < y ∧ y % f = 0) := by
    rintro ⟨h1,h2,hmod⟩
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  simp [hnot]

/-- A prime in the sorted-prefix gap cannot have the canonical next-prime
shape 2^b z^j d - 1. Here d is a subset product of prefix roots. -/
theorem gap_sound {roots ws : List Nat} {l h y d b j : Nat}
    (ok : gap roots l h ws = true) (hp : y.Prime) (hy : y ≠ z)
    (hl : l ≤ y) (hh : y < h) (hd : d ∈ subproducts roots) (hdpos : 0 < d)
    (hb : 0 < b) (eqn : y+1 = 2^b * z^j * d) : False := by
  simp only [gap, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  have hb2 : 2 ≤ 2^b := by
    have := Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ b by omega)
    simpa using this
  have hj : j ≤ 1 := by
    by_contra! hj
    have hz2 : z^2 ≤ z^j := Nat.pow_le_pow_right (by decide : 0 < z) hj
    have hmul : z^j ≤ 2^b * z^j := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    have hright : 2^b*z^j ≤ 2^b*z^j*d := Nat.le_mul_of_pos_right _ hdpos
    have htwo : 2*z^j ≤ 2^b*z^j := Nat.mul_le_mul_right _ hb2
    have hzpos : 0 < z^j := Nat.pow_pos (by decide : 0 < z)
    omega
  have hv : z^j*d ∈ [d,z*d] := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with hj | hj <;> simp [hj]
  have hvpos : 0 < z^j*d := Nat.mul_pos (Nat.pow_pos (by decide : 0 < z)) hdpos
  have hyEq : 2^b * (z^j*d) = y+1 := by simpa [Nat.mul_assoc] using eqn.symm
  have hbd : 2^b ≤ h / (z^j*d) := (Nat.le_div_iff_mul_le hvpos).mpr (by omega)
  have hlog : b ≤ (h / (z^j*d)).log2 := by
    have hpos : 0 < h / (z^j*d) := lt_of_lt_of_le (Nat.two_pow_pos _) hbd
    exact (Nat.le_log2 hpos.ne').mpr hbd
  have htest := candLoop_sound hvpos _ (ok.2 d hd (z^j*d) hv) b hb
    (Nat.le_succ_of_le hlog) (show l ≤ 2^b*(z^j*d)-1 by omega)
  rw [hyEq, Nat.add_sub_cancel] at htest
  rw [candTest_no_prime hp hl hh hy] at htest
  contradiction

/-- The four interfaces link the verified decision tree to a mathematical
model of one possible solution. The gap branch only requires the usual
next-prime factorization, without any primality oracle. -/
structure Model (Inv : List Nat → Nat → Nat → Nat → Prop) : Prop where
  over : ∀ {rs n d l}, Inv rs n d l → 2*d ≤ n → False
  tail : ∀ {rs n d l}, Inv rs n d l → tailOK rs n d l = true → False
  step : ∀ {rs n d l}, Inv rs n d l →
    Inv (takeRoots rs l) (n*(l+1)) (d*l) (l+1) ∨ Inv rs n d (l+1)
  advance : ∀ {rs n d l h}, Inv rs n d l → l ≤ h →
    Inv rs n d h ∨ ∃ y b j d0, y.Prime ∧ y ≠ z ∧ l ≤ y ∧ y < h ∧
      d0 ∈ subproducts rs ∧ 0 < d0 ∧ 0 < b ∧ y+1 = 2^b*z^j*d0

theorem check_sound {Inv : List Nat → Nat → Nat → Nat → Prop} (m : Model Inv)
    (c : Cert) : ∀ {rs n d l}, Inv rs n d l → check c rs n d l = true → False := by
  induction c with
  | over =>
    intro rs n d l inv ok
    exact m.over inv (of_decide_eq_true ok)
  | tail =>
    intro rs n d l inv ok
    exact m.tail inv ok
  | advance h ws rest ih =>
    intro rs n d l inv ok
    simp only [check, Bool.and_eq_true] at ok
    obtain ⟨hg, hrest⟩ := ok
    have hh : l ≤ h := by
      have hcopy := hg
      simp only [gap, Bool.and_eq_true, decide_eq_true_eq] at hcopy
      exact hcopy.1.1
    rcases m.advance inv hh with ih2 | ⟨y,b,j,d0,hp,hy,hlo,hhi,hd,hdpos,hb,eqn⟩
    · exact ih ih2 hrest
    · exact gap_sound hg hp hy hlo hhi hd hdpos hb eqn
  | choose yes no iy ino =>
    intro rs n d l inv ok
    simp only [check, Bool.and_eq_true] at ok
    obtain ⟨a,b⟩ := ok
    rcases m.step inv with inc | exc
    · exact iy inc a
    · exact ino exc b

end Phantom167

namespace OMA.W95.SimplePart

def primesBelow (C : OMA.W95.SimplePart 167772161) (l : ℕ) : Finset ℕ :=
  C.primes.filter (· < l)

structure State (C : OMA.W95.SimplePart 167772161) (rs : List ℕ) (n d l : ℕ) : Prop where
  nodup : rs.Nodup
  rootset : rs.toFinset = roots (primesBelow C l)
  num : n = ∏ p ∈ primesBelow C l, (p+1)
  den : d = ∏ p ∈ primesBelow C l, p
end OMA.W95.SimplePart

namespace OMA.W95.SimplePart

theorem state_start (C : OMA.W95.SimplePart 167772161) : State C [] 1 1 3 := by
  have he : primesBelow C 3 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hs, hl⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpp,hne⟩ := C.elementary p hs
    have := hpp.two_le
    omega
  constructor <;> simp [he,roots]

theorem state_over {C : OMA.W95.SimplePart 167772161} {rs : List ℕ} {n d l : ℕ}
    (s : State C rs n d l) (h : 2*d ≤ n) : False := by
  have hw := C.window.2
  let P := primesBelow C l
  let T := C.primes \ P
  have hP : P ⊆ C.primes := Finset.filter_subset _ _
  have hd : (∏ q ∈ T, q) * d = ∏ q ∈ C.primes, q := by
    rw [s.den]
    exact Finset.prod_sdiff hP
  have hn : (∏ q ∈ T, (q+1)) * n = ∏ q ∈ C.primes, (q+1) := by
    rw [s.num]
    exact Finset.prod_sdiff hP
  have hT : (∏ q ∈ T, q) ≤ ∏ q ∈ T, (q+1) :=
    Finset.prod_le_prod' fun q _ => Nat.le_succ q
  have hb : 2 * (∏ q ∈ C.primes, q) ≤ ∏ q ∈ C.primes, (q+1) := by
    rw [← hd, ← hn]
    calc
      2 * ((∏ q ∈ T, q) * d) = (∏ q ∈ T, q) * (2*d) := by ring
      _ ≤ _ := Nat.mul_le_mul hT h
  omega

theorem prefix_stable {C : OMA.W95.SimplePart 167772161} {l h : ℕ}
    (hlh : l ≤ h) (hgap : ∀ q ∈ C.primes, l ≤ q → q < h → False) :
    primesBelow C l = primesBelow C h := by
  ext q
  simp only [primesBelow, Finset.mem_filter]
  constructor
  · rintro ⟨hq, hlt⟩
    exact ⟨hq, by omega⟩
  · rintro ⟨hq, hlt⟩
    refine ⟨hq, ?_⟩
    by_contra! hge
    exact hgap q hq hge hlt

theorem state_stable {C : OMA.W95.SimplePart 167772161} {rs n d l h}
    (s : State C rs n d l) (heq : primesBelow C l = primesBelow C h) : State C rs n d h :=
  ⟨s.nodup, heq ▸ s.rootset, heq ▸ s.num, heq ▸ s.den⟩

theorem state_step {C : OMA.W95.SimplePart 167772161} {rs n d l}
    (s : State C rs n d l) :
    State C (Phantom167.takeRoots rs l) (n*(l+1)) (d*l) (l+1) ∨ State C rs n d (l+1) := by
  by_cases hl : l ∈ C.primes
  · left
    have fresh : l ∉ primesBelow C l := by simp [primesBelow]
    have next : primesBelow C (l+1) = insert l (primesBelow C l) := by
      ext q
      simp only [primesBelow, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hq, hn⟩
        by_cases he : q = l
        · exact Or.inl he
        · exact Or.inr ⟨hq, by omega⟩
      · rintro (rfl | ⟨hq,hle⟩)
        · exact ⟨hl,by omega⟩
        · exact ⟨hq,by omega⟩
    have spec : ∀ q, q ∈ primesBelow C l ↔ q ∈ C.primes ∧ q < l :=
      fun _ => Finset.mem_filter
    have noRoot : l ∉ rs := by
      intro hr
      have hm : l ∈ rs.toFinset := List.mem_toFinset.mpr hr
      rw [s.rootset] at hm
      exact fresh (Finset.mem_filter.mp hm).1
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply List.nodup_append_comm.mpr
      simp [List.nodup_cons,noRoot,s.nodup.filter]
    · rw [next, C.roots_insert hl (primesBelow C l) spec, C.children_eq_roots hl (primesBelow C l) spec]
      ext q
      simp only [Phantom167.takeRoots, List.mem_toFinset, List.mem_append, List.mem_filter,
        decide_eq_true_eq, List.mem_singleton, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_filter]
      have hm : q ∈ rs ↔ q ∈ roots (primesBelow C l) := by
        rw [← s.rootset, List.mem_toFinset]
      rw [hm]
      have hdv : (l+1) % q ≠ 0 ↔ ¬q ∣ l+1 := not_congr Nat.dvd_iff_mod_eq_zero.symm
      rw [hdv]
      tauto
    · rw [next, Finset.prod_insert fresh, s.num, Nat.mul_comm]
    · rw [next, Finset.prod_insert fresh, s.den, Nat.mul_comm]
  · right
    apply state_stable s
    apply prefix_stable (by omega)
    intro q hq hlo hhi
    exact hl ((show q = l by omega) ▸ hq)

theorem prod_mem_subproducts (rs : List ℕ) (D : Finset ℕ) (hD : D ⊆ rs.toFinset) :
    (∏ q ∈ D, q) ∈ Phantom167.subproducts rs := by
  induction rs generalizing D with
  | nil =>
    have : D = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun q h => by simpa using hD h)
    simp [this,Phantom167.subproducts]
  | cons r rest ih =>
    by_cases hr : r ∈ D
    · have hsub : D.erase r ⊆ rest.toFinset := by
        intro q hq
        have hrst := hD (Finset.mem_of_mem_erase hq)
        simp only [List.toFinset_cons, Finset.mem_insert] at hrst
        exact hrst.resolve_left (Finset.ne_of_mem_erase hq)
      rw [← Finset.mul_prod_erase D (fun q => q) hr]
      exact List.mem_append_right _ (List.mem_map_of_mem (ih _ hsub))
    · have hsub : D ⊆ rest.toFinset := by
        intro q hq
        have hrst := hD hq
        simp only [List.toFinset_cons, Finset.mem_insert] at hrst
        exact hrst.resolve_left (fun he => hr (he ▸ hq))
      exact List.mem_append_left _ (ih _ hsub)

theorem state_advance {C : OMA.W95.SimplePart 167772161} {rs n d l h}
    (s : State C rs n d l) (hlh : l ≤ h) :
    State C rs n d h ∨ ∃ y b j d0, y.Prime ∧ y ≠ Phantom167.z ∧ l ≤ y ∧ y < h ∧
      d0 ∈ Phantom167.subproducts rs ∧ 0 < d0 ∧ 0 < b ∧ y+1 = 2^b*Phantom167.z^j*d0 := by
  classical
  by_cases hp : ∃ y, y ∈ C.primes ∧ l ≤ y ∧ y < h
  · right
    let y := Nat.find hp
    obtain ⟨hy, hlo, hhi⟩ := Nat.find_spec hp
    have same : primesBelow C l = primesBelow C y := by
      apply prefix_stable hlo
      intro q hq lo hi
      exact (Nat.find_min hp hi) ⟨hq,lo,hi.trans hhi⟩
    have children_sub : children 167772161 y ⊆ rs.toFinset := by
      rw [s.rootset, same, C.children_eq_roots hy (primesBelow C y) (fun _ => Finset.mem_filter)]
      exact Finset.filter_subset _ _
    obtain ⟨bpos, eqn⟩ := C.factor_children (by decide) hy
    refine ⟨y,_,_,_,(C.elementary y hy).1,fun eq => C.disjoint (Eq.mp (congrArg (fun t : ℕ => t ∈ C.primes) eq) hy),hlo,hhi,
      prod_mem_subproducts rs _ children_sub,?_,bpos,eqn⟩
    exact Nat.pos_of_ne_zero <| Finset.prod_ne_zero_iff.mpr fun q hq =>
      (C.elementary q (C.child_spec hy hq).1).1.ne_zero
  · left
    exact state_stable s (prefix_stable hlh (fun q hq lo hi => hp ⟨q,hq,lo,hi⟩))

end OMA.W95.SimplePart

open Finset

namespace Phantom167772161

private def h (p : ℕ) : ℚ := (p+1:ℚ)/(p-1:ℚ)
private def g (p : ℕ) : ℚ := (p:ℚ)/(p-1:ℚ)

private theorem h_pos {x : ℕ} (hx : 1 < x) : 0 < h x := by
  have hx' : (1 : ℚ) < x := by exact_mod_cast hx
  exact div_pos (by linarith) (by linarith)

private theorem g_one {x : ℕ} (hx : 1 < x) : 1 ≤ g x := by
  have hx' : (1 : ℚ) < x := by exact_mod_cast hx
  apply (le_div_iff₀ (by linarith : 0 < (x:ℚ)-1)).2
  linarith

/-- Every internal vertex charges one distinct child. The prime growth
condition gives a rational upper bound for all the remaining vertices. -/
theorem forest_ratio_bound (vertices internal : Finset ℕ)
    (sub : internal ⊆ vertices) (child : ℕ → ℕ)
    (mem : ∀ x ∈ internal, child x ∈ vertices)
    (unique : Set.InjOn child (↑internal : Set ℕ))
    (large : ∀ x ∈ vertices, 1 < x)
    (grow : ∀ x ∈ internal, 2 * child x ≤ x+1) :
    ∏ x ∈ vertices, (1+1/(x:ℚ)) ≤
      ∏ x ∈ vertices \ internal, ((x+1:ℚ)/(x-1:ℚ)) := by
  classical
  change _ ≤ ∏ x ∈ vertices \ internal, h x
  have split : ∀ x ∈ vertices, (1+1/(x:ℚ)) = h x / g x := by
    intro x hx
    have hx' : (1 : ℚ) < x := by exact_mod_cast large x hx
    have ha : (x:ℚ) ≠ 0 := by linarith
    have hb : (x:ℚ)-1 ≠ 0 := by linarith
    dsimp [h, g]
    field_simp
  have step (x : ℕ) (hx : x ∈ internal) : h x ≤ g (child x) := by
    have hx' : (1:ℚ) < x := by exact_mod_cast large x (sub hx)
    have hy' : (1:ℚ) < child x := by exact_mod_cast large _ (mem _ hx)
    have rel : (2:ℚ)*child x ≤ (x:ℚ)+1 := by exact_mod_cast grow _ hx
    apply (div_le_div_iff₀ (by linarith : 0 < (x:ℚ)-1)
      (by linarith : 0 < (child x:ℚ)-1)).2
    nlinarith
  have img : internal.image child ⊆ vertices := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem _ hx
  have charge : ∏ x ∈ internal, h x ≤ ∏ x ∈ vertices, g x := by
    calc
      _ ≤ ∏ x ∈ internal, g (child x) :=
        prod_le_prod (fun x hx => (h_pos (large x (sub hx))).le) step
      _ = ∏ y ∈ internal.image child, g y := (prod_image unique).symm
      _ ≤ _ := prod_le_prod_of_subset_of_one_le img
        (fun x hx => le_trans (by decide) (g_one (large x (img hx))))
        (fun x hx _ => g_one (large x hx))
  rw [prod_congr rfl split, prod_div_distrib,
    div_le_iff₀ (prod_pos fun x hx => lt_of_lt_of_le (by decide) (g_one (large x hx)))]
  calc
    _ = (∏ x ∈ vertices \ internal, h x) * ∏ x ∈ internal, h x :=
      (prod_sdiff sub).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left charge
      (prod_nonneg fun x hx => (h_pos (large x (mem_sdiff.mp hx).1)).le)

end Phantom167772161

open scoped BigOperators

namespace Phantom167772161

/-- The denominator of the product of the bottom weights is bounded below by
one minus the sum of their individual losses. -/
theorem product_losses {ι : Type*} (s : Finset ι) (u : ι → ℚ)
    (hu : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1) :
    1 - ∑ i ∈ s, u i ≤ ∏ i ∈ s, (1 - u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h₁ := hu a (Finset.mem_insert_self a s)
    have h₂ := fun i (hi : i ∈ s) => hu i (Finset.mem_insert_of_mem hi)
    have hs : 0 ≤ ∑ i ∈ s, u i := Finset.sum_nonneg fun i hi => (h₂ i hi).1
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    calc
      _ ≤ (1 - u a) * (1 - ∑ i ∈ s, u i) := by
        nlinarith [mul_nonneg h₁.1 hs]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih h₂) (sub_nonneg.mpr h₁.2)

/-- One ordinary bottom uses a distinct prefix root and loses at most 2/M. -/
theorem ordinary_loss {M q : ℚ} (hM : 0 < M) (hq : M < q) :
    2 / (q+1) ≤ 2/M := by
  apply (div_le_div_iff₀ (by linarith) hM).2
  linarith

end Phantom167772161

open Finset

namespace Phantom167772161

/-- The finite identity needed to bound a row of phantom bottoms. -/
theorem geom_prefix (r : ℚ) (n : ℕ) :
    (1-r) * ∑ j ∈ range n, r^j = 1-r^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- Arbitrary, possibly sparse finite sets of exponents satisfy the same
geometric-series bound. This formulation does not use an infinite series. -/
theorem geom_subset (s : Finset ℕ) {r : ℚ} (hr : 0 ≤ r) (hr1 : r < 1) :
    (1-r) * ∑ j ∈ s, r^j ≤ 1 := by
  let n := s.sup id + 1
  have hsub : s ⊆ range n := by
    intro j hj
    have h : j ≤ s.sup id := Finset.le_sup (f := id) hj
    exact mem_range.mpr (Nat.lt_succ_of_le h)
  have hsum : ∑ j ∈ s, r^j ≤ ∑ j ∈ range n, r^j :=
    sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => pow_nonneg hr j)
  calc
    _ ≤ (1-r) * ∑ j ∈ range n, r^j :=
      mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hr1.le)
    _ = 1 - r^n := geom_prefix r n
    _ ≤ 1 := sub_le_self _ (pow_nonneg hr n)

/-- Charge finite, distinctly indexed losses to one geometric progression. -/
theorem geometric_charge {ι : Type*} (s : Finset ι) (index : ι → ℕ)
    (inj : Set.InjOn index (↑s : Set ι)) (loss : ι → ℚ) {c r : ℚ}
    (hc : 0 ≤ c) (hr : 0 ≤ r) (hr1 : r < 1)
    (bound : ∀ x ∈ s, loss x ≤ c * r^(index x)) :
    (1-r) * ∑ x ∈ s, loss x ≤ c := by
  classical
  have hs : ∑ x ∈ s, loss x ≤ c * ∑ j ∈ s.image index, r^j := by
    rw [sum_image inj, mul_sum]
    exact sum_le_sum bound
  calc
    _ ≤ (1-r) * (c * ∑ j ∈ s.image index, r^j) :=
      mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hr1.le)
    _ = c * ((1-r) * ∑ j ∈ s.image index, r^j) := by ring
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left (geom_subset _ hr hr1) hc
    _ = c := mul_one _

end Phantom167772161

open Finset

namespace Phantom167772161

/-- For fixed odd part, a finite collection of bottom primes belongs to a
dyadic progression. Its total loss is at most twice the first loss. -/
theorem dyadic_row (s : Finset ℕ) (exp : ℕ → ℕ) {M c : ℚ} (hM : 0 < M)
    (hc : 0 < c) (above : ∀ x ∈ s, M ≤ (x:ℚ)+1)
    (shape : ∀ x ∈ s, (x:ℚ)+1 = c * 2^(exp x)) :
    ∑ x ∈ s, 2/((x:ℚ)+1) ≤ 4/M := by
  classical
  by_cases ne : s.Nonempty
  · let exps := s.image exp
    have he : exps.Nonempty := ne.image exp
    let b := exps.min' he
    have ble (x : ℕ) (hx : x ∈ s) : b ≤ exp x :=
      exps.min'_le _ (mem_image_of_mem _ hx)
    have hmem : b ∈ exps := exps.min'_mem he
    obtain ⟨x₀,hx₀,hb⟩ := mem_image.mp hmem
    have hbase : M ≤ c * 2^b := by
      simpa [shape _ hx₀, hb] using above x₀ hx₀
    have hexp : Set.InjOn (fun x => exp x-b) (↑s : Set ℕ) := by
      intro x hx y hy hxy
      have hb₁ := ble x hx
      have hb₂ := ble y hy
      have ee : exp x = exp y := by
        change exp x - b = exp y - b at hxy
        omega
      have h : (x:ℚ)+1 = (y:ℚ)+1 := by rw [shape x hx,shape y hy,ee]
      exact_mod_cast (add_right_cancel h : (x:ℚ) = y)
    have major (x : ℕ) (hx : x ∈ s) :
        2/((x:ℚ)+1) ≤ (2/(c*2^b))*(1/2:ℚ)^(exp x-b) := by
      apply le_of_eq
      have eqp : (2:ℚ)^(exp x) = 2^b * 2^(exp x-b) := by
        rw [← pow_add, Nat.add_sub_of_le (ble x hx)]
      rw [shape x hx, eqp, div_pow, one_pow]
      ring
    have hc2 : 0 < c*2^b := mul_pos hc (pow_pos (by decide) _)
    have bound := geometric_charge s (fun x => exp x-b) hexp
      (fun x => 2/((x:ℚ)+1)) (le_of_lt (div_pos (by decide) hc2))
      (r := (1/2:ℚ)) (by norm_num) (by norm_num) major
    have hdiv : 2/(c*2^b) ≤ 2/M := (div_le_div_iff₀ hc2 hM).2 (by linarith)
    have h4 : (4:ℚ)/M = 2*(2/M) := by ring
    rw [h4]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne, sum_empty]
    exact div_nonneg (by decide) hM.le

end Phantom167772161

open Finset

namespace Phantom167772161

/-- Bound a finite set of distinctly labelled geometric losses by the rectangle
of all its row and column labels. -/
theorem geom_rectangle {ι : Type*} (s : Finset ι) (i j : ι → ℕ)
    (inj : Set.InjOn (fun x => (i x,j x)) (s : Set ι))
    {r t : ℚ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    ∑ x ∈ s, r^(i x)*t^(j x) ≤
    (∑ b ∈ s.image i, r^b)*(∑ c ∈ s.image j, t^c) := by
  classical
  let ij := fun x => (i x,j x)
  have hs : s.image ij ⊆ (s.image i) ×ˢ (s.image j) := by
    intro p hp
    rcases mem_image.mp hp with ⟨x,hx,rfl⟩
    exact mem_product.mpr ⟨mem_image_of_mem i hx, mem_image_of_mem j hx⟩
  calc
    _ = ∑ p ∈ s.image ij, r^p.1*t^p.2 := (sum_image (f := fun p => r^p.1*t^p.2) inj).symm
    _ ≤ ∑ p ∈ (s.image i) ×ˢ (s.image j), r^p.1*t^p.2 :=
      sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => mul_nonneg (pow_nonneg hr _) (pow_nonneg ht _))
    _ = _ := by rw [sum_product (s.image i) (s.image j) (fun p => r^p.1*t^p.2), sum_mul_sum]

/-- Every pair in the high-exponent part has b ≥ 1, j ≥ 2. After shifting
both indices, summing over their enclosing rectangle bounds this stratum. -/
theorem phantom_high_weights {ι : Type*} (s : Finset ι) (b j : ι → ℕ)
    (inj : Set.InjOn (fun x => (b x,j x)) (s : Set ι))
    (hb : ∀ x ∈ s, 1 ≤ b x) (hj : ∀ x ∈ s, 2 ≤ j x)
    (z : ℚ) (hz : 2 ≤ z) :
    (∑ x ∈ s, 2 / ((2:ℚ)^(b x)*z^(j x))) ≤ 2/(z*(z-1)) := by
  classical
  let B := fun x => b x - 1
  let J := fun x => j x - 2
  let R := (1/2:ℚ)
  let T := 1/z
  have hzpos : 0 < z := by linarith
  have ht : 0 ≤ T := one_div_nonneg.mpr hzpos.le
  have ht1 : T < 1 := (div_lt_iff₀ hzpos).2 (by linarith)
  have hbi : Set.InjOn (fun x => (B x,J x)) (s : Set ι) := by
    intro x hx y hy eq
    apply inj hx hy
    have e1 := congrArg Prod.fst eq
    have e2 := congrArg Prod.snd eq
    dsimp [B,J] at e1 e2
    have h1 := hb x hx; have h2 := hb y hy
    have h3 := hj x hx; have h4 := hj y hy
    exact Prod.ext (by change b x = b y; omega) (by change j x = j y; omega)
  let X := ∑ h ∈ s.image B, R^h
  let Y := ∑ h ∈ s.image J, T^h
  have hx : X ≤ 2 := by
    have h := geom_subset (s.image B) (r:=R) (by norm_num [R]) (by norm_num [R])
    dsimp [X,R] at *
    linarith
  have hy0 : 0 ≤ Y := sum_nonneg (fun _ _ => pow_nonneg ht _)
  have hy : Y ≤ z/(z-1) := by
    have h := geom_subset (s.image J) ht ht1
    change (1-1/z)*Y ≤ 1 at h
    apply (le_div_iff₀ (by linarith : 0 < z-1)).mpr
    have h' := mul_le_mul_of_nonneg_left h hzpos.le
    have e : z*(1-1/z) = z-1 := by field_simp [hzpos.ne']
    calc
      Y*(z-1) = z*((1-1/z)*Y) := by rw [←mul_assoc,e]; ring
      _ ≤ _ := by simpa using h'
  have hrect := geom_rectangle s B J hbi (r:=R) (t:=T) (by norm_num [R]) ht
  change _ ≤ X*Y at hrect
  have hbound : (∑ x ∈ s, R^(B x) * T^(J x)) ≤ 2*(z/(z-1)) :=
    hrect.trans ((mul_le_mul_of_nonneg_right hx hy0).trans (mul_le_mul_of_nonneg_left hy (by norm_num)))
  have heq : ∀ x ∈ s, 2 / ((2:ℚ)^(b x)*z^(j x)) =
      (1/z^2) * (R^(B x)*T^(J x)) := by
    intro x hx
    have e1 : B x + 1 = b x := Nat.sub_add_cancel (hb _ hx)
    have e2 : J x + 2 = j x := Nat.sub_add_cancel (hj _ hx)
    conv_lhs => rw [←e1,←e2,pow_add,pow_add]
    dsimp only [R,T]
    rw [one_div_pow,one_div_pow]
    field_simp [hzpos.ne']
    <;> ring
  calc
    _ = (1/z^2) * (∑ x ∈ s, R^(B x)*T^(J x)) := by rw [mul_sum]; exact sum_congr rfl heq
    _ ≤ (1/z^2)*(2*(z/(z-1))) := mul_le_mul_of_nonneg_left hbound (one_div_nonneg.mpr (sq_nonneg _))
    _ = _ := by field_simp [hzpos.ne', (show 0 < z-1 by linarith).ne'] <;> ring

theorem phantom_high_weights_at_cutoff {z M : ℚ} (hz : 2 ≤ z)
    (hm : 0 < M) (hmz : 2*M ≤ z^2) :
    2/(z*(z-1)) ≤ 4/M := by
  have ha : 0 < z*(z-1) := by apply mul_pos <;> linarith
  apply (div_le_div_iff₀ ha hm).mpr
  nlinarith [sq_nonneg (z-1)]

end Phantom167772161

open Finset

namespace Phantom167772161

theorem phantom_all_weights (F : Finset ℕ) (b j : ℕ → ℕ) {M z : ℚ}
    (hM : 0 < M) (hz : 2 ≤ z) (hmz : 2*M ≤ z^2)
    (above : ∀ x ∈ F, M ≤ (x:ℚ)+1)
    (shape : ∀ x ∈ F, (x:ℚ)+1 = (2:ℚ)^(b x)*z^(j x))
    (hb : ∀ x ∈ F, 1 ≤ b x) :
    ∑ x ∈ F, 2/((x:ℚ)+1) ≤ 12/M := by
  classical
  let F0 := F.filter (fun x => j x = 0)
  let G := F.filter (fun x => j x ≠ 0)
  let F1 := G.filter (fun x => j x = 1)
  let H := G.filter (fun x => j x ≠ 1)
  let loss := fun (x : ℕ) => 2/((x:ℚ)+1)
  have hs0 : ∀ x ∈ F0, x ∈ F := fun _ hx => (mem_filter.mp hx).1
  have hs1 : ∀ x ∈ F1, x ∈ F := fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).1
  have hsh : ∀ x ∈ H, x ∈ F := fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).1
  have h0 : ∑ x ∈ F0, loss x ≤ 4/M :=
    dyadic_row F0 b hM (c:=1) (by decide) (fun _ hx => above _ (hs0 _ hx)) (by
      intro x hx
      rw [shape _ (hs0 _ hx), (mem_filter.mp hx).2]
      simp)
  have h1 : ∑ x ∈ F1, loss x ≤ 4/M :=
    dyadic_row F1 b hM (c:=z) (by linarith) (fun _ hx => above _ (hs1 _ hx)) (by
      intro x hx
      rw [shape _ (hs1 _ hx), (mem_filter.mp hx).2]
      simp [mul_comm])
  have hinj : Set.InjOn (fun x => (b x,j x)) (H : Set ℕ) := by
    intro x hx y hy heq
    have eb : b x = b y := congrArg Prod.fst heq
    have ej : j x = j y := congrArg Prod.snd heq
    have e : (x:ℚ)+1 = (y:ℚ)+1 := by rw [shape _ (hsh _ hx), shape _ (hsh _ hy), eb, ej]
    exact_mod_cast (add_right_cancel e : (x:ℚ) = y)
  have hj : ∀ x ∈ H, 2 ≤ j x := by
    intro x hx
    have h0 := (mem_filter.mp (mem_filter.mp hx).1).2
    have h1 := (mem_filter.mp hx).2
    change j x ≠ 0 at h0
    change j x ≠ 1 at h1
    omega
  have hh : ∑ x ∈ H, loss x ≤ 4/M := calc
    _ = ∑ x ∈ H, 2 / ((2:ℚ)^(b x)*z^(j x)) := sum_congr rfl (by
      intro x hx
      dsimp only [loss]
      rw [shape _ (hsh _ hx)])
    _ ≤ _ := (phantom_high_weights H b j hinj (fun x hx => hb x (hsh _ hx)) hj z hz).trans
      (phantom_high_weights_at_cutoff hz hM hmz)
  have hpart : (∑ x ∈ F0, loss x) + ∑ x ∈ G, loss x = ∑ x ∈ F, loss x :=
    sum_filter_add_sum_filter_not ..
  have hgpart : (∑ x ∈ F1, loss x) + ∑ x ∈ H, loss x = ∑ x ∈ G, loss x :=
    sum_filter_add_sum_filter_not ..
  change ∑ x ∈ F, loss x ≤ 12/M
  rw [←hpart, ←hgpart]
  have he : (12:ℚ)/M = 4/M+4/M+4/M := by ring
  linarith

end Phantom167772161

open Finset

namespace OMA.W95.SimplePart

def internals (z : ℕ) (X : Finset ℕ) : Finset ℕ :=
  X.filter fun x => ((children z x) ∩ X).Nonempty

def bottoms (z : ℕ) (X : Finset ℕ) : Finset ℕ := X \ internals z X

def charged (z : ℕ) (X : Finset ℕ) : Finset ℕ :=
  (bottoms z X).filter fun x => (children z x).Nonempty

private def pick (s : Finset ℕ) : ℕ := if h : s.Nonempty then s.min' h else 0

private theorem pick_mem {s : Finset ℕ} (hs : s.Nonempty) : pick s ∈ s := by
  simpa only [pick, dif_pos hs] using s.min'_mem hs

private theorem child_inj {z : ℕ} (C : OMA.W95.SimplePart z) {S : Finset ℕ}
    (sub : S ⊆ C.primes) (f : ℕ → ℕ) (choice : ∀ x ∈ S, f x ∈ children z x) :
    Set.InjOn f (↑S : Set ℕ) := by
  intro x hx y hy he
  have a := C.child_spec (sub hx) (choice x hx)
  have b := C.child_spec (sub hy) (choice y hy)
  have hq := C.elementary (f x) a.1
  have hqz : f x ≠ z := by
    intro eq
    exact C.disjoint (eq ▸ a.1)
  exact C.unique_parent hq.1 hq.2 hqz (sub hx) (sub hy) a.2.2.1 (he ▸ b.2.2.1)

theorem remainder_product {z : ℕ} (C : OMA.W95.SimplePart z) (X : Finset ℕ)
    (sub : X ⊆ C.primes) :
    ∏ x ∈ X, (1+1/(x:ℚ)) ≤ ∏ x ∈ bottoms z X, ((x+1:ℚ)/(x-1:ℚ)) := by
  let f := fun x => pick ((children z x) ∩ X)
  have hi : internals z X ⊆ X := filter_subset _ _
  have choice (x : ℕ) (hx : x ∈ internals z X) : f x ∈ children z x ∩ X :=
    pick_mem (mem_filter.mp hx).2
  apply Phantom167772161.forest_ratio_bound X (internals z X) hi f
  · exact fun x hx => (mem_inter.mp (choice x hx)).2
  · exact C.child_inj (hi.trans sub) f (fun x hx => (mem_inter.mp (choice x hx)).1)
  · exact fun x hx => (C.elementary _ (sub hx)).1.one_lt
  · intro x hx
    have a := C.child_spec (sub (hi hx)) (mem_inter.mp (choice x hx)).1
    have q := C.elementary (f x) a.1
    have p := C.elementary x (sub (hi hx))
    exact OMA.W95.two_mul_le q.1 q.2 p.1 p.2 a.2.2.1

/-- Each bottom with a simple child occupies a different root of the prefix. -/
theorem charged_card {z : ℕ} (C : OMA.W95.SimplePart z) (P : Finset ℕ)
    (hp : P ⊆ C.primes) : (charged z (C.primes \ P)).card ≤ (roots P).card := by
  let X := C.primes \ P
  let S := charged z X
  have parts (x : ℕ) (hx : x ∈ S) : x ∈ X ∧ x ∉ internals z X ∧ (children z x).Nonempty := by
    obtain ⟨hb, hn⟩ := mem_filter.mp hx
    exact ⟨(mem_sdiff.mp hb).1,(mem_sdiff.mp hb).2,hn⟩
  have ss : S ⊆ C.primes := fun x hx => (mem_sdiff.mp (parts _ hx).1).1
  let f := fun x => pick (children z x)
  have choice (x : ℕ) (hx : x ∈ S) : f x ∈ children z x := pick_mem (parts _ hx).2.2
  apply card_le_card_of_injOn f _ (C.child_inj ss f choice)
  intro x hx
  have hx' := parts x hx
  have a := C.child_spec (ss hx) (choice x hx)
  have hfP : f x ∈ P := by
    by_contra h
    exact hx'.2.1 (mem_filter.mpr ⟨hx'.1, ⟨f x, mem_inter.mpr ⟨choice x hx,
      mem_sdiff.mpr ⟨a.1,h⟩⟩⟩⟩)
  apply mem_filter.mpr
  refine ⟨hfP, ?_⟩
  intro t ht hd
  have q := C.elementary (f x) a.1
  have qz : f x ≠ z := by
    intro e
    exact C.disjoint (by simpa only [← e] using a.1)
  have xt := C.unique_parent q.1 q.2 qz (ss hx) (hp ht) a.2.2.1 hd
  exact (mem_sdiff.mp hx'.1).2 (xt ▸ ht)

theorem phantom_shape {z : ℕ} (C : OMA.W95.SimplePart z) (hz : z ≠ 2)
    {X : Finset ℕ} (sub : X ⊆ C.primes) {x : ℕ}
    (hx : x ∈ bottoms z X \ charged z X) :
    1 ≤ (x+1).factorization 2 ∧
    x+1 = 2^(x+1).factorization 2 * z^(x+1).factorization z := by
  obtain ⟨hb,hu⟩ := mem_sdiff.mp hx
  have hempty : children z x = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    intro hy
    exact hu (mem_filter.mpr ⟨hb, hy⟩)
  simpa [hempty] using C.factor_children hz (sub (mem_sdiff.mp hb).1)

end OMA.W95.SimplePart

open Finset

namespace OMA.W95.SimplePart

theorem remainder_of_phantom_bound (C : OMA.W95.SimplePart 167772161) (P : Finset ℕ)
    (hp : P ⊆ C.primes) (M : ℚ) (hm : 0 < M)
    (above : ∀x ∈ C.primes \ P, M < (x:ℚ))
    (hk : 2*((roots P).card:ℚ)+12 < M)
    (hphantom : ∑ x ∈ bottoms 167772161 (C.primes \ P) \ charged 167772161 (C.primes \ P),
      2/((x:ℚ)+1) ≤ 12/M) :
    ∏ x ∈ C.primes \ P, (1+1/(x:ℚ)) ≤ M/(M-(2*((roots P).card:ℚ)+12)) := by
  let X := C.primes \ P
  let B := bottoms 167772161 X
  let A := charged 167772161 X
  let K : ℚ := 2*((roots P).card:ℚ)+12
  let loss := fun (x : ℕ) => 2/((x:ℚ)+1)
  have ab : A ⊆ B := filter_subset _ _
  have bx : B ⊆ X := sdiff_subset
  have xs : X ⊆ C.primes := sdiff_subset
  have xgt (x : ℕ) (hx : x ∈ B) : (1:ℚ) < x := by
    exact_mod_cast (C.elementary x (xs (bx hx))).1.one_lt
  have hcard : (A.card:ℚ) ≤ (roots P).card := by exact_mod_cast C.charged_card P hp
  have a_sum : ∑ x ∈ A, loss x ≤ 2*((roots P).card:ℚ)/M := by
    calc
      _ ≤ ∑ _x ∈ A, 2/M := sum_le_sum fun x hx =>
        Phantom167772161.ordinary_loss hm (above x (bx (ab hx)))
      _ = (A.card:ℚ)*(2/M) := by simp
      _ ≤ (roots P).card*(2/M) := mul_le_mul_of_nonneg_right hcard (div_nonneg (by decide) hm.le)
      _ = _ := by ring
  have bound : ∑ x ∈ B, loss x ≤ K/M := by
    have hsplit := sum_sdiff (f := loss) ab
    change ∑ x ∈ B \ A, loss x ≤ 12/M at hphantom
    rw [←hsplit]
    calc
      _ ≤ 12/M + 2*((roots P).card:ℚ)/M := add_le_add hphantom a_sum
      _ = _ := by dsimp [K]; ring
  have hu (x : ℕ) (hx : x ∈ B) : 0 ≤ loss x ∧ loss x ≤ 1 := by
    have hx' := xgt x hx
    have hpos : 0 < (x:ℚ)+1 := by linarith
    exact ⟨div_nonneg (by decide) hpos.le, (div_le_iff₀ hpos).mpr (by linarith)⟩
  have lower : 1-K/M ≤ ∏ x ∈ B, (1-loss x) :=
    (sub_le_sub_left bound 1).trans (Phantom167772161.product_losses B loss hu)
  have hsafe : 0 < 1-K/M := sub_pos.mpr ((div_lt_iff₀ hm).mpr (by simpa using hk))
  have convert (x : ℕ) (hx : x ∈ B) : ((x+1:ℚ)/(x-1:ℚ)) = (1-loss x)⁻¹ := by
    have hx' := xgt x hx
    have h1 : (x:ℚ)-1 ≠ 0 := by linarith
    have h2 : (x:ℚ)+1 ≠ 0 := by linarith
    dsimp only [loss]
    have eqn : 1-(2:ℚ)/((x:ℚ)+1) = ((x:ℚ)-1)/((x:ℚ)+1) := by
      field_simp
      <;> ring
    rw [eqn, inv_div]
  calc
    _ ≤ ∏ x ∈ B, ((x+1:ℚ)/(x-1:ℚ)) := C.remainder_product X xs
    _ = (∏ x ∈ B, (1-loss x))⁻¹ := by rw [prod_congr rfl convert, prod_inv_distrib]
    _ ≤ (1-K/M)⁻¹ := inv_anti₀ hsafe lower
    _ = M/(M-K) := by
      have eqn : 1-K/M = (M-K)/M := by rw [sub_div,div_self hm.ne']
      rw [eqn,inv_div]

/-- Uniform bound for every continuation of the current prime prefix. -/
theorem remainder_bound (C : OMA.W95.SimplePart 167772161) (P : Finset ℕ)
    (hp : P ⊆ C.primes) (M : ℚ) (hm : 0 < M) (hz : 2*M ≤ (167772161:ℚ)^2)
    (above : ∀x ∈ C.primes \ P, M < (x:ℚ)) (hk : 2*((roots P).card:ℚ)+12 < M) :
    ∏ x ∈ C.primes \ P, (1+1/(x:ℚ)) ≤ M/(M-(2*((roots P).card:ℚ)+12)) := by
  apply C.remainder_of_phantom_bound P hp M hm above hk
  let X := C.primes \ P
  let F := bottoms 167772161 X \ charged 167772161 X
  have fx : F ⊆ X := fun x h => (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have shape (x : ℕ) (hx : x ∈ F) := C.phantom_shape (by decide) (X := X)
    (show X ⊆ C.primes from sdiff_subset) hx
  apply Phantom167772161.phantom_all_weights F
    (fun x => (x+1).factorization 2) (fun x => (x+1).factorization 167772161)
    hm (by norm_num : (2:ℚ) ≤ 167772161) hz
  · intro x hx
    have := above x (fx hx)
    linarith
  · intro x hx
    exact_mod_cast (shape x hx).2
  · exact fun x hx => (shape x hx).1

end OMA.W95.SimplePart

namespace OMA.W95.SimplePart

private theorem ratio_mul_den (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) :
    (∏ p ∈ S, (1 + 1 / (p : ℚ))) * ((∏ p ∈ S, p : ℕ) : ℚ) =
    ((∏ p ∈ S, (p+1) : ℕ) : ℚ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h := ih (fun p hp => hS p (Finset.mem_insert_of_mem hp))
    have hA := hS a (Finset.mem_insert_self a s)
    have h0 : (a : ℚ) ≠ 0 := by exact_mod_cast hA.ne'
    have h1 : (1+1/(a:ℚ)) * a = a + 1 := by field_simp
    simp only [Finset.prod_insert ha, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc
      _ = ((1 + 1/(a:ℚ)) * a) * ((∏ p ∈ s, (1 + 1/(p:ℚ))) * ((∏ p ∈ s, p : ℕ) : ℚ)) := by ring
      _ = _ := by rw [h1, h]

/-- Consumes the forest bound in the exact units used by the finite checker's tail nodes. -/
theorem state_tail {C : OMA.W95.SimplePart 167772161}
    (remainder : ∀ (P : Finset ℕ), P ⊆ C.primes → ∀ M : ℚ, 0 < M →
      2*M ≤ (167772161:ℚ)^2 → (∀ x ∈ C.primes \ P, M < (x:ℚ)) →
      2*((roots P).card:ℚ)+12 < M →
      (∏ x ∈ C.primes \ P, (1 + 1/(x:ℚ))) ≤ M/(M-(2*((roots P).card:ℚ)+12)))
    {rs : List ℕ} {n d l : ℕ} (s : State C rs n d l)
    (ok : Phantom167.tailOK rs n d l = true) : False := by
  let P := primesBelow C l
  let X := C.primes \ P
  let M := l - 1
  let k := 2 * rs.length + 12
  have ok' : k < M ∧ 2*M ≤ 167772161^2 ∧
      n*M*1000000000000 < d*(M-k)*1999999999999 := by
    exact of_decide_eq_true ok
  have hroots : (roots P).card = rs.length := by
    rw [← s.rootset]
    exact List.toFinset_card_of_nodup s.nodup
  have kq : 2 * ((roots P).card : ℚ)+12 = (k:ℚ) := by rw [hroots]; norm_cast
  have hm : 0 < M := by omega
  have hx : ∀ x ∈ X, (M:ℚ) < (x:ℚ) := by
    intro x hx
    obtain ⟨hs, hh⟩ := Finset.mem_sdiff.mp hx
    have hxl : l ≤ x := by
      by_contra! h
      exact hh (Finset.mem_filter.mpr ⟨hs,h⟩)
    have : M < x := by dsimp [M] at *; omega
    exact_mod_cast this
  have hP : P ⊆ C.primes := Finset.filter_subset _ _
  have hR := remainder P hP (M:ℚ) (by exact_mod_cast hm)
    (by exact_mod_cast ok'.2.1) hx (by rw [kq]; exact_mod_cast ok'.1)
  rw [kq] at hR
  have hdiff : 0 < (M:ℚ) - (k:ℚ) := sub_pos.mpr (by exact_mod_cast ok'.1)
  have hR' := (le_div_iff₀ hdiff).mp hR
  let N := ∏ p ∈ X, (p+1)
  let D := ∏ p ∈ X, p
  have hXp : ∀ p ∈ X, 0 < p := by
    intro p hp
    exact (C.elementary p (Finset.mem_sdiff.mp hp).1).1.pos
  have hD : 0 < D := Finset.prod_pos hXp
  have hDq : 0 < (D : ℚ) := by exact_mod_cast hD
  have htrans : (N:ℚ) * ((M:ℚ)-(k:ℚ)) ≤ (D:ℚ)*M := by
    have he : (∏ p ∈ X, (1+1/(p:ℚ))) * (D:ℚ) = (N:ℚ) := ratio_mul_den X hXp
    change (∏ p ∈ X, (1+1/(p:ℚ))) * ((M:ℚ) - (k:ℚ)) ≤ (M:ℚ) at hR'
    rw [← he]
    calc
      _ = ((∏ p ∈ X, (1+1/(p:ℚ))) * ((M:ℚ) - (k:ℚ))) * D := by ring
      _ ≤ _ := by simpa [mul_comm] using mul_le_mul_of_nonneg_right hR' hDq.le
  have hdiffNat : (N * (M-k) : ℕ) ≤ D*M := by
    exact_mod_cast (show (N:ℚ) * ((M-k:ℕ):ℚ) ≤ (D:ℚ)*M from by rwa [Nat.cast_sub ok'.1.le])
  have hden : D*d = ∏ p ∈ C.primes, p := by rw [s.den]; exact Finset.prod_sdiff hP
  have hnum : N*n = ∏ p ∈ C.primes, (p+1) := by rw [s.num]; exact Finset.prod_sdiff hP
  have hw := C.window.1
  rw [← hden, ← hnum] at hw
  have a := Nat.mul_lt_mul_of_pos_right hw (Nat.sub_pos_of_lt ok'.1)
  have b := Nat.mul_le_mul_right (1000000000000*n) hdiffNat
  have c := Nat.mul_lt_mul_of_pos_right ok'.2.2 hD
  nlinarith only [a,b,c]

end OMA.W95.SimplePart

namespace OMA.W95.SimplePart

/-- The quantitative bound on the product over the as-yet-unseen simple primes. -/
abbrev RemainderPredicate (C : OMA.W95.SimplePart 167772161) : Prop :=
  ∀ P : Finset ℕ, P ⊆ C.primes → ∀ M : ℚ, 0 < M →
    2*M ≤ (167772161:ℚ)^2 → (∀ x ∈ C.primes \ P, M < (x:ℚ)) →
    2*((roots P).card:ℚ)+12 < M →
    (∏ x ∈ C.primes \ P, (1+1/(x:ℚ))) ≤ M/(M-(2*((roots P).card:ℚ)+12))

theorem complete_model (C : OMA.W95.SimplePart 167772161)
    (tailBound : RemainderPredicate C) : Phantom167.Model (State C) where
  over := state_over
  tail := state_tail tailBound
  step := state_step
  advance := state_advance

/-- For any root certificate accepted by the checker and proved remainder estimate,
the exact exceptional prime H3 follows. -/
theorem no_exceptional167
    (tailBound : ∀ C : OMA.W95.SimplePart 167772161, RemainderPredicate C)
    (cert : Phantom167.Cert) (verified : Phantom167.check cert [] 1 1 3 = true) :
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 167772161) →
      padicValNat 2 (padicValNat 2 n) = 23 → False := by
  intro n hn huniq ht
  obtain ⟨C, _, _⟩ := OMA.W95.exists_simplePart hn huniq ht
  exact Phantom167.check_sound (complete_model C (tailBound C)) cert (state_start C) verified

end OMA.W95.SimplePart

namespace Phantom167
def row5 : Cert := .over
theorem ok5 : check row5 [13, 19] 53760 25935 20 = true := by
  decide +kernel

def row6 : Cert := .over
theorem ok6 : check row6 [5, 13, 31] 86016 42315 32 = true := by
  decide +kernel

def row8 : Cert := .over
theorem ok8 : check row8 [79, 103] 22364160 11107005 104 = true := by
  decide +kernel

def row9 : Cert := .over
theorem ok9 : check row9 [13, 79, 127] 27525120 13695045 128 = true := by
  decide +kernel

def row10 : Cert := .over
theorem ok10 : check row10 [13, 157] 33976320 16930095 158 = true := by
  decide +kernel

def row14 : Cert := (.advance 32763 [3, 61, 181] .tail)
theorem ok14 : check row14 [631, 1663, 16381] 30349148931206676480 15183038293815042105 16382 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row13 : Cert := (.advance 16381 [3, 53] (.choose row14 (.advance 32765 [3, 61] .tail)))
theorem ok13 : check row13 [631, 1663, 8191] 1852591193456640 926868829364205 8192 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok14
  apply advance_checked (by decide +kernel)
  decide +kernel

def row12 : Cert := (.advance 8191 [3, 5, 7, 23] (.choose row13 (.advance 26609 [3, 53, 61] .tail)))
theorem ok12 : check row12 [631, 1663] 226146385920 113156980755 1664 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok13
  apply advance_checked (by decide +kernel)
  decide +kernel

def row16 : Cert := .tail
theorem ok16 : check row16 [13, 631, 16381] 18238671232696320 9129908775595335 16382 = true := by
  decide +kernel

def row15 : Cert := (.advance 16381 [3] (.choose row16 (.advance 16383 [] .tail)))
theorem ok15 : check row15 [13, 631, 8191] 1113336053760 557347462035 8192 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok16
  apply advance_checked (by decide +kernel)
  decide +kernel

def row11 : Cert := (.advance 1663 [3, 13] (.choose row12 (.advance 8191 [3, 5, 7, 23] (.choose row15 (.advance 20193 [3, 5, 61] .tail)))))
theorem ok11 : check row11 [13, 631] 135905280 68043885 632 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok12
  apply advance_checked (by decide +kernel)
  apply choose_checked ok15
  apply advance_checked (by decide +kernel)
  decide +kernel

def row18 : Cert := .tail
theorem ok18 : check row18 [79, 1663, 8191] 2931315179520 1468888794555 8192 = true := by
  decide +kernel

def row19 : Cert := .tail
theorem ok19 : check row19 [1663, 10111] 3618342174720 1813201636155 10112 = true := by
  decide +kernel

def row17 : Cert := (.advance 8191 [3, 5, 7, 23] (.choose row18 (.advance 10111 [] (.choose row19 (.advance 13305 [53] .tail)))))
theorem ok17 : check row17 [79, 1663] 357826560 179329605 1664 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok18
  apply advance_checked (by decide +kernel)
  apply choose_checked ok19
  apply advance_checked (by decide +kernel)
  decide +kernel

def row21 : Cert := .tail
theorem ok21 : check row21 [2053, 8191] 3618342174720 1813366623705 8192 = true := by
  decide +kernel

def row20 : Cert := (.advance 8191 [3, 5] (.choose row21 (.advance 8213 [3] .tail)))
theorem ok20 : check row20 [2053] 441692160 221385255 2054 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok21
  apply advance_checked (by decide +kernel)
  decide +kernel

def row22 : Cert := .tail
theorem ok22 : check row22 [13, 79, 8191] 1761607680 883276485 8192 = true := by
  decide +kernel

def row23 : Cert := .tail
theorem ok23 : check row23 [13, 10111] 2174484480 1090319685 10112 = true := by
  decide +kernel

def row7 : Cert := (.advance 103 [] (.choose row8 (.advance 127 [] (.choose row9 (.advance 157 [] (.choose row10 (.advance 631 [3, 5, 7] (.choose row11 (.advance 1663 [3] (.choose row17 (.advance 2053 [23] (.choose row20 (.advance 8191 [3, 5, 7] (.choose row22 (.advance 10111 [5] (.choose row23 (.advance 10113 [] .tail)))))))))))))))))
theorem ok7 : check row7 [13, 79] 215040 107835 80 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok8
  apply advance_checked (by decide +kernel)
  apply choose_checked ok9
  apply advance_checked (by decide +kernel)
  apply choose_checked ok10
  apply advance_checked (by decide +kernel)
  apply choose_checked ok11
  apply advance_checked (by decide +kernel)
  apply choose_checked ok17
  apply advance_checked (by decide +kernel)
  apply choose_checked ok20
  apply advance_checked (by decide +kernel)
  apply choose_checked ok22
  apply advance_checked (by decide +kernel)
  apply choose_checked ok23
  apply advance_checked (by decide +kernel)
  decide +kernel

def row25 : Cert := .over
theorem ok25 : check row25 [5, 103, 127] 35782656 17855565 128 = true := by
  decide +kernel

def row29 : Cert := .tail
theorem ok29 : check row29 [823, 5113] 3857101334280929280 1934847659772970215 5114 = true := by
  decide +kernel

def row28 : Cert := (.advance 5113 [3] (.choose row29 (.advance 5115 [] .tail)))
theorem ok28 : check row28 [823, 2557] 754223960555520 378417300953055 2558 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok29
  apply advance_checked (by decide +kernel)
  decide +kernel

def row27 : Cert := (.advance 2557 [5, 23] (.choose row28 (.advance 5117 [3] .tail)))
theorem ok27 : check row27 [823, 1279] 294849085440 147992687115 1280 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok28
  apply advance_checked (by decide +kernel)
  decide +kernel

def row30 : Cert := .tail
theorem ok30 : check row30 [823, 5119] 1179396341760 592317877515 5120 = true := by
  decide +kernel

def row26 : Cert := (.advance 1279 [3] (.choose row27 (.advance 5119 [3, 5, 23] (.choose row30 (.advance 6585 [29] .tail)))))
theorem ok26 : check row26 [5, 823] 230350848 115709685 824 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok27
  apply advance_checked (by decide +kernel)
  apply choose_checked ok30
  apply advance_checked (by decide +kernel)
  decide +kernel

def row33 : Cert := .tail
theorem ok33 : check row33 [103, 5113] 4680948221214720 2350969209930705 5114 = true := by
  decide +kernel

def row32 : Cert := (.advance 5113 [3, 5] (.choose row33 (.advance 5115 [] .tail)))
theorem ok32 : check row32 [103, 2557] 915320340480 459802309785 2558 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok33
  apply advance_checked (by decide +kernel)
  decide +kernel

def row31 : Cert := (.advance 2557 [3, 23] (.choose row32 (.advance 5117 [3, 5] .tail)))
theorem ok31 : check row31 [103, 1279] 357826560 179821005 1280 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok32
  apply advance_checked (by decide +kernel)
  decide +kernel

def row24 : Cert := (.advance 127 [] (.choose row25 (.advance 823 [3, 5, 7, 11] (.choose row26 (.advance 1279 [3] (.choose row31 (.advance 3297 [3, 5, 23, 29] .tail)))))))
theorem ok24 : check row24 [5, 103] 279552 140595 104 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok25
  apply advance_checked (by decide +kernel)
  apply choose_checked ok26
  apply advance_checked (by decide +kernel)
  apply choose_checked ok31
  apply advance_checked (by decide +kernel)
  decide +kernel

def row35 : Cert := (.advance 4157 [3, 17, 23, 31] .tail)
theorem ok35 : check row35 [127, 1039] 357826560 180115845 1040 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row39 : Cert := .tail
theorem ok39 : check row39 [127, 1663, 5113] 9586581957047746560 4820650952491017735 5114 = true := by
  decide +kernel

def row38 : Cert := (.advance 5113 [3, 5, 17] (.choose row39 (.advance 5115 [] .tail)))
theorem ok38 : check row38 [127, 1663, 2557] 1874576057303040 942822404164095 2558 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok39
  apply advance_checked (by decide +kernel)
  decide +kernel

def row37 : Cert := (.advance 2557 [3, 23] (.choose row38 (.advance 3327 [5] .tail)))
theorem ok37 : check row37 [127, 1279, 1663] 732828794880 368722097835 1664 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok38
  apply advance_checked (by decide +kernel)
  decide +kernel

def row41 : Cert := .tail
theorem ok41 : check row41 [2557, 3301] 3719861863710720 1871471290526565 3302 = true := by
  decide +kernel

def row42 : Cert := .tail
theorem ok42 : check row42 [13, 127, 5113] 5761167041495040 2898767860788345 5114 = true := by
  decide +kernel

def row40 : Cert := (.advance 3301 [] (.choose row41 (.advance 5113 [3, 17] (.choose row42 (.advance 5115 [] .tail)))))
theorem ok40 : check row40 [13, 127, 2557] 1126548111360 566940712065 2558 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok41
  apply advance_checked (by decide +kernel)
  apply choose_checked ok42
  apply advance_checked (by decide +kernel)
  decide +kernel

def row43 : Cert := .tail
theorem ok43 : check row43 [1279, 3301] 1454207139840 731901169545 3302 = true := by
  decide +kernel

def row36 : Cert := (.advance 1663 [] (.choose row37 (.advance 2557 [3, 23] (.choose row40 (.advance 3301 [] (.choose row43 (.advance 5117 [3, 17] .tail)))))))
theorem ok36 : check row36 [13, 127, 1279] 440401920 221721045 1280 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok37
  apply advance_checked (by decide +kernel)
  apply choose_checked ok40
  apply advance_checked (by decide +kernel)
  apply choose_checked ok43
  apply advance_checked (by decide +kernel)
  decide +kernel

def row45 : Cert := .tail
theorem ok45 : check row45 [1663, 2539] 1454207139840 731966697735 2540 = true := by
  decide +kernel

def row44 : Cert := (.advance 2539 [3, 23] (.choose row45 (.advance 3327 [3, 5] .tail)))
theorem ok44 : check row44 [5, 127, 1663] 572522496 288289365 1664 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok45
  apply advance_checked (by decide +kernel)
  decide +kernel

def row46 : Cert := .tail
theorem ok46 : check row46 [13, 2539] 873922560 440148345 2540 = true := by
  decide +kernel

def row47 : Cert := .tail
theorem ok47 : check row47 [5, 3301] 1136099328 572244855 3302 = true := by
  decide +kernel

def row34 : Cert := (.advance 1039 [3, 5, 7, 11] (.choose row35 (.advance 1279 [3] (.choose row36 (.advance 1663 [] (.choose row44 (.advance 2539 [3, 23] (.choose row46 (.advance 3301 [3] (.choose row47 (.advance 4065 [3, 17] .tail)))))))))))
theorem ok34 : check row34 [5, 13, 127] 344064 173355 128 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok35
  apply advance_checked (by decide +kernel)
  apply choose_checked ok36
  apply advance_checked (by decide +kernel)
  apply choose_checked ok44
  apply advance_checked (by decide +kernel)
  apply choose_checked ok46
  apply advance_checked (by decide +kernel)
  apply choose_checked ok47
  apply advance_checked (by decide +kernel)
  decide +kernel

def row48 : Cert := .tail
theorem ok48 : check row48 [1039] 2795520 1418235 1040 = true := by
  decide +kernel

def row49 : Cert := .tail
theorem ok49 : check row49 [13, 1279] 3440640 1745835 1280 = true := by
  decide +kernel

def row50 : Cert := .tail
theorem ok50 : check row50 [5, 1663] 4472832 2269995 1664 = true := by
  decide +kernel

def row4 : Cert := (.advance 19 [3] (.choose row5 (.advance 31 [5] (.choose row6 (.advance 79 [3] (.choose row7 (.advance 103 [] (.choose row24 (.advance 127 [] (.choose row34 (.advance 1039 [3, 5, 7, 11] (.choose row48 (.advance 1279 [] (.choose row49 (.advance 1663 [] (.choose row50 (.advance 1665 [] .tail)))))))))))))))))
theorem ok4 : check row4 [5, 13] 2688 1365 14 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok5
  apply advance_checked (by decide +kernel)
  apply choose_checked ok6
  apply advance_checked (by decide +kernel)
  apply choose_checked ok7
  apply advance_checked (by decide +kernel)
  apply choose_checked ok24
  apply advance_checked (by decide +kernel)
  apply choose_checked ok34
  apply advance_checked (by decide +kernel)
  apply choose_checked ok48
  apply advance_checked (by decide +kernel)
  apply choose_checked ok49
  apply advance_checked (by decide +kernel)
  apply choose_checked ok50
  apply advance_checked (by decide +kernel)
  decide +kernel

def row53 : Cert := .over
theorem ok53 : check row53 [7, 31, 37] 4669440 2288265 38 = true := by
  decide +kernel

def row54 : Cert := .over
theorem ok54 : check row54 [7, 19, 61] 7618560 3772545 62 = true := by
  decide +kernel

def row55 : Cert := .over
theorem ok55 : check row55 [7, 19, 31, 127] 15728640 7854315 128 = true := by
  decide +kernel

def row56 : Cert := .over
theorem ok56 : check row56 [7, 31, 151] 18677760 9338595 152 = true := by
  decide +kernel

def row59 : Cert := .over
theorem ok59 : check row59 [223, 607, 991] 16601390776320 8296058435595 992 = true := by
  decide +kernel

def row60 : Cert := .over
theorem ok60 : check row60 [31, 223, 1213] 20316621373440 10154509467585 1214 = true := by
  decide +kernel

def row61 : Cert := .over
theorem ok61 : check row61 [31, 607, 1783] 29855726960640 14926208063235 1784 = true := by
  decide +kernel

def row64 : Cert := .over
theorem ok64 : check row64 [223, 607, 7933, 8191] 4316051355052372131840 2157916961649252124545 8192 = true := by
  decide +kernel

def row67 : Cert := .over
theorem ok67 : check row67 [223, 19423, 63463, 131071] 85128052275510043238339539107840 42563891145471201005383440018105 131072 = true := by
  decide +kernel

def row68 : Cert := .over
theorem ok68 : check row68 [223, 63463, 155383] 100918100546095676868790824468480 50458950476129362145856025057665 155384 = true := by
  decide +kernel

def row72 : Cert := .tail
theorem ok72 : check row72 [63463, 1048573, 17325313] 53587569085913413470191584024144658859009146282311680 26793822689921255061698404806327237037638314377253205 17325314 = true := by
  decide +kernel

def row71 : Cert := (.advance 17325313 [3] (.choose row72 (.advance 17325315 [] .tail)))
theorem ok71 : check row71 [63463, 1048573, 8662657] 3093021522490929369025668684801017681931141120 1546513052313759356711096925425083924177203285 8662658 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok72
  apply advance_checked (by decide +kernel)
  decide +kernel

def row70 : Cert := (.advance 8662657 [3, 5, 7, 11, 17, 47] (.choose row71 (.advance 16777169 [3, 5] .tail)))
theorem ok70 : check row70 [223, 19423, 63463, 1048573] 357052249146962672314394575521856880640 178526409658579273854557201725184770005 1048574 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok71
  apply advance_checked (by decide +kernel)
  decide +kernel

def row69 : Cert := (.advance 1048573 [3, 5] (.choose row70 (.advance 8388593 [3, 5, 7, 11, 17] .tail)))
theorem ok69 : check row69 [223, 19423, 63463, 524287] 340512209102040172953358156431360 170256538799472496292158201408185 524288 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok70
  apply advance_checked (by decide +kernel)
  decide +kernel

def row66 : Cert := (.advance 131071 [3, 5] (.choose row67 (.advance 155383 [] (.choose row68 (.advance 524287 [3, 7, 13] (.choose row69 (.advance 4061633 [3, 5, 7, 11] .tail)))))))
theorem ok66 : check row66 [223, 19423, 63463] 649475496486740442187038720 324739195897423541480445255 63464 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok67
  apply advance_checked (by decide +kernel)
  apply choose_checked ok68
  apply advance_checked (by decide +kernel)
  apply choose_checked ok69
  apply advance_checked (by decide +kernel)
  decide +kernel

def row79 : Cert := (.advance 16246767 [3, 5, 7, 47] .tail)
theorem ok79 : check row79 [223, 155383, 1048573, 4194271, 8123383] 3964254735515396449813968645522704045758477600239039378578472960 1982131218089672952323286078339327107430766304733874136314605645 8123384 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row78 : Cert := (.advance 8123383 [3, 5, 17] (.choose row79 (.advance 16777085 [3, 7, 47] .tail)))
theorem ok78 : check row78 [223, 155383, 1015423, 1048573, 4194271] 488005335647729622262590152764254902360700614453168701440 244003171842282082763214054826582361982780610582299780315 4194272 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok79
  apply advance_checked (by decide +kernel)
  decide +kernel

def row80 : Cert := (.advance 16246767 [3, 5, 7, 47] .tail)
theorem ok80 : check row80 [223, 131071, 155383, 1048573, 8123383] 945159192230593640520683600282171505748429667946914119680 472580626785840245497557520326971506474132526184854086995 8123384 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row77 : Cert := (.advance 4194271 [3, 5, 7, 89] (.choose row78 (.advance 8123383 [3, 5, 17] (.choose row80 (.advance 16777169 [3, 7, 47, 71] .tail)))))
theorem ok77 : check row77 [223, 131071, 155383, 1015423, 1048573] 116350426402419686244142047240678454416094286315520 58175347239670989967795131699068172271839518853765 1048574 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok78
  apply advance_checked (by decide +kernel)
  apply choose_checked ok80
  apply advance_checked (by decide +kernel)
  decide +kernel

def row82 : Cert := .tail
theorem ok82 : check row82 [223, 155383, 524287, 4194271, 8123383] 3780615135903995759778488352298172609428116280051803095040 1890313042668152767926778658557226924048937274499604830865 8123384 = true := by
  decide +kernel

def row81 : Cert := (.advance 8123383 [3, 5, 17] (.choose row82 (.advance 8388543 [7] .tail)))
theorem ok81 : check row81 [223, 155383, 524287, 1015423, 4194271] 465399042554678660983955498385669397067541837250560 232700223868325889340288234416280375312716053705655 4194272 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok82
  apply advance_checked (by decide +kernel)
  decide +kernel

def row83 : Cert := .tail
theorem ok83 : check row83 [223, 131071, 155383, 524287, 8123383] 901375765783429343585367938058898566766322327224320 450689295629241116734416698052468932991916181500815 8123384 = true := by
  decide +kernel

def row76 : Cert := (.advance 1048573 [13] (.choose row77 (.advance 4194271 [3, 5, 7, 89] (.choose row81 (.advance 8123383 [3, 5, 17] (.choose row83 (.advance 8123385 [] .tail)))))))
theorem ok76 : check row76 [223, 131071, 155383, 524287, 1015423] 110960625003499692195440710184191534804500480 55480493241453852013922856776846411524843305 1015424 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok77
  apply advance_checked (by decide +kernel)
  apply choose_checked ok81
  apply advance_checked (by decide +kernel)
  apply choose_checked ok83
  apply advance_checked (by decide +kernel)
  decide +kernel

def row85 : Cert := (.advance 8388543 [3, 5, 7, 17] .tail)
theorem ok85 : check row85 [223, 7933, 155383, 1048573, 4194271] 480592674240248036546890907408387926975037633986560 240297070129672149206009766202442097512840078058405 4194272 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row84 : Cert := (.advance 4194271 [3, 5, 7, 11, 89] (.choose row85 (.advance 8388585 [3, 5, 7, 17] .tail)))
theorem ok84 : check row84 [223, 7933, 131071, 155383, 1048573] 114583096718631513775666172200655543315988480 57291736783262728899970880804421578270178555 1048574 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok85
  apply advance_checked (by decide +kernel)
  decide +kernel

def row86 : Cert := (.advance 8388543 [3, 5, 7, 17] .tail)
theorem ok86 : check row86 [223, 7933, 155383, 524287, 4194271] 458329764270569398580253665843696226470461440 229165799738952032148462497320112283563318985 4194272 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row75 : Cert := (.advance 1015423 [3] (.choose row76 (.advance 1048573 [13] (.choose row84 (.advance 4194271 [3, 5, 7, 11, 89] (.choose row86 (.advance 8388593 [3, 5, 17] .tail)))))))
theorem ok75 : check row75 [223, 7933, 131071, 155383, 524287] 109275164860688433792623288581116395520 54637814232545305763137979715691304535 524288 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok76
  apply advance_checked (by decide +kernel)
  apply choose_checked ok84
  apply advance_checked (by decide +kernel)
  apply choose_checked ok86
  apply advance_checked (by decide +kernel)
  decide +kernel

def row87 : Cert := (.advance 4061693 [3, 5, 7, 13, 89] .tail)
theorem ok87 : check row87 [223, 131071, 155383, 1015423] 211640596396445640936738415115721768960 105820844769093744483313255481914317015 1015424 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row88 : Cert := .tail
theorem ok88 : check row88 [223, 7933, 155383, 4194271] 874194649258745953712947208106415226880 437099908521386248654768280197892153655 4194272 = true := by
  decide +kernel

def row74 : Cert := (.advance 524287 [3, 5, 11, 13] (.choose row75 (.advance 1015423 [3] (.choose row87 (.advance 4194271 [3, 5, 7, 11, 13, 89] (.choose row88 (.advance 4972257 [3, 5] .tail)))))))
theorem ok74 : check row74 [223, 7933, 131071, 155383] 208425836297394626221891953623040 104213559047898013422301105531305 155384 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok75
  apply advance_checked (by decide +kernel)
  apply choose_checked ok87
  apply advance_checked (by decide +kernel)
  apply choose_checked ok88
  apply advance_checked (by decide +kernel)
  decide +kernel

def row92 : Cert := .tail
theorem ok92 : check row92 [223, 19423, 1015423, 1048573, 4194271] 3140640835914441784627697528473040353966306791260160 1570333767801381636107000475126509090330220233759805 4194272 = true := by
  decide +kernel

def row91 : Cert := (.advance 4194271 [3, 5, 7, 11] (.choose row92 (.advance 4194293 [3] .tail)))
theorem ok91 : check row91 [223, 19423, 131071, 1015423, 1048573] 748792838403051062169477212844813200947937280 374399691341208433147739017132300008828761955 1048574 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok92
  apply advance_checked (by decide +kernel)
  decide +kernel

def row90 : Cert := (.advance 1048573 [13] (.choose row91 (.advance 4061693 [3, 5, 7, 11] .tail)))
theorem ok90 : check row90 [223, 19423, 131071, 524287, 1015423] 714105860342761752789480964476339486720 357056391249067478513884123596831130335 1015424 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok91
  apply advance_checked (by decide +kernel)
  decide +kernel

def row94 : Cert := .tail
theorem ok94 : check row94 [223, 7933, 19423, 1048573, 4194271] 3092935400300211325148605438194330992734371840 1546482370205699138297045147811807581993140035 4194272 = true := by
  decide +kernel

def row93 : Cert := (.advance 4194271 [3, 5, 7, 11] (.choose row94 (.advance 4194293 [3] .tail)))
theorem ok93 : check row93 [223, 7933, 19423, 131071, 1048573] 737418889452141235749280313292588318720 368713030275272899223022343528066637085 1048574 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok94
  apply advance_checked (by decide +kernel)
  decide +kernel

def row89 : Cert := (.advance 1015423 [3, 5] (.choose row90 (.advance 1048573 [13] (.choose row93 (.advance 2097149 [3, 5] .tail)))))
theorem ok89 : check row89 [223, 7933, 19423, 131071, 524287] 703258796663031160174942649057280 351633153128368648842781898378145 524288 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok90
  apply advance_checked (by decide +kernel)
  apply choose_checked ok93
  apply advance_checked (by decide +kernel)
  decide +kernel

def row95 : Cert := (.advance 2030847 [3, 5, 13] .tail)
theorem ok95 : check row95 [223, 19423, 131071, 1015423] 1362048836408160691813432625725440 681032318651935826205654772284705 1015424 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row73 : Cert := (.advance 155383 [] (.choose row74 (.advance 524287 [3, 5, 11, 13] (.choose row89 (.advance 1015423 [3, 5] (.choose row95 (.advance 2097137 [3, 5, 13] .tail)))))))
theorem ok73 : check row73 [223, 7933, 19423, 131071] 1341359704328596420621762560 670688293107341301315466335 131072 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok74
  apply advance_checked (by decide +kernel)
  apply choose_checked ok89
  apply advance_checked (by decide +kernel)
  apply choose_checked ok95
  apply advance_checked (by decide +kernel)
  decide +kernel

def row99 : Cert := (.advance 2097147 [3, 5, 89] .tail)
theorem ok99 : check row99 [223, 155383, 1015423, 1048573] 887683306903226365998398187566211352661852160 443846062360636524996338867476926034529678715 1048574 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row98 : Cert := (.advance 1048573 [] (.choose row99 (.advance 2030847 [3, 5, 89] .tail)))
theorem ok98 : check row98 [223, 155383, 524287, 1015423] 846562385585782563746953660462887075840 423285801141776991202652430948466186455 1015424 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok99
  apply advance_checked (by decide +kernel)
  decide +kernel

def row100 : Cert := (.advance 2097147 [3, 5, 89] .tail)
theorem ok100 : check row100 [223, 7933, 155383, 1048573] 874199651478817091183976533513302179840 437104598143469790418711086391509779205 1048574 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row97 : Cert := (.advance 1015423 [3] (.choose row98 (.advance 1048573 [] (.choose row100 (.advance 2097149 [3, 5, 89] .tail)))))
theorem ok97 : check row97 [223, 7933, 155383, 524287] 833703345189578504887567814492160 416856621468862721449733195868585 524288 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok98
  apply advance_checked (by decide +kernel)
  apply choose_checked ok100
  apply advance_checked (by decide +kernel)
  decide +kernel

def row101 : Cert := (.advance 2030847 [3, 5, 89] .tail)
theorem ok101 : check row101 [223, 155383, 1015423] 1614689608737530829900653191495680 807355134004423133136340269639465 1015424 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row96 : Cert := (.advance 524287 [3, 5, 13] (.choose row97 (.advance 1015423 [3] (.choose row101 (.advance 2486129 [3, 5, 7, 89] .tail)))))
theorem ok96 : check row96 [223, 7933, 155383] 1590162935618550309920440320 795092423555920176257914455 155384 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok97
  apply advance_checked (by decide +kernel)
  apply choose_checked ok101
  apply advance_checked (by decide +kernel)
  decide +kernel

def row104 : Cert := (.advance 2097147 [3, 5] .tail)
theorem ok104 : check row104 [223, 19423, 1015423, 1048573] 5712835986351402757030313208349710090240 2856464750716851425164521649581524584605 1048574 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row103 : Cert := (.advance 1048573 [] (.choose row104 (.advance 2030847 [3, 5] .tail)))
theorem ok103 : check row103 [223, 19423, 524287, 1015423] 5448195345632642767253730502901760 2724144862319410689732161375108385 1015424 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok104
  apply advance_checked (by decide +kernel)
  decide +kernel

def row105 : Cert := (.advance 2097147 [3, 5] .tail)
theorem ok105 : check row105 [223, 7933, 19423, 1048573] 5626059642426614652628176218357760 2813078638869566107094798571217635 1048574 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row102 : Cert := (.advance 1015423 [3, 5] (.choose row103 (.advance 1048573 [] (.choose row105 (.advance 2097149 [3, 5] .tail)))))
theorem ok102 : check row102 [223, 7933, 19423, 524287] 5365438817314385682487050240 2682768523383270508676838495 524288 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok103
  apply advance_checked (by decide +kernel)
  apply choose_checked ok105
  apply advance_checked (by decide +kernel)
  decide +kernel

def row106 : Cert := .tail
theorem ok106 : check row106 [223, 19423, 1015423] 10391607943787847074992619520 5195903889128303180761989855 1015424 = true := by
  decide +kernel

def row65 : Cert := (.advance 63463 [3, 5, 7, 17] (.choose row66 (.advance 131071 [3, 5] (.choose row73 (.advance 155383 [] (.choose row96 (.advance 524287 [3, 5, 13] (.choose row102 (.advance 1015423 [3, 5] (.choose row106 (.advance 1243073 [3] .tail)))))))))))
theorem ok65 : check row65 [223, 7933, 19423] 10233762392643710484480 5116984635101138324385 19424 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok66
  apply advance_checked (by decide +kernel)
  apply choose_checked ok73
  apply advance_checked (by decide +kernel)
  apply choose_checked ok96
  apply advance_checked (by decide +kernel)
  apply choose_checked ok102
  apply advance_checked (by decide +kernel)
  apply choose_checked ok106
  apply advance_checked (by decide +kernel)
  decide +kernel

def row108 : Cert := (.advance 524285 [3, 7, 11, 13] .tail)
theorem ok108 : check row108 [223, 607, 63463, 131071] 4382622131152699919601500160 2191416935873510837943852135 131072 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row107 : Cert := (.advance 131071 [3, 5] (.choose row108 (.advance 507705 [3, 7, 11, 13] .tail)))
theorem ok107 : check row107 [223, 607, 63463] 33436753319951629025280 16719311944469110924185 63464 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok108
  apply advance_checked (by decide +kernel)
  decide +kernel

def row109 : Cert := (.advance 524285 [3, 5, 11, 13] .tail)
theorem ok109 : check row109 [223, 607, 7933, 131071] 69056821680837954109440 34530623132746810550145 131072 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row63 : Cert := (.advance 8191 [] (.choose row64 (.advance 19423 [3, 5] (.choose row65 (.advance 63463 [3, 7, 17] (.choose row107 (.advance 131071 [3, 5] (.choose row109 (.advance 253857 [3, 5] .tail)))))))))
theorem ok63 : check row63 [223, 607, 7933] 526861737677291520 263449757251770495 7934 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok64
  apply advance_checked (by decide +kernel)
  apply choose_checked ok65
  apply advance_checked (by decide +kernel)
  apply choose_checked ok107
  apply advance_checked (by decide +kernel)
  apply choose_checked ok109
  apply advance_checked (by decide +kernel)
  decide +kernel

def row112 : Cert := .over
theorem ok112 : check row112 [223, 3967, 16381, 19423] 173101168045051885576519680 86547393872996848454598495 19424 = true := by
  decide +kernel

def row114 : Cert := .over
theorem ok114 : check row114 [223, 607, 16381, 126943, 131071] 148280292510988679803154737397760 74140080835517103888998305782945 131072 = true := by
  decide +kernel

def row116 : Cert := (.advance 8388585 [3, 5, 7, 13, 17, 29, 233] .tail)
theorem ok116 : check row116 [223, 607, 16381, 126943, 1048573] 621931437757669775743652702448475176960 310966927298187480757685881245312150045 1048574 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row115 : Cert := (.advance 1048573 [3, 211] (.choose row116 (.advance 8388593 [3, 5, 7, 13, 17, 29, 233] .tail)))
theorem ok115 : check row115 [223, 607, 16381, 126943, 524287] 593121170043954719212618949591040 296562020286796895168658625813665 524288 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok116
  apply advance_checked (by decide +kernel)
  decide +kernel

def row113 : Cert := (.advance 131071 [7] (.choose row114 (.advance 524287 [3, 5, 11, 13, 19] (.choose row115 (.advance 4062177 [3, 5, 7, 13, 211, 233] .tail)))))
theorem ok113 : check row113 [223, 607, 16381, 126943] 1131288852775487364220846080 565648242826537555134227295 126944 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok114
  apply advance_checked (by decide +kernel)
  apply choose_checked ok115
  apply advance_checked (by decide +kernel)
  decide +kernel

def row121 : Cert := (.advance 8388543 [3, 7, 29] .tail)
theorem ok121 : check row121 [607, 16381, 1048573, 1769281, 4194271] 4765340174036192288927560669558255662401922709585920 2382678022486972402182969130238930905128832745438115 4194272 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row120 : Cert := (.advance 4194271 [3, 5, 7, 13, 233] (.choose row121 (.advance 7077125 [3, 29] .tail)))
theorem ok120 : check row120 [607, 16381, 131071, 1048573, 1769281] 1136154301398715269044916655276113628873359360 568079178118670062612303575577002750925925565 1769282 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok121
  apply advance_checked (by decide +kernel)
  decide +kernel

def row123 : Cert := (.advance 8388543 [3, 5, 7, 17, 29] .tail)
theorem ok123 : check row123 [223, 607, 16381, 1048573, 2031103, 4194271] 5470525042839754376526706418865082733519696025354240 2735271830482188587901545966602073541851117813257245 4194272 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row122 : Cert := (.advance 4194271 [3, 5, 7, 233] (.choose row123 (.advance 8124413 [3, 5, 7, 17, 29] .tail)))
theorem ok122 : check row122 [223, 607, 16381, 131071, 1048573, 2031103] 1304284758556372685540352752245224614312017920 652144754233140535721594042588586560537246595 2031104 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok123
  apply advance_checked (by decide +kernel)
  decide +kernel

def row125 : Cert := .tail
theorem ok125 : check row125 [607, 16381, 1048573, 4194271, 7077127] 19061360696144769155710242678233022649607690838343680 9530716130026355076295935903782640722316975483953205 7077128 = true := by
  decide +kernel

def row124 : Cert := (.advance 7077127 [3, 7, 29] (.choose row125 (.advance 8388543 [5, 7, 17] .tail)))
theorem ok124 : check row124 [223, 607, 3967, 16381, 1048573, 4194271] 2693375151070429863033456887911738017117634560 1346692821822521353127608972367267214834066915 4194272 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok125
  apply advance_checked (by decide +kernel)
  decide +kernel

def row126 : Cert := .tail
theorem ok126 : check row126 [607, 16381, 131071, 1048573, 7077127] 4544617205594861076179666621104454515493437440 2272317675712026017464283043175474527591797355 7077128 = true := by
  decide +kernel

def row119 : Cert := (.advance 1769281 [3, 5, 13] (.choose row120 (.advance 2031103 [5] (.choose row122 (.advance 4194271 [3, 5, 7, 233] (.choose row124 (.advance 7077127 [3, 7, 29] (.choose row126 (.advance 8388585 [3, 5, 7, 17] .tail)))))))))
theorem ok119 : check row119 [223, 607, 3967, 16381, 131071, 1048573] 642155575763906075484245391789501972480 321079115255671689580289154507962698365 1048574 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok120
  apply advance_checked (by decide +kernel)
  apply choose_checked ok122
  apply advance_checked (by decide +kernel)
  apply choose_checked ok124
  apply advance_checked (by decide +kernel)
  apply choose_checked ok126
  apply advance_checked (by decide +kernel)
  decide +kernel

def row128 : Cert := (.advance 8388543 [3, 5, 7, 29] .tail)
theorem ok128 : check row128 [607, 16381, 524287, 1769281, 4194271] 4544591201037020075767242626231678128965550080 2272305335429171266266601495784204728835124255 4194272 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row127 : Cert := (.advance 4194271 [3, 7, 13, 233] (.choose row128 (.advance 7077125 [3, 5, 29] .tail)))
theorem ok127 : check row127 [607, 16381, 131071, 524287, 1769281] 1083523243375017184333119699016105328640 541764071856389648228882086013088979905 1769282 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok128
  apply advance_checked (by decide +kernel)
  decide +kernel

def row130 : Cert := (.advance 8388543 [3, 5, 7, 17, 29] .tail)
theorem ok130 : check row130 [223, 607, 16381, 524287, 2031103, 4194271] 5217109181459538741687955660606769511278837760 2608565956287438822000514953753409196928700065 4194272 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row129 : Cert := (.advance 4194271 [3, 5, 7, 233] (.choose row130 (.advance 8124413 [3, 5, 7, 17, 29] .tail)))
theorem ok129 : check row129 [223, 607, 16381, 131071, 524287, 2031103] 1243865248000019727306182255372748718080 621935482062899326724600044621200966015 2031104 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok130
  apply advance_checked (by decide +kernel)
  decide +kernel

def row132 : Cert := .tail
theorem ok132 : check row132 [607, 16381, 524287, 4194271, 7077127] 18178364804148080303068970504926712515862200320 9089225194646777168872301598250804400186706585 7077128 = true := by
  decide +kernel

def row131 : Cert := (.advance 7077127 [3, 5, 7, 29] (.choose row132 (.advance 8388543 [5, 7, 17] .tail)))
theorem ok131 : check row131 [223, 607, 3967, 16381, 524287, 4194271] 2568607605252876633440707940414065213440 1284310030701268631871704661828282069855 4194272 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok132
  apply advance_checked (by decide +kernel)
  decide +kernel

def row133 : Cert := .tail
theorem ok133 : check row133 [607, 16381, 131071, 524287, 7077127] 4334092973500068737332478796064421314560 2167057206042904039551164337795722880135 7077128 = true := by
  decide +kernel

def row118 : Cert := (.advance 1048573 [3, 13] (.choose row119 (.advance 1769281 [3, 5, 13] (.choose row127 (.advance 2031103 [5] (.choose row129 (.advance 4194271 [3, 7, 233] (.choose row131 (.advance 7077127 [3, 5, 7, 29] (.choose row133 (.advance 8388593 [3, 5, 7, 17] .tail)))))))))))
theorem ok118 : check row118 [223, 607, 3967, 16381, 131071, 524287] 612408447819520678067780997611520 306205781815545211997914455653505 524288 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok119
  apply advance_checked (by decide +kernel)
  apply choose_checked ok127
  apply advance_checked (by decide +kernel)
  apply choose_checked ok129
  apply advance_checked (by decide +kernel)
  apply choose_checked ok131
  apply advance_checked (by decide +kernel)
  apply choose_checked ok133
  apply advance_checked (by decide +kernel)
  decide +kernel

def row134 : Cert := (.advance 3538563 [3, 7, 13, 233] .tail)
theorem ok134 : check row134 [607, 16381, 131071, 1769281] 2066656576871904724756469152481280 1033334932692188912234867707978815 1769282 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row135 : Cert := (.advance 4062207 [3, 5, 7, 233] .tail)
theorem ok135 : check row135 [223, 607, 16381, 131071, 2031103] 2372484680175818876850475798364160 1186250054002672823710296163401345 2031104 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row136 : Cert := .tail
theorem ok136 : check row136 [223, 607, 3967, 16381, 4194271] 4899230204110863940125862007930880 2449631653467029760172776860437665 4194272 = true := by
  decide +kernel

def row117 : Cert := (.advance 524287 [3, 5, 11, 13, 19] (.choose row118 (.advance 1769281 [3, 5, 13] (.choose row134 (.advance 2031103 [5] (.choose row135 (.advance 4194271 [3, 7, 233] (.choose row136 (.advance 4194273 [] .tail)))))))))
theorem ok117 : check row117 [223, 607, 3967, 16381, 131071] 1168076415671388012061655040 584042293277432421551391615 131072 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok118
  apply advance_checked (by decide +kernel)
  apply choose_checked ok134
  apply advance_checked (by decide +kernel)
  apply choose_checked ok135
  apply advance_checked (by decide +kernel)
  apply choose_checked ok136
  apply advance_checked (by decide +kernel)
  decide +kernel

def row139 : Cert := (.advance 3538563 [3, 5, 7, 13, 233] .tail)
theorem ok139 : check row139 [607, 16381, 1048573, 1769281] 8668169413747522499427159540375622778880 4334133241668027730102796008094870344515 1769282 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row140 : Cert := .tail
theorem ok140 : check row140 [223, 607, 16381, 1048573, 2031103] 9950903004122716411898443239175602831360 4975507581640031248114335303679582520445 2031104 = true := by
  decide +kernel

def row138 : Cert := (.advance 1769281 [3, 5, 13] (.choose row139 (.advance 2031103 [5] (.choose row140 (.advance 2097147 [5, 233] .tail)))))
theorem ok138 : check row138 [223, 607, 3967, 16381, 1048573] 4899258237944840053438151487651840 2449657935437066090746916972541315 1048574 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok139
  apply advance_checked (by decide +kernel)
  apply choose_checked ok140
  apply advance_checked (by decide +kernel)
  decide +kernel

def row141 : Cert := .tail
theorem ok141 : check row141 [607, 16381, 524287, 1769281] 8266626307487618899025876609925120 4133363382108854347863998031701055 1769282 = true := by
  decide +kernel

def row142 : Cert := .tail
theorem ok142 : check row142 [223, 607, 16381, 524287, 2031103] 9489938720703275507401903193456640 4745027367326863506989341994958465 2031104 = true := by
  decide +kernel

def row137 : Cert := (.advance 1048573 [3] (.choose row138 (.advance 1769281 [3, 5, 13] (.choose row141 (.advance 2031103 [5] (.choose row142 (.advance 2097149 [3, 233] .tail)))))))
theorem ok137 : check row137 [223, 607, 3967, 16381, 524287] 4672305662685552048246620160 2336182540878952720265462655 524288 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok138
  apply advance_checked (by decide +kernel)
  apply choose_checked ok141
  apply advance_checked (by decide +kernel)
  apply choose_checked ok142
  apply advance_checked (by decide +kernel)
  decide +kernel

def row143 : Cert := .tail
theorem ok143 : check row143 [607, 16381, 1769281] 15767338385558355138828042240 7883780032899641509066595265 1769282 = true := by
  decide +kernel

def row144 : Cert := .tail
theorem ok144 : check row144 [223, 607, 16381, 2031103] 18100621644407797827533537280 9050438724070716052447117695 2031104 = true := by
  decide +kernel

def row111 : Cert := (.advance 19423 [3] (.choose row112 (.advance 126943 [3, 5, 7, 17, 181] (.choose row113 (.advance 131071 [7] (.choose row117 (.advance 524287 [3, 5, 11, 13, 19] (.choose row137 (.advance 1769281 [3, 5, 13] (.choose row143 (.advance 2031103 [5] (.choose row144 (.advance 2096769 [233] .tail)))))))))))))
theorem ok111 : check row111 [223, 607, 3967, 16381] 8911715817805389496320 4455923074344686632065 16382 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok112
  apply advance_checked (by decide +kernel)
  apply choose_checked ok113
  apply advance_checked (by decide +kernel)
  apply choose_checked ok117
  apply advance_checked (by decide +kernel)
  apply choose_checked ok137
  apply advance_checked (by decide +kernel)
  apply choose_checked ok143
  apply advance_checked (by decide +kernel)
  apply choose_checked ok144
  apply advance_checked (by decide +kernel)
  decide +kernel

def row149 : Cert := .over
theorem ok149 : check row149 [223, 126943, 131071, 155383, 262111] 7160583002991191689563018854143395165634560 3580285870420350829696616407050279974773155 262112 = true := by
  decide +kernel

def row151 : Cert := .over
theorem ok151 : check row151 [223, 126943, 131071, 155383, 524287, 1048447] 15016830965888983634150464116004529458400848773120 7508410836959108540127025926717822299589177238845 1048448 = true := by
  decide +kernel

def row152 : Cert := .over
theorem ok152 : check row152 [223, 8191, 126943, 131071, 155383, 1048573] 15018635653104469773604116522684323373513242050560 7509313180869155350004927246733775843840577868855 1048574 = true := by
  decide +kernel

def row155 : Cert := .over
theorem ok155 : check row155 [223, 8191, 155383, 4194271, 16248703, 16777183] 16376676972333818671124420964689489517799804823945511526968852480 8188338285159851518865143641307803302900096394252734360555223165 16777184 = true := by
  decide +kernel

def row157 : Cert := .over
theorem ok157 : check row157 [8191, 155383, 524287, 16248703, 33554167, 116916223] 3829375641508979599556593721825161649072141083270667483628853837997015040 1914687814438132537481847584018042961212049962356557784286770328204336955 116916224 = true := by
  decide +kernel

def row160 : Cert := .over
theorem ok160 : check row160 [155383, 524287, 233803903, 1073733343, 2079833983] 17101336736280990192239223450262233812479919493453749583706189136174649407084713434824048640 8550668364421041212931013054247172369803508056103693607351624129159565758176355376866013595 2079833984 = true := by
  decide +kernel

def row161 : Cert := .over
theorem ok161 : check row161 [155383, 524287, 16248703, 233803903, 1073733343, 2147483647] 17657582904513745444733587382163041155622027493781143194982935910297302303262738422515630080 8828791448550161817161920790261136222690169474798624135225533429636620818357346608409699355 2147483648 = true := by
  decide +kernel

def row162 : Cert := .over
theorem ok162 : check row162 [524287, 16248703, 233803903, 1073733343, 5091590143] 41865359565003346381210922366373288328308372468051076859528099526210414486509309147731722240 20932679779349535391044867933581229076260118241023402566974809234603127401871600581745107995 5091590144 = true := by
  decide +kernel

def row163 : Cert := (.advance 957660786687 [3, 5, 7, 11, 3697] .tail)
theorem ok163 : check row163 [155383, 524287, 16248703, 1073733343, 478830393343] 3937160301801099779250319981709739307912884159869517809666538652635924500344961049701897994240 1968580150986634605082020529082124023828172644165032340469904120359478090131128636081578195995 478830393344 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row159 : Cert := (.advance 2079833983 [3, 5, 47] (.choose row160 (.advance 2147483647 [3, 5] (.choose row161 (.advance 5091590143 [3, 5, 59] (.choose row162 (.advance 478830393343 [3, 5, 7, 17, 31, 223, 20897, 85121] (.choose row163 (.advance 549751471617 [5, 3697] .tail)))))))))
theorem ok159 : check row159 [155383, 524287, 16248703, 233803903, 1073733343] 8222452786059000270782777751871869506138389694402526689219724345159392013802536960 4111226393217867338275438234459876295714660440810622915642408814876819789984340965 1073733344 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok160
  apply advance_checked (by decide +kernel)
  apply choose_checked ok161
  apply advance_checked (by decide +kernel)
  apply choose_checked ok162
  apply advance_checked (by decide +kernel)
  apply choose_checked ok163
  apply advance_checked (by decide +kernel)
  decide +kernel

def row166 : Cert := .over
theorem ok166 : check row166 [524287, 33554167, 233803903, 2079833983, 2147483647, 5091590143] 174147370500307667945935077252222687744481112409526270657530132946853411217334948387054854077121822720 87073685235723678414655998716679525131672818865273546760346214070795460624930548666954758090527264965 5091590144 = true := by
  decide +kernel

def row167 : Cert := (.advance 957660786687 [3, 5, 7, 11] .tail)
theorem ok167 : check row167 [155383, 524287, 33554167, 2079833983, 2147483647, 478830393343] 16377408934760798907613612028896412340720168386796245591846003674421919994254878345441980283527857438720 8188704467614517614669003518326231513735835615321742388436641499401981943842875259147651139301960480965 478830393344 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row165 : Cert := (.advance 5091590143 [3, 5, 59, 9241] (.choose row166 (.advance 478830393343 [3, 5, 7, 11, 13, 17, 31, 79, 223, 20897, 85121] (.choose row167 (.advance 1099511627265 [3, 5, 7, 11] .tail)))))
theorem ok165 : check row165 [155383, 524287, 33554167, 233803903, 2079833983, 2147483647] 34202943594257155500129563698877072801655794942462334740808653145757486016795728243725434880 17101471797653230395661090570360844759706107174242274190125482390147572533104133764317949755 2147483648 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok166
  apply advance_checked (by decide +kernel)
  apply choose_checked ok167
  apply advance_checked (by decide +kernel)
  decide +kernel

def row168 : Cert := (.advance 81465442289 [3, 5, 7, 11, 17, 31, 281, 20897, 85121] .tail)
theorem ok168 : check row168 [524287, 33554167, 233803903, 2079833983, 5091590143] 81093688728431085099435913028299197435603063744272231430527816036182181545223551051251056640 40546844376377073484953992162660470835088421451096408167594402208174514972188073973703585595 5091590144 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row164 : Cert := (.advance 2147483647 [3] (.choose row165 (.advance 5091590143 [3, 5, 59] (.choose row168 (.advance 66554687457 [3, 5, 7, 11, 17, 31, 85121] .tail)))))
theorem ok164 : check row164 [155383, 524287, 33554167, 233803903, 2079833983] 15926986743815781315848959469644852355893605827569186101112818878962419003618754560 7963493375860491661132118772479222869586818871940063807212536315135708473734484165 2079833984 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok165
  apply advance_checked (by decide +kernel)
  apply choose_checked ok168
  apply advance_checked (by decide +kernel)
  decide +kernel

def row170 : Cert := (.advance 81465442289 [3, 5, 7, 17, 31, 281, 20897, 85121] .tail)
theorem ok170 : check row170 [524287, 16248703, 33554167, 233803903, 2147483647, 5091590143] 83731380408248809509757042825694441458112606938499890699704103376576719700977320114341806080 41865690217315618510429925366153383566323244784328320478426481249967854104887249871883047355 5091590144 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row169 : Cert := (.advance 5091590143 [3, 5, 59, 9241] (.choose row170 (.advance 68719476705 [3, 5, 7, 17, 31, 20897, 85121] .tail)))
theorem ok169 : check row169 [155383, 524287, 16248703, 33554167, 233803903, 2147483647] 16445035448683752010530453808988762442327605962641263746562885831640245963398840320 8222517728547582057495927822985689122527481643828046918745572968238000240956796485 2147483648 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok170
  apply advance_checked (by decide +kernel)
  decide +kernel

def row171 : Cert := (.advance 40732721145 [3, 5, 7, 17, 31, 281, 85121] .tail)
theorem ok171 : check row171 [524287, 16248703, 33554167, 233803903, 5091590143] 38990462388959158914981895510896314614504858357133292918887037493557073036663848960 19495231209700391497523671418278038028907628177309384874876526242515249339585424965 5091590144 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row158 : Cert := (.advance 1073733343 [3, 5, 7, 37, 233, 1483] (.choose row159 (.advance 2079833983 [3, 5, 47] (.choose row164 (.advance 2147483647 [3] (.choose row169 (.advance 5091590143 [3, 5, 59] (.choose row171 (.advance 29926899585 [3, 5, 7, 17, 85121] .tail)))))))))
theorem ok158 : check row158 [155383, 524287, 16248703, 33554167, 233803903] 7657816376855481420890639447136205827038551663347177089454087350349987840 3828908192169149522513652846915340968148234585289043143407728575005069755 233803904 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok159
  apply advance_checked (by decide +kernel)
  apply choose_checked ok164
  apply advance_checked (by decide +kernel)
  apply choose_checked ok169
  apply advance_checked (by decide +kernel)
  apply choose_checked ok171
  apply advance_checked (by decide +kernel)
  decide +kernel

def row175 : Cert := (.advance 17179869177 [3, 5, 7, 11, 17, 59, 1447, 9241, 33601, 85121] .tail)
theorem ok175 : check row175 [8191, 524287, 1073733343, 1108813087, 2079833983, 2147483647] 174167255802689935553505412085261416927901186269342187110435075476767847705195266989743983841603747840 87083628116839690065402398191472630224883587770629227540210900174125041057661686553244908861381532485 2147483648 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row174 : Cert := (.advance 2147483647 [3, 5] (.choose row175 (.advance 8319335933 [3, 5, 7, 59, 33601] .tail)))
theorem ok174 : check row174 [8191, 524287, 1073733343, 1108813087, 2079833983] 81102948543936915487752022261387397035910369022443046379105688760414648663809181651912622080 40551474391199259300065067359962359808779297200687473984853538758577117610833982082120557755 2079833984 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok175
  apply advance_checked (by decide +kernel)
  decide +kernel

def row176 : Cert := (.advance 8589934589 [3, 5, 7, 17, 59, 1447, 9241, 33601] .tail)
theorem ok176 : check row176 [8191, 524287, 16248703, 1073733343, 1108813087, 2147483647] 83740941412894008925620773049769253567452615616719429039983931465929853613352279462390005760 41870470830190146991844011133975509344720418375157026915552086242705190502535262475920852795 2147483648 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row173 : Cert := (.advance 2079833983 [3] (.choose row174 (.advance 2147483647 [3, 5] (.choose row176 (.advance 8870504697 [3, 5, 7, 17, 59, 1447, 33601] .tail)))))
theorem ok173 : check row173 [8191, 524287, 16248703, 1073733343, 1108813087] 38994914578690197749818103876788752883417818516827853880815176044558106741566341120 19497457356046701012128364362802297672034574694555067275700696519765018961532172485 1108813088 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok174
  apply advance_checked (by decide +kernel)
  apply choose_checked ok176
  apply advance_checked (by decide +kernel)
  decide +kernel

def row179 : Cert := (.advance 10183180287 [3, 5, 7, 17, 1447] .tail)
theorem ok179 : check row179 [223, 8191, 524287, 1073733343, 2079833983, 2147483647, 5091590143] 799763542340603112138069694956536730646505895694199101350159270350718726682152257387882688133642321920 399881772441939637972705381642256059255279288397694678229787123235615312230401676241450622979113128165 5091590144 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row178 : Cert := (.advance 5091590143 [3, 5, 13, 59, 107, 9241, 19379, 33601] (.choose row179 (.advance 8589934589 [3, 5, 17, 1447] .tail)))
theorem ok178 : check row178 [223, 8191, 155383, 524287, 1073733343, 2079833983, 2147483647] 157075396825303288225170563720169054252632691028753610013696984316952658215011317570003271680 78537698677829268861616888718659784563747296184852143200047656160217236918003373595864592155 2147483648 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok179
  apply advance_checked (by decide +kernel)
  decide +kernel

def row180 : Cert := (.advance 10183180287 [3, 5, 7, 17, 1447] .tail)
theorem ok180 : check row180 [223, 8191, 524287, 1073733343, 2079833983, 5091590143] 372418920668122876499811976662155581007947165376599459606296974397599104178208977630307287040 186209461012924601782872333854962323377952730178668819558087709729421428386039614969627111195 5091590144 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row177 : Cert := (.advance 2147483647 [3, 5] (.choose row178 (.advance 5091590143 [3, 5, 13, 59, 107, 19379, 33601] (.choose row180 (.advance 8319335933 [3, 5] .tail)))))
theorem ok177 : check row177 [223, 8191, 155383, 524287, 1073733343, 2079833983] 73143931490044709399887623135079189321320825735457991256237488387596168655441756160 36571965885535457519419652520715928210161265169742241674005006362787561156223963365 2079833984 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok178
  apply advance_checked (by decide +kernel)
  apply choose_checked ok180
  apply advance_checked (by decide +kernel)
  decide +kernel

def row182 : Cert := (.advance 10183180287 [3, 5, 7, 17, 19, 1447] .tail)
theorem ok182 : check row182 [223, 8191, 524287, 16248703, 1073733343, 2147483647, 5091590143] 384532394649342893003747406291317110551890037630137647250867918480323632735752171163620474880 192266198028527759647008989968145961992043904591636186487768876519802163570284194284871737755 5091590144 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row181 : Cert := (.advance 5091590143 [3, 5, 13, 59, 107, 9241, 19379, 33601] (.choose row182 (.advance 8589934589 [3, 5, 17, 19, 1447] .tail)))
theorem ok181 : check row181 [223, 8191, 155383, 524287, 16248703, 1073733343, 2147483647] 75523045605405055360981429044756417564447629983890872904256277561119348559991275520 37761522948357974234339111055221076539043787796812887829445402498848023158780829285 2147483648 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok182
  apply advance_checked (by decide +kernel)
  decide +kernel

def row183 : Cert := (.advance 10183180287 [3, 5, 7, 17, 19, 1447] .tail)
theorem ok183 : check row183 [223, 8191, 524287, 16248703, 1073733343, 5091590143] 179061849903940638994680441120321448218026215969648979255402422733755611225847234560 89530925321420042295208681497422346607533400505394482516294046787589886392408088165 5091590144 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row172 : Cert := (.advance 1108813087 [3, 5] (.choose row173 (.advance 2079833983 [3, 5, 13] (.choose row177 (.advance 2147483647 [3, 5] (.choose row181 (.advance 5091590143 [3, 5, 13, 59, 107, 19379, 33601] (.choose row183 (.advance 8589866745 [3, 5, 17, 19, 1447] .tail)))))))))
theorem ok172 : check row172 [223, 8191, 155383, 524287, 16248703, 1073733343] 35168158638014018238047803307304353250399059608527865681916604545488650240 17584079395021336911879688486038132116702347953578101370028920410609312155 1073733344 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok173
  apply advance_checked (by decide +kernel)
  apply choose_checked ok177
  apply advance_checked (by decide +kernel)
  apply choose_checked ok181
  apply advance_checked (by decide +kernel)
  apply choose_checked ok183
  apply advance_checked (by decide +kernel)
  decide +kernel

def row186 : Cert := (.advance 8589934589 [3, 5, 7, 59, 1447, 9241, 33601] .tail)
theorem ok186 : check row186 [8191, 524287, 33554167, 1108813087, 2079833983, 2147483647] 162207178137787193049585886833799786446700109435497038183099467456575370826143652841374351360 81103589345124481307462199384705733427972337607317115363354139756955504228633874652102434395 2147483648 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row185 : Cert := (.advance 2147483647 [3] (.choose row186 (.advance 8319335933 [3, 5, 7, 59, 33601] .tail)))
theorem ok185 : check row185 [8191, 524287, 33554167, 1108813087, 2079833983] 75533603382197764259570225530210782981803691683102882552472626537352507387354808320 37766801837315449092899285479264808309840572028028633162091846074465359702286885285 2079833984 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok186
  apply advance_checked (by decide +kernel)
  decide +kernel

def row187 : Cert := (.advance 8589934589 [3, 5, 7, 59, 1447, 9241, 33601] .tail)
theorem ok187 : check row187 [8191, 524287, 16248703, 33554167, 1108813087, 2147483647] 77990445095923191266397677457029082974490001138233655375783814222248697916335063040 38995222699524705913732634392052691749855083316675047983074589351469166867937398565 2147483648 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row184 : Cert := (.advance 2079833983 [3] (.choose row185 (.advance 2147483647 [3] (.choose row187 (.advance 8870504697 [3, 5, 7, 59, 1447, 33601] .tail)))))
theorem ok184 : check row184 [8191, 524287, 16248703, 33554167, 1108813087] 36317131061071153388543835588278753205430694454458381689984264887053844480 18158565609568390773283795064937550022635903833113122645852953194324914395 1108813088 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok185
  apply advance_checked (by decide +kernel)
  apply choose_checked ok187
  apply advance_checked (by decide +kernel)
  decide +kernel

def row190 : Cert := (.advance 10183180287 [3, 5, 7, 1447] .tail)
theorem ok190 : check row190 [223, 8191, 524287, 33554167, 2079833983, 2147483647, 5091590143] 744843723825534016514690350304085118033277632564793574437192173432884214017807625603440967680 372421863443929241911141229822324758760219750759565150460068299504801083773740717523243220155 5091590144 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row189 : Cert := (.advance 5091590143 [3, 5, 13, 59, 107, 9241, 19379, 33601] (.choose row190 (.advance 8589934589 [3, 5, 1447] .tail)))
theorem ok189 : check row189 [223, 8191, 155383, 524287, 33554167, 2079833983, 2147483647] 146289018314498099655896095297352574581713549755192859144082782919473774128235806720 73144509472338579376329276121454844830824347591161787363855437392538192714020406085 2147483648 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok190
  apply advance_checked (by decide +kernel)
  decide +kernel

def row191 : Cert := (.advance 10183180287 [3, 5, 7, 1447] .tail)
theorem ok191 : check row191 [223, 8191, 524287, 33554167, 2079833983, 5091590143] 346844887279688388348878524407784043826757759118822205083999863561654563070185308160 173422444433603289697665963098402471215753919433485283466779432711927460732715287365 5091590144 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row188 : Cert := (.advance 2147483647 [3] (.choose row189 (.advance 5091590143 [3, 5, 13, 59, 107, 19379, 33601] (.choose row191 (.advance 8319335933 [3, 5] .tail)))))
theorem ok188 : check row188 [223, 8191, 155383, 524287, 33554167, 2079833983] 68121132587314629767041697770986973578908271042254222158381148669623664640 34060566456242998052654915570332557149770159619363000142955424979093306555 2079833984 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok189
  apply advance_checked (by decide +kernel)
  apply choose_checked ok191
  apply advance_checked (by decide +kernel)
  decide +kernel

def row193 : Cert := (.advance 10183180287 [3, 5, 7, 19, 1447] .tail)
theorem ok193 : check row193 [223, 8191, 524287, 16248703, 33554167, 2147483647, 5091590143] 358126528153476896218794716215236685945640184598884587913913120016065769804157419520 179063264899027876837581814731952458322833236810115699729899210664450944195261145285 5091590144 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row192 : Cert := (.advance 5091590143 [3, 5, 13, 59, 107, 9241, 19379, 33601] (.choose row193 (.advance 8589934589 [3, 5, 19, 1447] .tail)))
theorem ok192 : check row192 [223, 8191, 155383, 524287, 16248703, 33554167, 2147483647] 70336872769599912286026044325541982576679326803034322927999037311371182080 35168436553206650521552361865343578642172973664293563648274823574001671995 2147483648 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok193
  apply advance_checked (by decide +kernel)
  decide +kernel

def row194 : Cert := .tail
theorem ok194 : check row194 [223, 8191, 524287, 16248703, 33554167, 5091590143] 166765660118999376994927747275324857768435117136167636101093664772839178240 83382830481236198599831207344207756997570858247432186257714124825859940155 5091590144 = true := by
  decide +kernel

def row156 : Cert := (.advance 116916223 [3, 5, 11, 17, 23, 31] (.choose row157 (.advance 233803903 [3, 7, 2239] (.choose row158 (.advance 1073733343 [3, 5, 7, 13, 19, 31, 37, 113, 233, 1483] (.choose row172 (.advance 1108813087 [3, 5] (.choose row184 (.advance 2079833983 [3, 5, 13] (.choose row188 (.advance 2147483647 [3] (.choose row192 (.advance 5091590143 [3, 5, 13, 59, 107, 19379, 33601] (.choose row194 (.advance 8589866753 [3, 5, 19, 1447] .tail)))))))))))))))
theorem ok156 : check row156 [223, 8191, 155383, 524287, 16248703, 33554167] 32753158719092566653166918235617681674975588360351660721003560960 16376579445592700488467264153906536659262846374677685100097446085 33554168 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok157
  apply advance_checked (by decide +kernel)
  apply choose_checked ok158
  apply advance_checked (by decide +kernel)
  apply choose_checked ok172
  apply advance_checked (by decide +kernel)
  apply choose_checked ok184
  apply advance_checked (by decide +kernel)
  apply choose_checked ok188
  apply advance_checked (by decide +kernel)
  apply choose_checked ok192
  apply advance_checked (by decide +kernel)
  apply choose_checked ok194
  apply advance_checked (by decide +kernel)
  decide +kernel

def row195 : Cert := (.advance 935329785 [3, 5, 7, 17, 37, 229, 233, 1483, 2239] .tail)
theorem ok195 : check row195 [8191, 155383, 524287, 4194271, 16248703, 116916223] 114125185327467502682724653516223726634263173602476672454785761280 57062594176101362834662162348361768635533403715745879916696198365 116916224 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row196 : Cert := (.advance 935215613 [3, 5, 7, 37, 233, 1483] .tail)
theorem ok196 : check row196 [155383, 524287, 4194271, 16248703, 233803903] 228222508060860916619677157458835093960266029047335552753210490880 114111257542741249470256640461834173029782994919499659860658396765 233803904 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row154 : Cert := (.advance 16777183 [3, 1531] (.choose row155 (.advance 33554167 [3, 5, 7] (.choose row156 (.advance 116916223 [3, 5, 11, 23, 31] (.choose row195 (.advance 233803903 [3, 7, 229, 2239] (.choose row196 (.advance 1039916993 [3, 5, 7, 13, 31, 37, 113, 233, 1483] .tail)))))))))
theorem ok154 : check row154 [223, 8191, 155383, 524287, 4194271, 16248703] 976127875353445409618468806486803120106437696811664670720 488063954786679713684063864673098177620169988862417150755 16248704 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok155
  apply advance_checked (by decide +kernel)
  apply choose_checked ok156
  apply advance_checked (by decide +kernel)
  apply choose_checked ok195
  apply advance_checked (by decide +kernel)
  apply choose_checked ok196
  apply advance_checked (by decide +kernel)
  decide +kernel

def row199 : Cert := .over
theorem ok199 : check row199 [8191, 126943, 155383, 16777183, 33554167, 116916223] 3953923940193272546167823063568980813252967142978991442988823511658659840 1976961967407404256178928010142014538767584343414922483170113348447209755 116916224 = true := by
  decide +kernel

def row201 : Cert := .over
theorem ok201 : check row201 [155383, 16777183, 33554167, 233803903, 259979263] 2055625510283484051309819230116198371553567301591706334565690928462307366231080960 1027812754185155240740808293638070042670268568011431820192133118152790924900260965 259979264 = true := by
  decide +kernel

def row205 : Cert := (.advance 40732721145 [3, 5, 7, 11, 17, 31, 281, 33773, 85121] .tail)
theorem ok205 : check row205 [16777183, 233803903, 1073733343, 2147483647, 4159668223, 5091590143] 386139050221528201898498281219393407825465101301013158697128332663318335392504845539561568369398602816112558080 193069525319657972326517040361401804665024465970017457549850486558365263973789408059533958091820100321481996795 5091590144 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row204 : Cert := (.advance 5091590143 [3, 9241] (.choose row205 (.advance 33277345785 [3, 5, 7, 11, 17, 85121] .tail)))
theorem ok204 : check row204 [155383, 16777183, 233803903, 1073733343, 2147483647, 4159668223] 75838596450376073690997049981600680823665507767353624348819607712579925874038467291754103994392248320 37919298273662710311071682102869882287189522114293530155781528811551331494081221073558425673112962565 4159668224 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok205
  apply advance_checked (by decide +kernel)
  decide +kernel

def row206 : Cert := (.advance 20366360573 [3, 5, 7, 17, 85121] .tail)
theorem ok206 : check row206 [126943, 16777183, 233803903, 1073733343, 2147483647, 5091590143] 92829290565441067710139153929646050498441171182457545608601002853279082911903131036722213441943633920 46414645344097668514106645461998377428051060689129739170029591698608233922551810223912167547844380165 5091590144 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row203 : Cert := (.advance 4159668223 [3, 5] (.choose row204 (.advance 5091590143 [3, 9241] (.choose row206 (.advance 17179869177 [3, 5, 7, 17, 85121] .tail)))))
theorem ok203 : check row203 [126943, 155383, 16777183, 233803903, 1073733343, 2147483647] 18231885902056037075661986733872908231169906825567448032321629628262373137295304466030919680 9115942964873020910415932011909855217121128103560659904048681339158652291890064298899356155 2147483648 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok204
  apply advance_checked (by decide +kernel)
  apply choose_checked ok206
  apply advance_checked (by decide +kernel)
  decide +kernel

def row208 : Cert := (.advance 20366360573 [3, 5, 7, 17, 85121] .tail)
theorem ok208 : check row208 [16777183, 233803903, 1073733343, 4159668223, 5091590143] 179810007205944602330447305561692178168084985251078921694833940203915506318446642504800841384287272960 89905003742111369999418226238721996035308792258299072183738257150213942455129395478713956461536724485 5091590144 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row207 : Cert := (.advance 5091590143 [3] (.choose row208 (.advance 16638672893 [3, 5, 7, 17, 85121] .tail)))
theorem ok207 : check row207 [155383, 16777183, 233803903, 1073733343, 4159668223] 35315098450694267494136956511810738976889060701873909844467233732612769060786099774648483840 17657549256142349712184645149416535830407430392085090534699437835370548688551303819804326395 4159668224 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok208
  apply advance_checked (by decide +kernel)
  decide +kernel

def row209 : Cert := (.advance 20366360573 [3, 5, 7, 17, 85121] .tail)
theorem ok209 : check row209 [126943, 16777183, 233803903, 1073733343, 5091590143] 43227006944567462294427284006795869440977075687822674218845089363529851153447819425129431040 21613503510929258551930963999558864826154860442171152500529188755497998873726375912147827195 5091590144 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row202 : Cert := (.advance 2147483647 [3, 5, 17, 47] (.choose row203 (.advance 4159668223 [3, 5] (.choose row207 (.advance 5091590143 [3] (.choose row209 (.advance 17179733489 [3, 5, 7, 17, 85121] .tail)))))))
theorem ok202 : check row202 [126943, 155383, 16777183, 233803903, 1073733343] 8489883459199237206793384036921387645960742060824971661121412007260310061879132160 4244941738023405265267629771110361902151019315101056927419145715691986497296975365 1073733344 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok203
  apply advance_checked (by decide +kernel)
  apply choose_checked ok207
  apply advance_checked (by decide +kernel)
  apply choose_checked ok209
  apply advance_checked (by decide +kernel)
  decide +kernel

def row212 : Cert := (.advance 20366360573 [3, 5, 7, 17, 85121] .tail)
theorem ok212 : check row212 [16777183, 33554167, 233803903, 2147483647, 4159668223, 5091590143] 359622854574895461101092787912334226462715775827683673663699068903385322634168698722614660991098552320 179811427649460609445297853958328464300120431269886956979644141085749317159641756658695806275078206565 5091590144 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row211 : Cert := (.advance 5091590143 [3, 5, 9241] (.choose row212 (.advance 16638672893 [3, 5, 7, 85121] .tail)))
theorem ok211 : check row211 [155383, 16777183, 33554167, 233803903, 2147483647, 4159668223] 70630754715927005514506076456167762285368226179770779614365415211115885653299100015426273280 35315377435999684989824966349089042201038849656262868010592764847716321215221143666727340955 4159668224 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok212
  apply advance_checked (by decide +kernel)
  decide +kernel

def row213 : Cert := (.advance 20366360573 [3, 5, 7, 17, 85121] .tail)
theorem ok213 : check row213 [126943, 16777183, 33554167, 233803903, 2147483647, 5091590143] 86454696675081618504844675783530524780313771444595787470116046664635463636959691024294215680 43227348434962095159697993528732559279432808569426849930681152088063855461878685669084384155 5091590144 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row210 : Cert := (.advance 4159668223 [3, 5] (.choose row211 (.advance 5091590143 [3, 5, 9241] (.choose row213 (.advance 17179869177 [3, 5, 7, 17, 85121] .tail)))))
theorem ok210 : check row210 [126943, 155383, 16777183, 33554167, 233803903, 2147483647] 16979901019126809454528764949924949179160358482419866093235183751788538232538398720 8489950530364614848712891289909263083321356914926930702615501565139206347520554085 2147483648 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok211
  apply advance_checked (by decide +kernel)
  apply choose_checked ok213
  apply advance_checked (by decide +kernel)
  decide +kernel

def row215 : Cert := (.advance 10183180287 [3, 5, 7] .tail)
theorem ok215 : check row215 [16777183, 33554167, 233803903, 4159668223, 5091590143] 167462441406629728666084254119700857653615891853200119763472615230542292182412323878432931840 83731220910880635658362177022123076637388909192418617276504057628220587404380712687539178395 5091590144 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row214 : Cert := (.advance 5091590143 [3, 5] (.choose row215 (.advance 8319336447 [3, 5] .tail)))
theorem ok214 : check row214 [155383, 16777183, 33554167, 233803903, 4159668223] 32890008164535744820957107681859173944857076825467301353051054855396917859697295360 16445004126264103276696554210868476150514244011965166787876715713922417223986033765 4159668224 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok215
  apply advance_checked (by decide +kernel)
  decide +kernel

def row216 : Cert := (.advance 10183180287 [3, 5, 7] .tail)
theorem ok216 : check row216 [126943, 16777183, 33554167, 233803903, 5091590143] 40258605347518631492203416201998724034202178681546723223345375929323706606849884160 20129302728498074174018608267768829850108194360293002934648727543052557392479499365 5091590144 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row200 : Cert := (.advance 259979263 [] (.choose row201 (.advance 1073733343 [3, 5, 37, 233, 1483] (.choose row202 (.advance 2147483647 [3, 5, 17, 47] (.choose row210 (.advance 4159668223 [3, 5] (.choose row214 (.advance 5091590143 [3, 5] (.choose row216 (.advance 14963449793 [3, 5, 7, 85121] .tail)))))))))))
theorem ok200 : check row200 [126943, 155383, 16777183, 33554167, 233803903] 7906882566924583844155429373460332480799573698276591530644886080077168640 3953441294989574767510623697852663128252150510986839054898517495038790555 233803904 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok201
  apply advance_checked (by decide +kernel)
  apply choose_checked ok202
  apply advance_checked (by decide +kernel)
  apply choose_checked ok210
  apply advance_checked (by decide +kernel)
  apply choose_checked ok214
  apply advance_checked (by decide +kernel)
  apply choose_checked ok216
  apply advance_checked (by decide +kernel)
  decide +kernel

def row221 : Cert := .tail
theorem ok221 : check row221 [8191, 16777183, 1073733343, 1108813087, 2147483647, 33277345663] 748041284088130210255470943407128914249344996637721766418236945095187183592812792301871834367026611248861020160 374020642424623700316969505169299510883197780580104308199876636789931518537371074073410912040446334543790528155 33277345664 = true := by
  decide +kernel

def row220 : Cert := (.advance 33277345663 [3, 5, 7, 17, 9241, 33601, 85121] (.choose row221 (.advance 34359738353 [3, 5, 33773] .tail)))
theorem ok220 : check row220 [8191, 16777183, 259979263, 1073733343, 1108813087, 2147483647] 22478994918677484163884512378851518794300943095727605398060060403956718162628416789759011302345277440 11239497471112460353114357261809217240849194847037470225284916132162350178889959684865713925629523685 2147483648 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok221
  apply advance_checked (by decide +kernel)
  decide +kernel

def row219 : Cert := (.advance 2147483647 [3, 5, 17, 4021] (.choose row220 (.advance 17741009393 [3, 5, 7, 17, 33601, 85121] .tail)))
theorem ok219 : check row219 [8191, 16777183, 259979263, 1073733343, 1108813087] 10467597711215486826321348724351971780090100642166848014136804455871096887918383250832097280 5233798863527485736013317014008077911500480379228457158670468856968367023327540004715907355 1108813088 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok220
  apply advance_checked (by decide +kernel)
  decide +kernel

def row223 : Cert := (.advance 20366360573 [3, 5, 7, 17, 85121] .tail)
theorem ok223 : check row223 [223, 8191, 16777183, 259979263, 1073733343, 2147483647, 5091590143] 103221931823882259120258926797954956257238411345403892052078483648662239455298200864184877011666206720 51610966002414823931813280253976909320203051889720684863017555947280686674065568106998411809323384965 5091590144 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row222 : Cert := (.advance 5091590143 [3, 5, 13, 9241, 19379, 33601] (.choose row223 (.advance 17179869177 [3, 5, 7, 17, 227, 85121] .tail)))
theorem ok222 : check row222 [223, 8191, 155383, 16777183, 259979263, 1073733343, 2147483647] 20273024517796352133141949690669162442553115945658467370165151228767528908017738684699770880 10136512278658251760979041602716236015032887907317304440585950742987893845890330553850789755 2147483648 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok223
  apply advance_checked (by decide +kernel)
  decide +kernel

def row224 : Cert := (.advance 20366360573 [3, 5, 7, 17, 85121] .tail)
theorem ok224 : check row224 [223, 8191, 16777183, 259979263, 1073733343, 5091590143] 48066457651500710807861260510028785214404767074344629446081111044000014409096073761668464640 24033228879071796690525988556678825000711659384161394204562041047887284179196158557289545595 5091590144 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row218 : Cert := (.advance 1108813087 [3] (.choose row219 (.advance 2147483647 [3, 5, 13, 17, 4021] (.choose row222 (.advance 5091590143 [3, 5, 13, 19379, 33601] (.choose row224 (.advance 17179733489 [3, 5, 7, 17, 227, 85121] .tail)))))))
theorem ok218 : check row218 [223, 8191, 155383, 16777183, 259979263, 1073733343] 9440362694578409256945340750119258855727089543667839546764805553838391279809986560 4720181358688712641442080142050197421146130807913576834136400174873086633516204165 1073733344 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok219
  apply advance_checked (by decide +kernel)
  apply choose_checked ok222
  apply advance_checked (by decide +kernel)
  apply choose_checked ok224
  apply advance_checked (by decide +kernel)
  decide +kernel

def row226 : Cert := (.advance 17179869177 [3, 5, 7, 17, 9241, 33601, 85121] .tail)
theorem ok226 : check row226 [8191, 16777183, 33554167, 259979263, 1108813087, 2147483647] 20935360761859216475896749629907664294628576884101687539713827126855732779244319332378869760 10467680401643688504804453354681020873214323611665536426659068677317167172007956993159812795 2147483648 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row225 : Cert := (.advance 2147483647 [3, 17, 4021] (.choose row226 (.advance 17741009393 [3, 5, 7, 17, 33601, 85121] .tail)))
theorem ok225 : check row225 [8191, 16777183, 33554167, 259979263, 1108813087] 9748787042619295639869174747684814173089608961763646239281551505837465067973509120 4874393533225209469920798588824374350737174024061630689874617088209737213429852485 1108813088 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok226
  apply advance_checked (by decide +kernel)
  decide +kernel

def row228 : Cert := (.advance 10183180287 [3, 5, 7] .tail)
theorem ok228 : check row228 [223, 8191, 16777183, 33554167, 259979263, 2147483647, 5091590143] 96133674529792994041785971394732951738563509996951246819134345192377894017695887876035706880 48066837393923440758617924612570133551494872307155953582990815203994914661102750263571177755 5091590144 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row227 : Cert := (.advance 5091590143 [3, 5, 13, 9241, 19379, 33601] (.choose row228 (.advance 17179869177 [3, 5, 7, 17, 227, 85121] .tail)))
theorem ok227 : check row227 [223, 8191, 155383, 16777183, 33554167, 259979263, 2147483647] 18880874503042677356904313191068379862619890796330217505255337612731833824858603520 9440437278716650378788732094646553241136414916489469993655539057789969223196909285 2147483648 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok228
  apply advance_checked (by decide +kernel)
  decide +kernel

def row229 : Cert := (.advance 10183180287 [3, 5, 7] .tail)
theorem ok229 : check row229 [223, 8191, 16777183, 33554167, 259979263, 5091590143] 44765730635166631099668318123897980776877845636080599771409456242051857531860418560 22382865388089002178379766080039506606540819124177458094045647093113773387957608165 5091590144 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row217 : Cert := (.advance 1073733343 [3, 5, 7, 19, 31, 37, 233, 1483] (.choose row218 (.advance 1108813087 [3] (.choose row225 (.advance 2147483647 [3, 5, 13, 17, 4021] (.choose row227 (.advance 5091590143 [3, 5, 13, 19379, 33601] (.choose row229 (.advance 8319336417 [3, 5, 7] .tail)))))))))
theorem ok217 : check row217 [223, 8191, 155383, 16777183, 33554167, 259979263] 8792092326582724860359129119230611185831898262878049865949590510098186240 4396046178002234807606305415859845772849517264095594760845943269615952155 259979264 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok218
  apply advance_checked (by decide +kernel)
  apply choose_checked ok225
  apply advance_checked (by decide +kernel)
  apply choose_checked ok227
  apply advance_checked (by decide +kernel)
  apply choose_checked ok229
  apply advance_checked (by decide +kernel)
  decide +kernel

def row233 : Cert := (.advance 8319336447 [3, 5, 9241, 33601] .tail)
theorem ok233 : check row233 [8191, 16777183, 1073733343, 1108813087, 2147483647, 4159668223] 359663918698839746622152198061624300708815089531641686368960966463307490602054668636144180837524439040 179831960186283633668879009734776778889722959712971840321073287895949594703354977642532220881977478885 4159668224 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row232 : Cert := (.advance 4159668223 [3, 5, 7] (.choose row233 (.advance 8589934589 [3, 5, 17, 53, 9241, 33601] .tail)))
theorem ok232 : check row232 [8191, 126943, 16777183, 1073733343, 1108813087, 2147483647] 86464568646049725580746749013227142585883092182796568721957995865226844255657315768687656960 43232284534603286236388620202409056144024821114434308652090132789407708178978719871460339995 2147483648 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok233
  apply advance_checked (by decide +kernel)
  decide +kernel

def row234 : Cert := (.advance 8319336447 [3, 5, 33601] .tail)
theorem ok234 : check row234 [8191, 16777183, 1073733343, 1108813087, 4159668223] 167481563379447789221141579589631548481441610274669568226188871293937550206694132013313556480 83740782118413790961398184623650723841680997775240260221210097948629265954710656589475868955 4159668224 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row231 : Cert := (.advance 2147483647 [3, 5, 17] (.choose row232 (.advance 4159668223 [3, 5, 7] (.choose row234 (.advance 4435252349 [3, 33601] .tail)))))
theorem ok231 : check row231 [8191, 126943, 16777183, 1073733343, 1108813087] 40263202342227904862140654126753631320727566342240464278477242153709216162402795520 20131601279012340826634765150511554113838996378832173082475692905431334434268090085 1108813088 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok232
  apply advance_checked (by decide +kernel)
  apply choose_checked ok234
  apply advance_checked (by decide +kernel)
  decide +kernel

def row237 : Cert := .tail
theorem ok237 : check row237 [223, 8191, 16777183, 1073733343, 2147483647, 4159668223, 5091590143] 1651550909182116145924142828767279300115814581526462272833255738378595831284771213826958032186659307520 825775459016430415733979600680155474842626840023356913549259639854537689106881197186575444344999237765 5091590144 = true := by
  decide +kernel

def row236 : Cert := (.advance 5091590143 [3, 9241, 19379, 33601] (.choose row237 (.advance 8319336447 [3, 5, 7] .tail)))
theorem ok236 : check row236 [223, 8191, 155383, 16777183, 1073733343, 2147483647, 4159668223] 324368392284741634130271195050706599080849855130535477922642419660280462528283818955196334080 162184197043377459404823032842483738550718386058309429315991909731084906200565954938564159355 4159668224 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok237
  apply advance_checked (by decide +kernel)
  decide +kernel

def row238 : Cert := .tail
theorem ok238 : check row238 [223, 8191, 126943, 16777183, 1073733343, 2147483647, 5091590143] 397039095486793358720559062733383829632037158722796799871233128995481114429565432049937940480 198519548854997807774434995047958533985855063716065249646536446821455473831640057026388338555 5091590144 = true := by
  decide +kernel

def row235 : Cert := (.advance 4159668223 [3, 5, 13, 197] (.choose row236 (.advance 5091590143 [3, 9241, 19379, 33601] (.choose row238 (.advance 8589934589 [3, 5, 7, 17, 53] .tail)))))
theorem ok235 : check row235 [223, 8191, 126943, 155383, 16777183, 1073733343, 2147483647] 77979390378597087393639016112720291578920370917191562516944240709780334280882257920 38989695415277224479934930820679478636082170551107779856218573644421377738463434885 2147483648 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok236
  apply advance_checked (by decide +kernel)
  apply choose_checked ok238
  apply advance_checked (by decide +kernel)
  decide +kernel

def row239 : Cert := .tail
theorem ok239 : check row239 [223, 8191, 155383, 16777183, 1073733343, 4159668223] 151045803113254548111125452001908141691633432698685432748236888861414260476959784960 75522902011359278772111195891441281159482741364181121196678388364502831625318520965 4159668224 = true := by
  decide +kernel

def row230 : Cert := (.advance 1108813087 [3] (.choose row231 (.advance 2147483647 [3, 5, 13, 17] (.choose row235 (.advance 4159668223 [3, 5, 13, 197] (.choose row239 (.advance 4294933373 [3, 33601] .tail)))))))
theorem ok230 : check row230 [223, 8191, 126943, 155383, 16777183, 1073733343] 36311983307170256689954090915955738899726593362722342143274955782005719040 18155991767269194241242541494742976562504259456699732371102229699270616955 1073733344 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok231
  apply advance_checked (by decide +kernel)
  apply choose_checked ok235
  apply advance_checked (by decide +kernel)
  apply choose_checked ok239
  apply advance_checked (by decide +kernel)
  decide +kernel

def row242 : Cert := (.advance 8319336447 [3, 5, 9241, 33601] .tail)
theorem ok242 : check row242 [8191, 16777183, 33554167, 1108813087, 2147483647, 4159668223] 334965772189747463614347994078522628714057230145627000635421234029691724467909109318061916160 167482887030251824515501713105296366762564958097768451548470994903200649421720507791413739195 4159668224 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row241 : Cert := (.advance 4159668223 [3, 5, 7] (.choose row242 (.advance 4294967295 [3, 5, 9241, 33601] .tail)))
theorem ok241 : check row241 [8191, 126943, 16777183, 33554167, 1108813087, 2147483647] 80527040656054847804695491521614832691535648335790686520728926776466806134370467840 40263520562575363962026668852742385354074657914795059737741731644639546393390448965 2147483648 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok242
  apply advance_checked (by decide +kernel)
  decide +kernel

def row243 : Cert := .tail
theorem ok243 : check row243 [8191, 16777183, 33554167, 1108813087, 4159668223] 155980592681908730237906795962957026769433743388218339828504824093399441087576145920 77990296812840793900351276158191097397709291193391076634573783510259554224079503685 4159668224 = true := by
  decide +kernel

def row240 : Cert := (.advance 2147483647 [3, 5, 17] (.choose row241 (.advance 4159668223 [3, 5, 7] (.choose row243 (.advance 4435252349 [3, 5, 33601] .tail)))))
theorem ok240 : check row240 [8191, 126943, 16777183, 33554167, 1108813087] 37498325414981156496654959172762386822856798924408241417598410871097262080 18749162825441233249133407185727633787226999039771994006593583920613457595 1108813088 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok241
  apply advance_checked (by decide +kernel)
  apply choose_checked ok243
  apply advance_checked (by decide +kernel)
  decide +kernel

def row245 : Cert := .tail
theorem ok245 : check row245 [223, 8191, 155383, 16777183, 33554167, 2147483647, 4159668223] 302093992048682837710469011057094077801918252741283480084085401803709341197737656320 151046997004150461037534374903437955871245013631200450963356094392129635300490016485 4159668224 = true := by
  decide +kernel

def row244 : Cert := (.advance 4159668223 [3, 5, 13, 197] (.choose row245 (.advance 4294967295 [3, 5, 9241, 33601] .tail)))
theorem ok244 : check row244 [223, 8191, 126943, 155383, 16777183, 33554167, 2147483647] 72624540175029795287459207481518140856879611738304703813821619299344711680 36312270331794310759272873600870824997824595404324497964499341848622631195 2147483648 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok245
  apply advance_checked (by decide +kernel)
  decide +kernel

def row246 : Cert := .tail
theorem ok246 : check row246 [223, 8191, 155383, 16777183, 33554167, 4159668223] 140673477225323597765746065907689778973310372206048797855193448161570979840 70336739101674035256359917186106496051583210789963445511329704850660329755 4159668224 = true := by
  decide +kernel

def row198 : Cert := (.advance 116916223 [3, 5, 11, 17, 23, 31, 59] (.choose row199 (.advance 233803903 [3, 7, 19, 3041] (.choose row200 (.advance 259979263 [3] (.choose row217 (.advance 1073733343 [3, 5, 7, 19, 31, 37, 233, 1483] (.choose row230 (.advance 1108813087 [3] (.choose row240 (.advance 2147483647 [3, 5, 13, 17] (.choose row244 (.advance 4159668223 [3, 5, 13, 197] (.choose row246 (.advance 4294933377 [5, 33601] .tail)))))))))))))))
theorem ok198 : check row198 [223, 8191, 126943, 155383, 16777183, 33554167] 33818436868037001829342547562680272784493682784170240077107036160 16909218555643935368823264245732728970962261955852974169120339685 33554168 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok199
  apply advance_checked (by decide +kernel)
  apply choose_checked ok200
  apply advance_checked (by decide +kernel)
  apply choose_checked ok217
  apply advance_checked (by decide +kernel)
  apply choose_checked ok230
  apply advance_checked (by decide +kernel)
  apply choose_checked ok240
  apply advance_checked (by decide +kernel)
  apply choose_checked ok244
  apply advance_checked (by decide +kernel)
  apply choose_checked ok246
  apply advance_checked (by decide +kernel)
  decide +kernel

def row248 : Cert := (.advance 1039917053 [3, 5, 7, 17, 37, 233, 1483] .tail)
theorem ok248 : check row248 [8191, 155383, 4194271, 16777183, 116916223, 259979263] 30635187732368360744457042134046919150539743487243103831706758361194168320 15317594242932836904115691508800604858528644322815418137982563297004744195 259979264 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row247 : Cert := (.advance 259979263 [3, 5, 7, 19, 229] (.choose row248 (.advance 935329785 [3, 5, 7, 17, 37, 233, 1483] .tail)))
theorem ok247 : check row247 [8191, 126943, 155383, 4194271, 16777183, 116916223] 117837043081898873074958171025697338502118936251943169712591994880 58918523216726085203632920171793105123652282693083171552734816765 116916224 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok248
  apply advance_checked (by decide +kernel)
  decide +kernel

def row250 : Cert := (.advance 1039917053 [3, 5, 7, 37, 233, 1483] .tail)
theorem ok250 : check row250 [155383, 4194271, 16777183, 233803903, 259979263] 61262896170856748744591707060541580752458749732423892452517103939585310720 30631448969815142206951771255059618755258283360496829505322934053251595395 259979264 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row249 : Cert := (.advance 259979263 [] (.choose row250 (.advance 935215613 [3, 5, 7, 37, 233, 1483] .tail)))
theorem ok249 : check row249 [126943, 155383, 4194271, 16777183, 233803903] 235645317354451579432857026091671606364955128622965454862265876480 117822662532184892788744351718004596217577104834306840485669559165 233803904 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok250
  apply advance_checked (by decide +kernel)
  decide +kernel

def row251 : Cert := (.advance 1039917053 [3, 5, 7, 31, 37, 233, 1483] .tail)
theorem ok251 : check row251 [223, 8191, 155383, 4194271, 16777183, 259979263] 262026831557341098737990735435031832284796877183128184431501639680 131013420121627063714807922838908376800101080265100747720721043965 259979264 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row197 : Cert := (.advance 33554167 [3, 5, 7] (.choose row198 (.advance 116916223 [3, 5, 11, 23, 31, 59] (.choose row247 (.advance 233803903 [3, 7, 19, 229, 3041] (.choose row249 (.advance 259979263 [3] (.choose row251 (.advance 1073739713 [3, 5, 7, 19, 31, 37, 233, 1483] .tail)))))))))
theorem ok197 : check row197 [223, 8191, 126943, 155383, 4194271, 16777183] 1007875887968284650340385360253315557831554124190182277120 503937962627531041638532234930246635863803799863455831555 16777184 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok198
  apply advance_checked (by decide +kernel)
  apply choose_checked ok247
  apply advance_checked (by decide +kernel)
  apply choose_checked ok249
  apply advance_checked (by decide +kernel)
  apply choose_checked ok251
  apply advance_checked (by decide +kernel)
  decide +kernel

def row254 : Cert := (.advance 519958527 [3, 5, 7, 37] .tail)
theorem ok254 : check row254 [8191, 155383, 524287, 33554167, 116916223, 259979263] 61270010264143673592905499549202586385154257332330679738061661407952240640 30635006798555334305196581583855732224180990687849709356850668670405978555 259979264 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row253 : Cert := (.advance 259979263 [3, 5, 7] (.choose row254 (.advance 467664893 [3, 5, 7, 37] .tail)))
theorem ok253 : check row253 [8191, 126943, 155383, 524287, 33554167, 116916223] 235672681434099581083918675718701112967049007925226989403515125760 117836347580365801349304469656319212752676318987217489561275772485 116916224 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok254
  apply advance_checked (by decide +kernel)
  decide +kernel

def row256 : Cert := (.advance 519958527 [3, 5, 7, 37] .tail)
theorem ok256 : check row256 [155383, 524287, 33554167, 233803903, 259979263] 122525062029687702734250231154179293232616826613554833431265397605599805440 61262534609365305292360957953314930323539331245980437847768193155715767355 259979264 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row255 : Cert := (.advance 259979263 [] (.choose row256 (.advance 467607807 [3, 5, 7, 37] .tail)))
theorem ok255 : check row255 [126943, 155383, 524287, 33554167, 233803903] 471287825592458415199799285354463089920190044901253483936570408960 235643927528809500826844631655544505192090383170216302397042310085 233803904 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok256
  apply advance_checked (by decide +kernel)
  decide +kernel

def row257 : Cert := (.advance 519958527 [3, 5, 7, 31, 37] .tail)
theorem ok257 : check row257 [223, 8191, 155383, 524287, 33554167, 259979263] 524050539505481066450670691769882906799609413765626571536056975360 262025286247532425890943993151880489880185324562269766077293385285 259979264 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row252 : Cert := (.advance 116916223 [3, 5, 11, 17, 23, 31, 59] (.choose row253 (.advance 233803903 [3, 7, 3041] (.choose row255 (.advance 259979263 [3, 13] (.choose row257 (.advance 536866673 [3, 5, 7, 31, 37] .tail)))))))
theorem ok252 : check row252 [223, 8191, 126943, 155383, 524287, 33554167] 2015739761096796806266328578304933222672749061115991818240 1007869947871697851112625060222131985504495120298382283195 33554168 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok253
  apply advance_checked (by decide +kernel)
  apply choose_checked ok255
  apply advance_checked (by decide +kernel)
  apply choose_checked ok257
  apply advance_checked (by decide +kernel)
  decide +kernel

def row259 : Cert := (.advance 519958527 [3, 5, 7, 37] .tail)
theorem ok259 : check row259 [8191, 155383, 524287, 4194271, 116916223, 259979263] 1826002965239480042923594456259579626148210777639626759276572180480 913001559494990124630320329032627519085214980537281982200621123165 259979264 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row258 : Cert := (.advance 259979263 [3, 5, 7, 229] (.choose row259 (.advance 467664893 [3, 7, 37] .tail)))
theorem ok258 : check row258 [8191, 126943, 155383, 524287, 4194271, 116916223] 7023648490825329988331663467820185944322893296750108344320 3511824554618381715430589281394445368072356526902232129955 116916224 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok259
  apply advance_checked (by decide +kernel)
  decide +kernel

def row261 : Cert := .tail
theorem ok261 : check row261 [155383, 524287, 4194271, 233803903, 259979263] 3651560128973774665914834519341361503364256464757368844051367854080 1825780226025736394897270373402949634349120669453079787311310489565 259979264 = true := by
  decide +kernel

def row260 : Cert := (.advance 259979263 [] (.choose row261 (.advance 467607807 [3, 5, 7, 37] .tail)))
theorem ok260 : check row260 [126943, 155383, 524287, 4194271, 233803903] 14045582223718329573834144400614048601061723387128939806720 7022791760224877608400906857724839516716072348636051742755 233803904 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok261
  apply advance_checked (by decide +kernel)
  decide +kernel

def row262 : Cert := .tail
theorem ok262 : check row262 [223, 8191, 155383, 524287, 4194271, 259979263] 15618046005655126553895500903788849921703003148986634731520 7809023727143410411319225810370452345909386591604844968355 259979264 = true := by
  decide +kernel

def row153 : Cert := (.advance 16248703 [3, 5, 7, 17, 37, 47] (.choose row154 (.advance 16777183 [3, 1531] (.choose row197 (.advance 33554167 [3, 5, 7] (.choose row252 (.advance 116916223 [3, 5, 11, 23, 31, 59] (.choose row258 (.advance 233803903 [3, 7, 229, 3041] (.choose row260 (.advance 259979263 [3, 13] (.choose row262 (.advance 268433345 [3, 7] .tail)))))))))))))
theorem ok153 : check row153 [223, 8191, 126943, 155383, 524287, 4194271] 60074198862472072210711008489464951795936321863680 30037102332824946931706725433599111117987078037085 4194272 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok154
  apply advance_checked (by decide +kernel)
  apply choose_checked ok197
  apply advance_checked (by decide +kernel)
  apply choose_checked ok252
  apply advance_checked (by decide +kernel)
  apply choose_checked ok258
  apply advance_checked (by decide +kernel)
  apply choose_checked ok260
  apply advance_checked (by decide +kernel)
  apply choose_checked ok262
  apply advance_checked (by decide +kernel)
  decide +kernel

def row266 : Cert := (.advance 233832447 [3, 5, 7, 19, 31, 2239] .tail)
theorem ok266 : check row266 [8191, 155383, 16248703, 16777183, 67108351, 116916223] 30635187732368360744457042134046919150539743487243103831706758361194168320 15317596782930842480457289536440649477635172424783674487708040597265967395 116916224 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row265 : Cert := (.advance 116916223 [3, 5, 23] (.choose row266 (.advance 134216703 [3, 31, 2239] .tail)))
theorem ok265 : check row265 [223, 8191, 155383, 16248703, 16777183, 67108351] 262026831557341098737990735435031832284796877183128184431501639680 131013441846567712681389729263154947090919729974373825672661702365 67108352 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok266
  apply advance_checked (by decide +kernel)
  decide +kernel

def row267 : Cert := .tail
theorem ok267 : check row267 [8191, 131071, 155383, 16248703, 16777183, 116916223] 456503353447993488864948466236317636745717485168509335942369116160 228251723588482191738808923146400206997116833116398203372752231645 116916224 = true := by
  decide +kernel

def row264 : Cert := (.advance 67108351 [3, 5, 7, 11, 31] (.choose row265 (.advance 116916223 [3, 5, 23] (.choose row267 (.advance 134217465 [3, 19, 2239] .tail)))))
theorem ok264 : check row264 [223, 8191, 131071, 155383, 16248703, 16777183] 3904533843378259366851844840937709694983969762558439587840 1952267339225303162066815339616301212511088671726918542115 16777184 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok265
  apply advance_checked (by decide +kernel)
  apply choose_checked ok267
  apply advance_checked (by decide +kernel)
  decide +kernel

def row269 : Cert := .tail
theorem ok269 : check row269 [8191, 155383, 524287, 16248703, 67108351, 116916223] 1826002965239480042923594456259579626148210777639626759276572180480 913001710890966766021285548142417560661713734944875697410467573565 116916224 = true := by
  decide +kernel

def row268 : Cert := (.advance 116916223 [3, 5, 23] (.choose row269 (.advance 134216703 [3, 31, 2239] .tail)))
theorem ok268 : check row268 [223, 8191, 155383, 524287, 16248703, 67108351] 15618046005655126553895500903788849921703003148986634731520 7809025022053327586722379392485314554351569627295227433155 67108352 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok269
  apply advance_checked (by decide +kernel)
  decide +kernel

def row270 : Cert := .tail
theorem ok270 : check row270 [8191, 131071, 155383, 524287, 16248703, 116916223] 27209772119563896352626785653439673591570402110897116938240 13604889664044446063371241950832878618366196107916221893315 116916224 = true := by
  decide +kernel

def row263 : Cert := (.advance 16777183 [71, 1531] (.choose row264 (.advance 67108351 [3, 5, 7, 11, 31] (.choose row268 (.advance 116916223 [3, 5, 23] (.choose row270 (.advance 129989625 [2239] .tail)))))))
theorem ok263 : check row263 [223, 8191, 131071, 155383, 524287, 16248703] 232728796643003937183489484345984981447659497717760 116364430144518490503847716247495256653699770201405 16248704 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok264
  apply advance_checked (by decide +kernel)
  apply choose_checked ok268
  apply advance_checked (by decide +kernel)
  apply choose_checked ok270
  apply advance_checked (by decide +kernel)
  decide +kernel

def row273 : Cert := .tail
theorem ok273 : check row273 [8191, 126943, 155383, 16777183, 67108351, 116916223] 1885392689310381969199330736411157416033902980031090715401471918080 942696582178334017210929976161214189073132324763624178970348623965 116916224 = true := by
  decide +kernel

def row272 : Cert := (.advance 116916223 [3, 5, 23] (.choose row273 (.advance 134216703 [3, 31] .tail)))
theorem ok272 : check row272 [223, 8191, 126943, 155383, 16777183, 67108351] 16126014207492554405446165764053048925304865987042916433920 8063009204277271403224597634848452032812694648574340097955 67108352 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok273
  apply advance_checked (by decide +kernel)
  decide +kernel

def row274 : Cert := .tail
theorem ok274 : check row274 [8191, 126943, 131071, 155383, 16777183, 116916223] 28094754723083975735230850795012182925217757992791876567040 14047381110263520216894168300472979720111619562275106103715 116916224 = true := by
  decide +kernel

def row271 : Cert := (.advance 67108351 [3, 5, 7, 11, 31, 59] (.choose row272 (.advance 116916223 [3, 5, 23] (.choose row274 (.advance 134217465 [3, 19] .tail)))))
theorem ok271 : check row271 [223, 8191, 126943, 131071, 155383, 16777183] 240298170449671516377665864362949173976211872808960 120149118315800538791730967057266122256717269786205 16777184 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok272
  apply advance_checked (by decide +kernel)
  apply choose_checked ok274
  apply advance_checked (by decide +kernel)
  decide +kernel

def row276 : Cert := .tail
theorem ok276 : check row276 [8191, 126943, 155383, 524287, 67108351, 116916223] 112378375853205279813306615485122975109166292748001733509120 56189205433256227652218490801537671078221673135688165228355 116916224 = true := by
  decide +kernel

def row275 : Cert := (.advance 116916223 [3, 5, 23] (.choose row276 (.advance 134216703 [3, 31] .tail)))
theorem ok275 : check row275 [223, 8191, 126943, 155383, 524287, 67108351] 961187181799553155371376135831439228734981149818880 480593744747093204098959738047111486643061272477885 67108352 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok276
  apply advance_checked (by decide +kernel)
  decide +kernel

def row277 : Cert := .tail
theorem ok277 : check row277 [8191, 126943, 131071, 155383, 524287, 116916223] 1674581069331061502051288869157790897758393660866560 837290808013688604153281769679270931247016830076605 116916224 = true := by
  decide +kernel

def row150 : Cert := (.advance 1048447 [3, 211] (.choose row151 (.advance 1048573 [13] (.choose row152 (.advance 4194271 [3, 5, 7, 89] (.choose row153 (.advance 16248703 [3, 5, 17, 37, 47] (.choose row263 (.advance 16777183 [71, 1531] (.choose row271 (.advance 67108351 [3, 5, 7, 11, 31, 59] (.choose row275 (.advance 116916223 [3, 5, 23] (.choose row277 (.advance 134217473 [3] .tail)))))))))))))))
theorem ok150 : check row150 [223, 8191, 126943, 131071, 155383, 524287] 14322914408620154394066719680904088193597440 7161459603546110142073968380583684534925635 524288 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok151
  apply advance_checked (by decide +kernel)
  apply choose_checked ok152
  apply advance_checked (by decide +kernel)
  apply choose_checked ok153
  apply advance_checked (by decide +kernel)
  apply choose_checked ok263
  apply advance_checked (by decide +kernel)
  apply choose_checked ok271
  apply advance_checked (by decide +kernel)
  apply choose_checked ok275
  apply advance_checked (by decide +kernel)
  apply choose_checked ok277
  apply advance_checked (by decide +kernel)
  decide +kernel

def row282 : Cert := (.advance 67108335 [3, 5, 17, 31] .tail)
theorem ok282 : check row282 [223, 155383, 2096893, 16248703, 33554167] 137343036444026774749217495365427018764155236073675416987583682487255040 68671551316030883517052562107478777320732299104078174959921016610304305 33554168 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row281 : Cert := (.advance 33554167 [3, 5, 7] (.choose row282 (.advance 64994813 [3, 31] .tail)))
theorem ok281 : check row281 [223, 155383, 2096893, 4194271, 16248703] 4093173654135211302191057020559324217610021982177457566153441280 2046587874347495603662357706793280766610367621526058893368475415 16248704 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok282
  apply advance_checked (by decide +kernel)
  decide +kernel

def row283 : Cert := (.advance 67108335 [3, 5, 17, 31, 59] .tail)
theorem ok283 : check row283 [223, 126943, 155383, 2096893, 33554167] 8452553289420914723366090942725464059420076584180216279869685760 4226278941527264269465234370243506655314722603033495963334489935 33554168 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row280 : Cert := (.advance 16248703 [3, 5, 7, 17, 47] (.choose row281 (.advance 33554167 [3, 5, 7] (.choose row283 (.advance 67108337 [3, 5, 31, 59] .tail)))))
theorem ok280 : check row280 [223, 126943, 155383, 2096893, 4194271] 251907700093201974889262369513243900412612721739374264320 125953922251363422893652355316807794850479304195913907305 4194272 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok281
  apply advance_checked (by decide +kernel)
  apply choose_checked ok283
  apply advance_checked (by decide +kernel)
  decide +kernel

def row284 : Cert := (.advance 32497407 [3, 5, 7, 71] .tail)
theorem ok284 : check row284 [223, 131071, 155383, 2096893, 16248703] 975896092131175875620621891131363015467290147653146378240 487948412095330893893684434504418233016027724848026961865 16248704 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row279 : Cert := (.advance 4194271 [3, 5, 7] (.choose row280 (.advance 16248703 [3, 5, 17, 47] (.choose row284 (.advance 33550289 [3, 5, 7, 71] .tail)))))
theorem ok279 : check row279 [223, 126943, 131071, 155383, 2096893] 60059934141896847626778227428560641849792460226560 30029991445799144331315824684863661611393089334455 2096894 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok280
  apply advance_checked (by decide +kernel)
  apply choose_checked ok284
  apply advance_checked (by decide +kernel)
  decide +kernel

def row286 : Cert := (.advance 32497407 [3, 5, 7] .tail)
theorem ok286 : check row286 [223, 155383, 1048447, 4194271, 16248703] 1952017438237322106978729978987647548044880657857506181120 976009684017017369824000417185464764587591079528644949155 16248704 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row287 : Cert := .tail
theorem ok287 : check row287 [223, 126943, 155383, 1048447, 33554167] 4030987398228482089874877291234303717507931533105734615040 2015495755638110418350022805285489843933249146729707220795 33554168 = true := by
  decide +kernel

def row285 : Cert := (.advance 16248703 [3, 5, 7, 17, 47] (.choose row286 (.advance 33554167 [3, 5, 7, 29] (.choose row287 (.advance 33554169 [] .tail)))))
theorem ok285 : check row285 [223, 126943, 155383, 1048447, 4194271] 120133731172487486200667448861622905312625588961280 60066928666061369318154219274330065888187572849885 4194272 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok286
  apply advance_checked (by decide +kernel)
  apply choose_checked ok287
  apply advance_checked (by decide +kernel)
  decide +kernel

def row288 : Cert := (.advance 32497407 [3, 5, 7, 71] .tail)
theorem ok288 : check row288 [223, 131071, 155383, 1048447, 16248703] 465400774732139953483877530829580806405707750440960 232700672898107292023810673460409392856968726991805 16248704 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row278 : Cert := (.advance 2096893 [3, 5, 13, 89] (.choose row279 (.advance 4194271 [3, 5, 7] (.choose row285 (.advance 16248703 [3, 5, 17, 47] (.choose row288 (.advance 33550305 [3, 5, 7, 29, 71] .tail)))))))
theorem ok278 : check row278 [223, 126943, 131071, 155383, 1048447] 28642332011964766758252075416573580662538240 14321184459960114479525576500500341033802435 1048448 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok279
  apply advance_checked (by decide +kernel)
  apply choose_checked ok285
  apply advance_checked (by decide +kernel)
  apply choose_checked ok288
  apply advance_checked (by decide +kernel)
  decide +kernel

def row290 : Cert := .tail
theorem ok290 : check row290 [223, 8191, 155383, 4194271, 16248703] 1861816168505564517247140515302282562458873170493440 930909892457146016750489454579453958652741702278365 16248704 = true := by
  decide +kernel

def row289 : Cert := (.advance 16248703 [3, 5, 7, 17, 37, 47] (.choose row290 (.advance 16777085 [3, 1531] .tail)))
theorem ok289 : check row289 [223, 8191, 126943, 155383, 4194271] 114582441067642349645063416460924056617615360 57291335342712954797099156442175966823489955 4194272 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok290
  apply advance_checked (by decide +kernel)
  decide +kernel

def row148 : Cert := (.advance 262111 [3, 5] (.choose row149 (.advance 524287 [3, 5, 11, 13] (.choose row150 (.advance 1048447 [3, 211] (.choose row278 (.advance 4194271 [3, 5, 7, 13, 89] (.choose row289 (.advance 9944513 [3, 5, 17, 47] .tail)))))))))
theorem ok148 : check row148 [223, 8191, 126943, 131071, 155383] 27318791215172108448155822145279098880 13659426237053579703624099740378236605 155384 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok149
  apply advance_checked (by decide +kernel)
  apply choose_checked ok150
  apply advance_checked (by decide +kernel)
  apply choose_checked ok278
  apply advance_checked (by decide +kernel)
  apply choose_checked ok289
  apply advance_checked (by decide +kernel)
  decide +kernel

def row295 : Cert := .over
theorem ok295 : check row295 [223, 19423, 126943, 524221, 1048573, 4194271] 55703556302642490345419229985035100167802092432338335794462720 27851774136556945761625747384605190049426614577802789752042685 4194272 = true := by
  decide +kernel

def row296 : Cert := .over
theorem ok296 : check row296 [126943, 131071, 524221, 1048573, 8662657] 115047583378840568787782160046774312860351483743957269170094080 57523790471923245326915597957662211578125449871671473127287395 8662658 = true := by
  decide +kernel

def row304 : Cert := (.advance 8589934589 [3, 5, 37, 3623, 9241] .tail)
theorem ok304 : check row304 [524221, 116916223, 536866807, 636452863, 2079833983, 2147477503, 2147483647] 5549021043772593718599273627563428882172319190378243389780371749589567110597420323680111535968261832612853612564725230469120 2774510534174974146133123163926603532837020531527875435834060104018534004342759299134715896850623381615333701207677470867195 2147483648 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row303 : Cert := (.advance 2147483647 [] (.choose row304 (.advance 8589910013 [3, 5, 37, 3623] .tail)))
theorem ok303 : check row303 [524221, 116916223, 536866807, 636452863, 2079833983, 2147477503] 2583964282540880943927575660666184910653307656933666854063222068170815292092701570913247548028948638873572280893440 1291982147594427826687484509597573449106232254129884620180327782500005227906054131240011205938940210060344036327685 2147477504 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok304
  apply advance_checked (by decide +kernel)
  decide +kernel

def row305 : Cert := (.advance 8589934589 [3, 5, 37, 3623, 9241] .tail)
theorem ok305 : check row305 [524221, 1048573, 116916223, 536866807, 636452863, 2079833983, 2147483647] 2583971675343144231884476880444857448049113156334252984929229670565884126065993156815910252239951675234337454817280 1291985843995579285066495601805893997687677071571108065682055298354636129728414341919518537955376839919954077026565 2147483648 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row302 : Cert := (.advance 2147477503 [3] (.choose row303 (.advance 2147483647 [] (.choose row305 (.advance 8319335933 [3, 5, 37, 3623] .tail)))))
theorem ok302 : check row302 [524221, 1048573, 116916223, 536866807, 636452863, 2079833983] 1203255576707024235224573351649966765218001397482237305924868989068029507094059678174513509608782676623360 601627791578512208836622448005954011200755407461832963462866964665010149773873617729820383566057879238395 2079833984 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok303
  apply advance_checked (by decide +kernel)
  apply choose_checked ok305
  apply advance_checked (by decide +kernel)
  decide +kernel

def row307 : Cert := (.advance 8589934589 [3, 5, 37, 3623, 9241] .tail)
theorem ok307 : check row307 [524221, 16248703, 116916223, 536866807, 636452863, 2147477503, 2147483647] 2668011527103017910202237385675600578210534322328989980471620060608437058117336890135223185182967869330119385415680 1334005770101398591357242557338579428739443061368555124639513164459402913959772191651277532208023058163163834220165 2147483648 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row306 : Cert := (.advance 2147483647 [] (.choose row307 (.advance 8589910013 [3, 5, 37, 3623] .tail)))
theorem ok306 : check row306 [524221, 16248703, 116916223, 536866807, 636452863, 2147477503] 1242389682262678588834701751207746834592211210322096003439100487441028029712539580713595815553780584284160 621194844470635725105124657248940358864322034750542211993623234542564558099180809105959879846304160547195 2147477504 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok307
  apply advance_checked (by decide +kernel)
  decide +kernel

def row308 : Cert := (.advance 8589934589 [3, 5, 37, 3623, 9241] .tail)
theorem ok308 : check row308 [524221, 1048573, 16248703, 116916223, 536866807, 636452863, 2147483647] 1242393236778240965546448576755661594213624098727224655700803122642833076270184244097778071617446787153920 621196621728427294894573131804575383595738214058745892547547290631338881113192360949858822436298676402555 2147483648 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row301 : Cert := (.advance 2079833983 [3, 5, 17, 29, 43, 1483] (.choose row302 (.advance 2147477503 [3] (.choose row306 (.advance 2147483647 [] (.choose row308 (.advance 5091622905 [3, 5, 37, 3623] .tail)))))))
theorem ok301 : check row301 [524221, 1048573, 16248703, 116916223, 536866807, 636452863] 578534433980584594209887355917907131003972188908245719829948210456796491644431019247406195671040 289267218679978751379322206221473212268767611276131823576837365612469728442682926260187173586565 636452864 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok302
  apply advance_checked (by decide +kernel)
  apply choose_checked ok306
  apply advance_checked (by decide +kernel)
  apply choose_checked ok308
  apply advance_checked (by decide +kernel)
  decide +kernel

def row311 : Cert := (.advance 8589934589 [3, 5, 37, 9241] .tail)
theorem ok311 : check row311 [19423, 524221, 116916223, 536866807, 2079833983, 2147477503, 2147483647] 8718667724893125343213592055677243181000626607877505583477697650190112288657122491446768846605837306143151572910080 4359333888604055421042427086900547940243958854699779134836039073672191186832259247979399688631180502074878247829765 2147483648 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row310 : Cert := (.advance 2147483647 [] (.choose row311 (.advance 4294955007 [5, 37] .tail)))
theorem ok310 : check row310 [19423, 524221, 116916223, 536866807, 2079833983, 2147477503] 4059946036382171019545566316543725869152986727597893021757573657757654920526371566321127510911709305896960 2029973031316897111180855053514895492121043776544194161603335866367224163003025302189600184010705298783995 2147477504 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok311
  apply advance_checked (by decide +kernel)
  decide +kernel

def row312 : Cert := (.advance 4294967295 [3, 5, 37, 9241] .tail)
theorem ok312 : check row312 [19423, 524221, 1048573, 116916223, 536866807, 2079833983, 2147483647] 4059957652014186288404347380617423772091177448663744224944252384676022333157405914062962331551314498027520 2029978839132945003448740243636698037271107493739262298961573370052757747950321250922738857968460171605755 2147483648 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row309 : Cert := (.advance 2147477503 [3] (.choose row310 (.advance 2147483647 [] (.choose row312 (.advance 4159667967 [5] .tail)))))
theorem ok309 : check row309 [19423, 524221, 1048573, 116916223, 536866807, 2079833983] 1890565106651832483897147411768056346146006811719268665157376036362732915746702772594505144074240 945282559878298809438496387132999684849803884787981483968698817315258348949989117622714478332165 2079833984 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok310
  apply advance_checked (by decide +kernel)
  apply choose_checked ok312
  apply advance_checked (by decide +kernel)
  decide +kernel

def row314 : Cert := (.advance 4294967295 [3, 5, 37, 9241] .tail)
theorem ok314 : check row314 [19423, 524221, 16248703, 116916223, 536866807, 2147477503, 2147483647] 4192001761662302630791896924633213023314377484408633253430720771504670388469391647101179805804075805573120 2096000894415645972759560918714226019185089377732212549791787431176034970495171127309828021322017461272955 2147483648 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row313 : Cert := (.advance 2147483647 [] (.choose row314 (.advance 4294955007 [3, 5, 37] .tail)))
theorem ok313 : check row313 [19423, 524221, 16248703, 116916223, 536866807, 2147477503] 1952052936731978613320690078955708548107360249575522380615920187674774969215221538721201850941440 976026475146260321096433903933810034356498817023221108510628593939665502139756749127798141189765 2147477504 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok314
  apply advance_checked (by decide +kernel)
  decide +kernel

def row315 : Cert := (.advance 4294967295 [3, 5, 37, 9241] .tail)
theorem ok315 : check row315 [19423, 524221, 1048573, 16248703, 116916223, 536866807, 2147483647] 1952058521616207175314790596583224102222948121932286026606368013205818610740330086876281338593280 976029267588395300995877728975783370143686845287623276112982605329782106916521736111443688228485 2147483648 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row300 : Cert := (.advance 636452863 [5, 233] (.choose row301 (.advance 2079833983 [3, 17, 29, 43, 1483] (.choose row309 (.advance 2147477503 [3] (.choose row313 (.advance 2147483647 [] (.choose row315 (.advance 4294934457 [3, 5, 37] .tail)))))))))
theorem ok300 : check row300 [19423, 524221, 1048573, 16248703, 116916223, 536866807] 908998084075845393964457603443052667296933066999672924450770026634362810636092949135360 454499045406884675101732092014288279301475325873633195639874693457808718259600202725755 536866808 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok301
  apply advance_checked (by decide +kernel)
  apply choose_checked ok309
  apply advance_checked (by decide +kernel)
  apply choose_checked ok313
  apply advance_checked (by decide +kernel)
  apply choose_checked ok315
  apply advance_checked (by decide +kernel)
  decide +kernel

def row319 : Cert := (.advance 4294967295 [3, 5, 37, 9241] .tail)
theorem ok319 : check row319 [524221, 67108351, 116916223, 636452863, 2079833983, 2147477503, 2147483647] 10335936141115644680718040642146438828031102996365987650665808621920927379435646399060139951822579116518698270064640 5167968103073606757985175946864980111979656308921097883844512115681113442989890971476498633394974224240564198649885 2147483648 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row318 : Cert := (.advance 2147483647 [] (.choose row319 (.advance 4294955007 [3, 5, 37] .tail)))
theorem ok318 : check row318 [524221, 67108351, 116916223, 636452863, 2079833983, 2147477503] 4813045329002498034722190649316850503921091089195566089202560774013831922521650045672496758318775853383680 2406522680763215496553290376168801676551093340605586406053089779677895467108016106572241866945855361961955 2147477504 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok319
  apply advance_checked (by decide +kernel)
  decide +kernel

def row320 : Cert := (.advance 4294967295 [3, 5, 37, 9241] .tail)
theorem ok320 : check row320 [524221, 1048573, 67108351, 116916223, 636452863, 2079833983, 2147483647] 4813059099275037006729007691689625647427086154177467765765153562195791634907690469133845674884694445916160 2406529565899534714699721791155350749199283373783077011281972026172659487455357510898449972444239488845795 2147483648 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row317 : Cert := (.advance 2147477503 [3, 7] (.choose row318 (.advance 2147483647 [] (.choose row320 (.advance 4159667967 [3, 5] .tail)))))
theorem ok317 : check row317 [524221, 1048573, 67108351, 116916223, 636452863, 2079833983] 2241255296056641734544657027204346678884274398059336359503284824171937832100172745591888984145920 1120627656122745187404782966971459666346545815528194805053140423831436741765027052100504294291485 2079833984 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok318
  apply advance_checked (by decide +kernel)
  apply choose_checked ok320
  apply advance_checked (by decide +kernel)
  decide +kernel

def row322 : Cert := (.advance 4294967295 [3, 5, 37, 9241] .tail)
theorem ok322 : check row322 [524221, 16248703, 67108351, 116916223, 636452863, 2147477503, 2147483647] 4969596718117499844025070340492349041273816879975545034014507487690386435879896844237804295740644613160960 2484798375887296365031639136778630139336297357211274051888838723567059555536597351326429708305700967210595 2147483648 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row321 : Cert := (.advance 2147483647 [] (.choose row322 (.advance 4294955007 [3, 5, 37] .tail)))
theorem ok321 : check row321 [524221, 16248703, 67108351, 116916223, 636452863, 2147477503] 2314148805158911200251928689187555127439003847528037165298362955306836606878739243484011057643520 1157074410954662960016309328747419392729046172434613213093696132609972585060899116279244806889885 2147477504 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok322
  apply advance_checked (by decide +kernel)
  decide +kernel

def row323 : Cert := (.advance 4294967295 [3, 5, 37, 9241] .tail)
theorem ok323 : check row323 [524221, 1048573, 16248703, 67108351, 116916223, 636452863, 2147483647] 2314155426010693075937837782580258890234138108100779915790217976453543531918598782321774810890240 1157077721380579401129884216895859206277467278878997435480393353190373121937472213568716350974365 2147483648 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row316 : Cert := (.advance 2079833983 [3, 5, 17, 43, 1483] (.choose row317 (.advance 2147477503 [3, 7] (.choose row321 (.advance 2147483647 [] (.choose row323 (.advance 5091622905 [3, 5, 37, 3623] .tail)))))))
theorem ok316 : check row316 [524221, 1048573, 16248703, 67108351, 116916223, 636452863] 1077612594706329086766502718711392437216890094848712867028181430163580706305149375610880 538806301504087495912784576792569729997793682327862418167412174566548921402553624925795 636452864 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok317
  apply advance_checked (by decide +kernel)
  apply choose_checked ok321
  apply advance_checked (by decide +kernel)
  apply choose_checked ok323
  apply advance_checked (by decide +kernel)
  decide +kernel

def row326 : Cert := (.advance 4294967295 [3, 5, 37, 9241] .tail)
theorem ok326 : check row326 [19423, 524221, 67108351, 116916223, 2079833983, 2147477503, 2147483647] 16239908288189657169518276599579319086905865500773341874168718678153245578663381423734374069565942147317760 8119954207942036954879997054652231349895987990741582827705045794854274138114594311246736639151506533863395 2147483648 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row325 : Cert := (.advance 2147483647 [] (.choose row326 (.advance 4294955007 [3, 5, 37] .tail)))
theorem ok325 : check row325 [19423, 524221, 67108351, 116916223, 2079833983, 2147477503] 7562296599238019981197210307968463323500876082467540108677334467951788370806435786063957060485120 3781148331110917630601168929251562933971896266896966423188341883031006912302971455990200906592285 2147477504 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok326
  apply advance_checked (by decide +kernel)
  decide +kernel

def row327 : Cert := (.advance 4294967295 [3, 5, 37, 9241] .tail)
theorem ok327 : check row327 [19423, 524221, 1048573, 67108351, 116916223, 2079833983, 2147483647] 7562318235204040195393020796728829941170766974783332526201270361784076495109762706848068602429440 3781159149094022874557674495299349056741195575049329318960062602739300565382730489655209505191965 2147483648 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row324 : Cert := (.advance 2147477503 [3, 7] (.choose row325 (.advance 2147483647 [] (.choose row327 (.advance 4159667967 [5] .tail)))))
theorem ok324 : check row324 [19423, 524221, 1048573, 67108351, 116916223, 2079833983] 3521478844435904266030071674254178042137421190172123036441053432311898327949346372321280 1760739437702466879161140590189252815642602923648400345169223355086764283696885580826595 2079833984 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok325
  apply advance_checked (by decide +kernel)
  apply choose_checked ok327
  apply advance_checked (by decide +kernel)
  decide +kernel

def row329 : Cert := (.advance 4294967295 [3, 5, 37, 9241] .tail)
theorem ok329 : check row329 [19423, 524221, 16248703, 67108351, 116916223, 2147477503, 2147483647] 7808271435663615528997085855665737158618264745487177246820445587138384588807344646088047607152640 3904135750407169375922249778266187388234432935862642276917275370268951960919370318436967590961565 2147483648 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row328 : Cert := (.advance 2147483647 [] (.choose row329 (.advance 4294955007 [3, 5, 37] .tail)))
theorem ok328 : check row328 [19423, 524221, 16248703, 67108351, 116916223, 2147477503] 3636009728379368562715633705102716180783819754369173779534383484692491865161501172039680 1818004880205343596696664288157062454331431253903579679700012807719858721196292452343395 2147477504 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok329
  apply advance_checked (by decide +kernel)
  decide +kernel

def row330 : Cert := (.advance 4294967295 [3, 5, 37, 9241] .tail)
theorem ok330 : check row330 [19423, 524221, 1048573, 16248703, 67108351, 116916223, 2147483647] 3636020131116407508125908570945261533514189839674882688233480832374011489904457060188160 1818010081573911312784658204759869555771748141038682758632501199370632922956106198816355 2147483648 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row299 : Cert := (.advance 536866807 [3, 5, 7, 13, 17, 31, 2239] (.choose row300 (.advance 636452863 [5, 233] (.choose row316 (.advance 2079833983 [3, 17, 43, 1483] (.choose row324 (.advance 2147477503 [3, 7] (.choose row328 (.advance 2147483647 [] (.choose row330 (.advance 3741319137 [5] .tail)))))))))))
theorem ok299 : check row299 [19423, 524221, 1048573, 16248703, 67108351, 116916223] 1693153814932521203591445726782670958672738559392691910375599205668089673809920 846576915318373696926530404801666718243348812350086668032495243196901011351965 116916224 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok300
  apply advance_checked (by decide +kernel)
  apply choose_checked ok316
  apply advance_checked (by decide +kernel)
  apply choose_checked ok324
  apply advance_checked (by decide +kernel)
  apply choose_checked ok328
  apply advance_checked (by decide +kernel)
  apply choose_checked ok330
  apply advance_checked (by decide +kernel)
  decide +kernel

def row333 : Cert := .tail
theorem ok333 : check row333 [524221, 1048573, 536866807, 554410111, 2079833983] 8964952652953745687190989789739003518357883375005701973474539734930019878551808582056414407557120 4482476387801988689216932962874667333724463456996348795778589527591231742365130972029443596150405 2079833984 = true := by
  decide +kernel

def row334 : Cert := .tail
theorem ok334 : check row334 [524221, 16248703, 536866807, 554410111, 2147477503] 9256524460484672999640567237196466584445619660035491015308353956349402887467589830708472546590720 4628262293632055885469115457006398143741782718359048464531056938487175371241451041374657823513605 2147477504 = true := by
  decide +kernel

def row335 : Cert := .tail
theorem ok335 : check row335 [524221, 1048573, 16248703, 536866807, 554410111, 2147483647] 9256550943689353507358197694686514096063555022531931517279171367308743866310896307958499130736640 4628275535234583665408033085912226009501825164546677559332226587254308493196899488033052552176645 2147483648 = true := by
  decide +kernel

def row332 : Cert := (.advance 2079833983 [3, 19, 29, 43, 1483] (.choose row333 (.advance 2147477503 [3] (.choose row334 (.advance 2147483647 [] (.choose row335 (.advance 2217640445 [3] .tail)))))))
theorem ok332 : check row332 [524221, 1048573, 16248703, 536866807, 554410111] 4310417428468052999748940437420510731667072988362950979396314996904108611080281579847680 2155208744755849433207829724587526048575225851089648627872520692239901602937281639767035 554410112 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok333
  apply advance_checked (by decide +kernel)
  apply choose_checked ok334
  apply advance_checked (by decide +kernel)
  apply choose_checked ok335
  apply advance_checked (by decide +kernel)
  decide +kernel

def row337 : Cert := .tail
theorem ok337 : check row337 [223, 524221, 1048573, 536866807, 636452863, 2079833983] 10291604839265286528793243884184685653361516340813720651163597184493655107216425995544583355760640 5145802491229230085859192081546750028015833247211834438603674056978475517241722885025291858479365 2079833984 = true := by
  decide +kernel

def row338 : Cert := .tail
theorem ok338 : check row338 [223, 524221, 16248703, 536866807, 636452863, 2147477503] 10626324044323212053399036828351100652995868309278411210398827860203798830456067249602551443619840 5313162096167233567792595021213953848511870202568399870338124372548064250238230917756895720504965 2147477504 = true := by
  decide +kernel

def row339 : Cert := .tail
theorem ok339 : check row339 [223, 524221, 1048573, 16248703, 536866807, 636452863, 2147483647] 10626354446567150214725105873720841294135740294924549185755461300587616277020580514965810661294080 5313177297289421459454545771672553804579696472565196470190003406382182574553339453583433177073285 2147483648 = true := by
  decide +kernel

def row336 : Cert := (.advance 2079833983 [3, 5, 13, 29, 43, 1483, 6917] (.choose row337 (.advance 2147477503 [3] (.choose row338 (.advance 2147483647 [] (.choose row339 (.advance 2545811453 [3] .tail)))))))
theorem ok336 : check row336 [223, 524221, 1048573, 16248703, 536866807, 636452863] 4948281890976778331550353147890810526039330426102759868724020803620860109580951051304960 2474140981102158520629957454419932914431965624446590475103163105196014828863253017164155 636452864 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok337
  apply advance_checked (by decide +kernel)
  apply choose_checked ok338
  apply advance_checked (by decide +kernel)
  apply choose_checked ok339
  apply advance_checked (by decide +kernel)
  decide +kernel

def row340 : Cert := .tail
theorem ok340 : check row340 [223, 19423, 524221, 1048573, 536866807, 2079833983] 16170254580338075953403587613025001099471077784031655565247950843526497364015987828981760 8085127415365605929970012691335399064762842063312133201298324675740323470336440115951355 2079833984 = true := by
  decide +kernel

def row331 : Cert := (.advance 554410111 [5, 233] (.choose row332 (.advance 636452863 [] (.choose row336 (.advance 2079833983 [3, 13, 29, 43, 1483, 6917] (.choose row340 (.advance 2147467229 [3] .tail)))))))
theorem ok331 : check row331 [223, 19423, 524221, 1048573, 16248703, 536866807] 7774781403099756231987594839216263666682675853435644008232510371138592456048640 3887390763614427358825405196456682314322412945837578037736257469229131001431685 536866808 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok332
  apply advance_checked (by decide +kernel)
  apply choose_checked ok336
  apply advance_checked (by decide +kernel)
  apply choose_checked ok340
  apply advance_checked (by decide +kernel)
  decide +kernel

def row342 : Cert := .tail
theorem ok342 : check row342 [524221, 1048573, 67108351, 554410111, 2079833983] 16698653221552384902124531769784887722762483343924107845897114456980957330019568991600640 8349326740555947034395316905622491452939580704970551095699588534239986534248765675746915 2079833984 = true := by
  decide +kernel

def row343 : Cert := .tail
theorem ok343 : check row343 [524221, 16248703, 67108351, 554410111, 2147477503] 17241752186111444236725037464406752045743196066677847246068440044722233763923788394659840 8620876227186934068488826236944833402117525061218859195612473278660297899999340136844515 2147477504 = true := by
  decide +kernel

def row344 : Cert := .tail
theorem ok344 : check row344 [524221, 1048573, 16248703, 67108351, 554410111, 2147483647] 17241801515301265388264043499382278995470241517579405872450902882617291300882390009774080 8620900891782239883211913836781915275871814449029026224249745034533879262900489744811235 2147483648 = true := by
  decide +kernel

def row341 : Cert := (.advance 2079833983 [3, 19, 43, 1483] (.choose row342 (.advance 2147477503 [3, 7] (.choose row343 (.advance 2147483647 [] (.choose row344 (.advance 2217640445 [3] .tail)))))))
theorem ok341 : check row341 [524221, 1048573, 16248703, 67108351, 554410111] 8028839489119716635096838464672807136303857675557679437310855315354322689064960 4014419808889115085872369316711223028871713894373150597616515882383284692319005 554410112 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok342
  apply advance_checked (by decide +kernel)
  apply choose_checked ok343
  apply advance_checked (by decide +kernel)
  apply choose_checked ok344
  apply advance_checked (by decide +kernel)
  decide +kernel

def row346 : Cert := .tail
theorem ok346 : check row346 [223, 524221, 1048573, 67108351, 636452863, 2079833983] 19169754370930092084950135125851709672767693883607944432958122425951233526838608349102080 9584877336678462384170441145464130040760432498133255682174580886276464317231895629236195 2079833984 = true := by
  decide +kernel

def row347 : Cert := .tail
theorem ok347 : check row347 [223, 524221, 16248703, 67108351, 636452863, 2147477503] 19793222240558429258303182021919858850718646605692954686069599333851532930782465601044480 9896611276560507432884736010907736839301130797174428163777546359926223284350360140176995 2147477504 = true := by
  decide +kernel

def row348 : Cert := .tail
theorem ok348 : check row348 [223, 524221, 1048573, 16248703, 67108351, 636452863, 2147483647] 19793278869583515423298632896151853914082429724216717055369646358520298533748393912565760 9896639591073510826037240502508015558092971228458153625783766151857070527650146665862755 2147483648 = true := by
  decide +kernel

def row345 : Cert := (.advance 2079833983 [3, 5, 13, 43, 1483, 6917] (.choose row346 (.advance 2147477503 [3, 7] (.choose row347 (.advance 2147483647 [] (.choose row348 (.advance 2545811453 [3] .tail)))))))
theorem ok345 : check row345 [223, 524221, 1048573, 16248703, 67108351, 636452863] 9216963718451333894999061197113177699075280560281461596195421348568191069061120 4608481934146020915444596399531053359445195918857748408169259578001839157963165 636452864 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok346
  apply advance_checked (by decide +kernel)
  apply choose_checked ok347
  apply advance_checked (by decide +kernel)
  apply choose_checked ok348
  apply advance_checked (by decide +kernel)
  decide +kernel

def row349 : Cert := .tail
theorem ok349 : check row349 [223, 19423, 524221, 1048573, 67108351, 2079833983] 30119676499609705715693244371749279570792683059727647691059997219136142542110720 15059838511054765078761914761728599594280452625025359784067120908334203403892765 2079833984 = true := by
  decide +kernel

def row298 : Cert := (.advance 116916223 [3] (.choose row299 (.advance 536866807 [3, 5, 7, 13, 17, 31, 2239] (.choose row331 (.advance 554410111 [5, 233] (.choose row341 (.advance 636452863 [] (.choose row345 (.advance 2079833983 [3, 13, 43, 1483, 6917] (.choose row349 (.advance 2147467233 [3, 7] .tail)))))))))))
theorem ok298 : check row298 [223, 19423, 524221, 1048573, 16248703, 67108351] 14481769569743555895129197182956156355791464488219290338829273221038080 7240884913964195515677327386821816149871252788845964242554219727033955 67108352 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok299
  apply advance_checked (by decide +kernel)
  apply choose_checked ok331
  apply advance_checked (by decide +kernel)
  apply choose_checked ok341
  apply advance_checked (by decide +kernel)
  apply choose_checked ok345
  apply advance_checked (by decide +kernel)
  apply choose_checked ok349
  apply advance_checked (by decide +kernel)
  decide +kernel

def row351 : Cert := (.advance 1272905727 [3, 5, 17, 43, 1483, 8941] .tail)
theorem ok351 : check row351 [131071, 524221, 1048573, 16248703, 116916223, 636452863] 16057801489542301482332671777000162918870218938601157528472483278438736005693440 8028900926266054367999365336701087022653763051454839326441088897662660812550045 636452864 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row350 : Cert := (.advance 636452863 [3, 5, 7, 11, 13, 17, 233, 2239] (.choose row351 (.advance 1870659569 [3, 17, 43, 1483, 8941] .tail)))
theorem ok350 : check row350 [19423, 131071, 524221, 1048573, 16248703, 116916223] 25230150413059185294722268351675078515901248169418493697708434349096960 12615075511516796127601621515058039769794802622256158075356303170031715 116916224 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok351
  apply advance_checked (by decide +kernel)
  decide +kernel

def row352 : Cert := (.advance 1108820223 [3, 19, 43, 1483, 8941] .tail)
theorem ok352 : check row352 [131071, 524221, 1048573, 16248703, 554410111] 119639944207238416987155912645162365726159654100247901145163798916628480 59819973953601021814295054228217037084873593368031805722904976198614755 554410112 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row353 : Cert := (.advance 1272905727 [3, 5, 13, 43, 1483, 8941] .tail)
theorem ok353 : check row353 [223, 131071, 524221, 1048573, 16248703, 636452863] 137344509941941859859694679987271594734963549101629877547811356603842560 68672257110683898572393715940525097382368938239262478795958785785122915 636452864 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row297 : Cert := (.advance 67108351 [3, 5, 29, 31, 71, 97, 1447, 2693] (.choose row298 (.advance 116916223 [3] (.choose row350 (.advance 554410111 [3, 5, 7, 11, 13, 17, 233, 2239] (.choose row352 (.advance 636452863 [] (.choose row353 (.advance 1039916993 [3, 5, 13, 1483] .tail)))))))))
theorem ok297 : check row297 [223, 19423, 131071, 524221, 1048573, 16248703] 215796829130054570482213557903435869737815413619742745863127040 107898418096492871888288946137594949246648197164701070401122205 16248704 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok298
  apply advance_checked (by decide +kernel)
  apply choose_checked ok350
  apply advance_checked (by decide +kernel)
  apply choose_checked ok352
  apply advance_checked (by decide +kernel)
  apply choose_checked ok353
  apply advance_checked (by decide +kernel)
  decide +kernel

def row356 : Cert := (.advance 519958527 [3, 5, 17] .tail)
theorem ok356 : check row356 [19423, 524221, 1048573, 67108351, 116916223, 259979263] 27090461038920339257463131628522735338763816950283070566009587290689434780958720 13545231426611970449921125383818571524172389567752012572401241710020552952148765 259979264 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row355 : Cert := (.advance 259979263 [3, 5, 7, 13, 31] (.choose row356 (.advance 467664893 [3, 17] .tail)))
theorem ok355 : check row355 [19423, 126943, 524221, 1048573, 67108351, 116916223] 104202391460421779090285953069406086705298992423807579384521941298708480 52101199419939775927132793602151920571343375058925421187924675784701155 116916224 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok356
  apply advance_checked (by decide +kernel)
  decide +kernel

def row357 : Cert := (.advance 519958527 [3, 5, 17] .tail)
theorem ok357 : check row357 [223, 19423, 524221, 1048573, 67108351, 259979263] 231708313115896894322067154927298501692663431811508645421268371536609280 115854165307854415121852896187200398392722535757522825317417598326115555 259979264 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row358 : Cert := .tail
theorem ok358 : check row358 [223, 19423, 126943, 524221, 1048573, 536866807] 478486247463167292110656630782138911920770779837927013024085512982364160 239243142275074346477094522341671351511712223790266708532752273780198395 536866808 = true := by
  decide +kernel

def row354 : Cert := (.advance 116916223 [3] (.choose row355 (.advance 259979263 [3, 5, 7, 13, 31, 3041] (.choose row357 (.advance 536866807 [3, 5, 17] (.choose row358 (.advance 536866809 [] .tail)))))))
theorem ok354 : check row354 [223, 19423, 126943, 524221, 1048573, 67108351] 891256900842279845526707679760561602684833478917413372711403520 445628485791401043866536755999652166075732493162436672179571485 67108352 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok355
  apply advance_checked (by decide +kernel)
  apply choose_checked ok357
  apply advance_checked (by decide +kernel)
  apply choose_checked ok358
  apply advance_checked (by decide +kernel)
  decide +kernel

def row360 : Cert := (.advance 519958527 [3, 5, 11, 17] .tail)
theorem ok360 : check row360 [19423, 131071, 524221, 1048573, 116916223, 259979263] 403682406608946964715556293626801256254419970710695899163334949585551360 201841219829883324802916486262917882219641927541208881326874530265548515 259979264 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row359 : Cert := (.advance 259979263 [3, 5, 7, 13] (.choose row360 (.advance 467664893 [3, 11, 17] .tail)))
theorem ok359 : check row359 [19423, 126943, 131071, 524221, 1048573, 116916223] 1552748478466909440575831054075148302036965420098642556213002240 776374305784086036134799283060195005705674023474744911969669405 116916224 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok360
  apply advance_checked (by decide +kernel)
  decide +kernel

def row361 : Cert := (.advance 519958527 [3, 5, 11, 17] .tail)
theorem ok361 : check row361 [223, 19423, 131071, 524221, 1048573, 259979263] 3452749266080873127715416926454973915805046617915883933810032640 1726374789150375861893147936047488313231277814552809162564843805 259979264 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row294 : Cert := (.advance 4194271 [3, 5, 7, 11, 41] (.choose row295 (.advance 8662657 [3, 7, 17, 47] (.choose row296 (.advance 16248703 [3, 5] (.choose row297 (.advance 67108351 [3, 5, 29, 31, 59, 71, 97, 1447, 2693] (.choose row354 (.advance 116916223 [3] (.choose row359 (.advance 259979263 [3, 5, 7, 11, 13, 3041] (.choose row361 (.advance 268434689 [3, 11, 17] .tail)))))))))))))
theorem ok294 : check row294 [223, 19423, 126943, 131071, 524221, 1048573] 13280864069531611289258119164669124979925501358123253760 6640432660778701653189731275018993777327839469076459235 1048574 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok295
  apply advance_checked (by decide +kernel)
  apply choose_checked ok296
  apply advance_checked (by decide +kernel)
  apply choose_checked ok297
  apply advance_checked (by decide +kernel)
  apply choose_checked ok354
  apply advance_checked (by decide +kernel)
  apply choose_checked ok359
  apply advance_checked (by decide +kernel)
  apply choose_checked ok361
  apply advance_checked (by decide +kernel)
  decide +kernel

def row367 : Cert := (.advance 67108335 [3, 5, 17, 29, 31] .tail)
theorem ok367 : check row367 [524221, 16248703, 16777183, 17325313, 33554167] 72929022194357160778761131793427814002330932847353940276384886947076792897607750131153633280 36464528797835325346741302048054506210178062779482135331368833782446241182656689869176768535 33554168 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row366 : Cert := (.advance 33554167 [3, 5] (.choose row367 (.advance 69301253 [3, 5, 29, 31] .tail)))
theorem ok366 : check row366 [524221, 4194271, 16248703, 16777183, 17325313] 2173471331321854285844939793870848295279767713130420646293029436673166591333981224960 1086736225573274560704823995423713132564967647072929431726582089862229069273473243105 17325314 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok367
  apply advance_checked (by decide +kernel)
  decide +kernel

def row368 : Cert := (.advance 67108335 [3, 5, 17, 29, 31] .tail)
theorem ok368 : check row368 [524221, 8662657, 16248703, 16777183, 33554167] 4209391079108705376350531470507709932549039679589872961401154804298311297423397355520 2104696682699777218843971364214574721402035436790211832327002333663249903921313852695 33554168 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row365 : Cert := (.advance 17325313 [3] (.choose row366 (.advance 33554167 [3, 5] (.choose row368 (.advance 67108733 [3, 5, 29, 31] .tail)))))
theorem ok365 : check row365 [524221, 4194271, 8662657, 16248703, 16777183] 125450617017495572423388101010512611504747776180588741207982114302411292016640 62725344446779954896331396461565406210264001987896520641594301347527116495585 16777184 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok366
  apply advance_checked (by decide +kernel)
  apply choose_checked ok368
  apply advance_checked (by decide +kernel)
  decide +kernel

def row370 : Cert := (.advance 67108335 [3, 5, 17, 29, 31] .tail)
theorem ok370 : check row370 [524221, 524287, 16248703, 17325313, 33554167] 4346916752796962874029463573471436803836146331074031272255516000007915088587438161920 2173459560990383507573428867531248017630734717472065204949414558000961256884227219145 33554168 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row369 : Cert := (.advance 33554167 [3, 5] (.choose row370 (.advance 69301253 [3, 5, 29, 31] .tail)))
theorem ok369 : check row369 [524221, 524287, 4194271, 16248703, 17325313] 129549233728488302080071351298933616945475934050101652714366692090470402621440 64774654098561991050870935569082910555661677355067858038300118074782224719935 17325314 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok370
  apply advance_checked (by decide +kernel)
  decide +kernel

def row371 : Cert := (.advance 67108335 [3, 17, 29, 31] .tail)
theorem ok371 : check row371 [524221, 524287, 8662657, 16248703, 33554167] 250899738544245886338883299516039755691362726878948991761737536185948207841280 125449944886443523852840573069661022437559120431017044537631993026674973022665 33554168 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row364 : Cert := (.advance 16777183 [3, 1447] (.choose row365 (.advance 17325313 [3] (.choose row369 (.advance 33554167 [3, 5] (.choose row371 (.advance 64994813 [3, 31] .tail)))))))
theorem ok364 : check row364 [524221, 524287, 4194271, 8662657, 16248703] 7477453726292539464512524927336590664127411142453271133462094371880960 3738729228070049357888710903467251099917310432144450033214413966130495 16248704 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok365
  apply advance_checked (by decide +kernel)
  apply choose_checked ok369
  apply advance_checked (by decide +kernel)
  apply choose_checked ok371
  apply advance_checked (by decide +kernel)
  decide +kernel

def row374 : Cert := (.advance 67108335 [5, 17, 29, 31] .tail)
theorem ok374 : check row374 [126943, 524221, 16777183, 17325313, 33554167] 4488297786356201748690919090742733328290732162229919400118611733408202457107209912320 2244150120648726568929304821932834036672223178642759076300972070352091559717516522345 33554168 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row373 : Cert := (.advance 33554167 [3] (.choose row374 (.advance 69301253 [3, 5, 29, 31] .tail)))
theorem ok373 : check row373 [126943, 524221, 4194271, 16777183, 17325313] 133762750021285038231045367918010463805591369818197232609630247229143111434240 66881413585642777808470251159351803806431051578266242648818314290206982629535 17325314 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok374
  apply advance_checked (by decide +kernel)
  decide +kernel

def row375 : Cert := (.advance 67108335 [3, 5, 17, 29, 31] .tail)
theorem ok375 : check row375 [126943, 524221, 8662657, 16777183, 33554167] 259060112062396199496927968563382650859357132703621960336107716916888343674880 129530134355940730705950583515162700764610900746367992099246465004822225129065 33554168 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row372 : Cert := (.advance 17325313 [3] (.choose row373 (.advance 33554167 [3] (.choose row375 (.advance 67108733 [3, 5, 29, 31] .tail)))))
theorem ok372 : check row372 [126943, 524221, 4194271, 8662657, 16777183] 7720653722136582242090698495739267051990594214811762292425421393756160 3860329310393571406673590899013010836019588885826550010889749252449695 16777184 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok373
  apply advance_checked (by decide +kernel)
  apply choose_checked ok375
  apply advance_checked (by decide +kernel)
  decide +kernel

def row377 : Cert := (.advance 67108335 [3, 5, 17, 29, 31] .tail)
theorem ok377 : check row377 [126943, 524221, 524287, 17325313, 33554167] 267523905463288818236178317573600750178977125257130123870526289358703013396480 133762033867588293513237879203727707844172837516450710247421874718305901516215 33554168 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row376 : Cert := (.advance 33554167 [3] (.choose row377 (.advance 34650627 [3, 5, 31] .tail)))
theorem ok376 : check row376 [126943, 524221, 524287, 4194271, 17325313] 7972896406291129562091312100887161028071896321706743671025497916047360 3986450740010571369965401888943561252591156189824372938461618633486145 17325314 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok377
  apply advance_checked (by decide +kernel)
  decide +kernel

def row378 : Cert := .tail
theorem ok378 : check row378 [126943, 524221, 524287, 8662657, 33554167] 15441215406733108458304323810442959370258866607389056491012300807864320 7720612832079183418691360970143956870745875558868732140505737167248055 33554168 = true := by
  decide +kernel

def row363 : Cert := (.advance 16248703 [] (.choose row364 (.advance 16777183 [3, 1447] (.choose row372 (.advance 17325313 [3] (.choose row376 (.advance 33554167 [3] (.choose row378 (.advance 34650629 [3, 31] .tail)))))))))
theorem ok363 : check row363 [126943, 524221, 524287, 4194271, 8662657] 460187700280129385365905177873668611609111172340469192709898240 230094009846204300607175286757795443729712484260709918398681665 8662658 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok364
  apply advance_checked (by decide +kernel)
  apply choose_checked ok372
  apply advance_checked (by decide +kernel)
  apply choose_checked ok376
  apply advance_checked (by decide +kernel)
  apply choose_checked ok378
  apply advance_checked (by decide +kernel)
  decide +kernel

def row381 : Cert := (.advance 67108335 [3, 5, 17, 29, 31, 97, 2693] .tail)
theorem ok381 : check row381 [223, 19423, 524221, 16248703, 16777183, 33554167] 485923729080462991422555463982037606996494572403744088869854356976612870717440 242962024549716930826647224311729613835805277386627663120795655843611250442135 33554168 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row380 : Cert := (.advance 33554167 [3, 5] (.choose row381 (.advance 67108733 [3, 5, 29, 31, 97, 2693] .tail)))
theorem ok380 : check row380 [223, 19423, 524221, 4194271, 16248703, 16777183] 14481769569743555895129197182956156355791464488219290338829273221038080 7240889769360596280832935721865174415916964274113187286717493414263905 16777184 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok381
  apply advance_checked (by decide +kernel)
  decide +kernel

def row379 : Cert := (.advance 16777183 [3, 1447] (.choose row380 (.advance 32497407 [3, 5] .tail)))
theorem ok379 : check row379 [223, 19423, 524221, 524287, 4194271, 16248703] 863182377313353414680866418521496596555862085569264206605189120 431591511480836579110625170021997996678999345367645288646937535 16248704 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok380
  apply advance_checked (by decide +kernel)
  decide +kernel

def row383 : Cert := .tail
theorem ok383 : check row383 [223, 19423, 126943, 524221, 16777183, 33554167] 29905383782021199439817197973576083790836153603619346433405049225871360 14952702658773252906810298908887042481840259951002099251909254285933545 33554168 = true := by
  decide +kernel

def row382 : Cert := (.advance 33554167 [3, 5] (.choose row383 (.advance 33554367 [5] .tail)))
theorem ok382 : check row382 [223, 19423, 126943, 524221, 4194271, 16777183] 891256900842279845526707679760561602684833478917413372711403520 445628784608875938026126498949803834553254144291589752530863135 16777184 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok383
  apply advance_checked (by decide +kernel)
  decide +kernel

def row384 : Cert := .tail
theorem ok384 : check row384 [223, 19423, 126943, 524221, 524287, 33554167] 1782503177054099152743225440787684261604101952009308977800151040 891252283459818785240066756671071805191626028696360959519202615 33554168 = true := by
  decide +kernel

def row362 : Cert := (.advance 8662657 [3, 5, 7, 17, 47] (.choose row363 (.advance 16248703 [3, 5] (.choose row379 (.advance 16777183 [3, 1447] (.choose row382 (.advance 33554167 [3, 5] (.choose row384 (.advance 33554169 [] .tail)))))))))
theorem ok362 : check row362 [223, 19423, 126943, 524221, 524287, 4194271] 53123152302691550949593667194718827825029127588838113280 26561597653722674302719741386250828554069783007766545345 4194272 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok363
  apply advance_checked (by decide +kernel)
  apply choose_checked ok379
  apply advance_checked (by decide +kernel)
  apply choose_checked ok382
  apply advance_checked (by decide +kernel)
  apply choose_checked ok384
  apply advance_checked (by decide +kernel)
  decide +kernel

def row388 : Cert := (.advance 34650627 [3, 5, 31] .tail)
theorem ok388 : check row388 [131071, 524221, 16248703, 16777183, 17325313] 518199900083221661791352538383502141797138505354545591295230599415862059335680 259100145310895400107628714363881859938227083341283725283030612438306697224255 17325314 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row387 : Cert := (.advance 17325313 [3] (.choose row388 (.advance 33554367 [3, 5] .tail)))
theorem ok387 : check row387 [131071, 524221, 8662657, 16248703, 16777183] 29909986051809604246788978161290591431539913525061975286290949729157120 14955005159843022755642493406259492104888788060641890007010586904739135 16777184 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok388
  apply advance_checked (by decide +kernel)
  decide +kernel

def row389 : Cert := (.advance 34650627 [3, 5, 31] .tail)
theorem ok389 : check row389 [131071, 524221, 524287, 16248703, 17325313] 30887179879723656949304039246604325362178688947712893373240145629675520 15443602499352567120930177274926420003776979922152826567072112907053985 17325314 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row386 : Cert := (.advance 16777183 [71, 1447] (.choose row387 (.advance 17325313 [3] (.choose row389 (.advance 32497407 [5] .tail)))))
theorem ok386 : check row386 [131071, 524221, 524287, 8662657, 16248703] 1782777494233216029983874419049739898634950509278671276794183680 891389523488122097472650408966719389356889536261355080111517345 16248704 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok387
  apply advance_checked (by decide +kernel)
  apply choose_checked ok389
  apply advance_checked (by decide +kernel)
  decide +kernel

def row391 : Cert := (.advance 34650627 [3, 5, 31] .tail)
theorem ok391 : check row391 [126943, 131071, 524221, 16777183, 17325313] 31891768111673500962990804582537914519037241699679284655270389528657920 15945897054730792981300028338500732023856124599070075025867025352011585 17325314 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row390 : Cert := (.advance 17325313 [3] (.choose row391 (.advance 33554367 [3, 5] .tail)))
theorem ok390 : check row390 [126943, 131071, 524221, 8662657, 16777183] 1840761334061449100604514560748389005765623739903316306721505280 920381470437549554302426070946062101380570994536726408686932545 16777184 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok391
  apply advance_checked (by decide +kernel)
  decide +kernel

def row392 : Cert := (.advance 34650627 [3, 5, 31] .tail)
theorem ok392 : check row392 [126943, 131071, 524221, 524287, 17325313] 1900901135236610682876864471566736975587633878228866337477754880 950451399065671095159421479666802944442825985689616369200182495 17325314 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row385 : Cert := (.advance 16248703 [] (.choose row386 (.advance 16777183 [71, 1447] (.choose row390 (.advance 17325313 [3] (.choose row392 (.advance 34650629 [3, 31] .tail)))))))
theorem ok385 : check row385 [126943, 131071, 524221, 524287, 8662657] 109718134703741050977596392859993012281776473328498769920 54859118508604785100241564447742037586439332189243355615 8662658 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok386
  apply advance_checked (by decide +kernel)
  apply choose_checked ok390
  apply advance_checked (by decide +kernel)
  apply choose_checked ok392
  apply advance_checked (by decide +kernel)
  decide +kernel

def row394 : Cert := (.advance 33554367 [3, 5] .tail)
theorem ok394 : check row394 [223, 19423, 131071, 524221, 16248703, 16777183] 3452749266080873127715416926454973915805046617915883933810032640 1726376233047553741957287862864649045308937899843187835673349055 16777184 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row393 : Cert := (.advance 16777183 [71, 1447] (.choose row394 (.advance 32497407 [3, 5] .tail)))
theorem ok393 : check row393 [223, 19423, 131071, 524221, 524287, 16248703] 205800286036135332825545510286766474982037904449035304960 102900244519449644314977541990490837783013864713950359585 16248704 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok394
  apply advance_checked (by decide +kernel)
  decide +kernel

def row395 : Cert := (.advance 33554367 [3, 5] .tail)
theorem ok395 : check row395 [223, 19423, 126943, 131071, 524221, 16777183] 212493825112505780628129906634705999678808021729972060160 106247017564882178101063688767321862262417984982751413185 16777184 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row293 : Cert := (.advance 1048573 [3, 5, 13, 17, 211] (.choose row294 (.advance 4194271 [3, 5, 7, 11, 41] (.choose row362 (.advance 8662657 [3, 5, 17, 47] (.choose row385 (.advance 16248703 [3, 5] (.choose row393 (.advance 16777183 [71, 1447] (.choose row395 (.advance 33554369 [3, 5] .tail)))))))))))
theorem ok293 : check row293 [223, 19423, 126943, 131071, 524221, 524287] 12665643120591976617060998236337278036576818954240 6332828196776668532557801197455011503565168537695 524288 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok294
  apply advance_checked (by decide +kernel)
  apply choose_checked ok362
  apply advance_checked (by decide +kernel)
  apply choose_checked ok385
  apply advance_checked (by decide +kernel)
  apply choose_checked ok393
  apply advance_checked (by decide +kernel)
  apply choose_checked ok395
  apply advance_checked (by decide +kernel)
  decide +kernel

def row396 : Cert := (.advance 8388543 [3, 7, 17] .tail)
theorem ok396 : check row396 [223, 19423, 126943, 524221, 4194271] 101324371915228940867602667226255088472421889474560 50662323600857305831957956970611189203756307151935 4194272 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row292 : Cert := (.advance 524287 [3] (.choose row293 (.advance 4194271 [3, 5, 7, 11, 13, 17, 41, 211] (.choose row396 (.advance 8387537 [3, 17] .tail)))))
theorem ok292 : check row292 [223, 19423, 126943, 131071, 524221] 24157797089752152666208263847994381020692480 12078934241697140178104361156112990601645985 524222 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok293
  apply advance_checked (by decide +kernel)
  apply choose_checked ok396
  apply advance_checked (by decide +kernel)
  decide +kernel

def row401 : Cert := .tail
theorem ok401 : check row401 [262111, 1048573, 4194271, 8662657, 16248703] 14956761760463073423972584731577534363393249446392551868290308579000320 7478392744405691235851748133289902326678240573660731646915590363047935 16248704 = true := by
  decide +kernel

def row402 : Cert := .tail
theorem ok402 : check row402 [126943, 262111, 1048573, 4194271, 17325313] 15947769983576261372930429274001575645145492966028375455631183833989120 7973897672556240312995342336333753995572986239453803272286907306976385 17325314 = true := by
  decide +kernel

def row400 : Cert := (.advance 16248703 [] (.choose row401 (.advance 17325313 [3] (.choose row402 (.advance 17325315 [] .tail)))))
theorem ok400 : check row400 [126943, 262111, 1048573, 4194271, 8662657] 920489520915826482159597758170592212363105971183458808055726080 460245518944231501791358247688440260535147979113208706375862145 8662658 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok401
  apply advance_checked (by decide +kernel)
  apply choose_checked ok402
  apply advance_checked (by decide +kernel)
  decide +kernel

def row403 : Cert := .tail
theorem ok403 : check row403 [223, 19423, 262111, 1048573, 4194271, 16248703] 1726578812237892044678733101500432588172504264440839274537943040 863290875352180195504883563240458709917550766890658564331427455 16248704 = true := by
  decide +kernel

def row399 : Cert := (.advance 8662657 [3, 7, 17, 47, 137] (.choose row400 (.advance 16248703 [3, 5] (.choose row403 (.advance 16777085 [3] .tail)))))
theorem ok399 : check row399 [223, 19423, 126943, 262111, 1048573, 4194271] 106259478432119389009654745480035367015886575596480757760 53129832907412991394136723604367604596966955878918985985 4194272 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok400
  apply advance_checked (by decide +kernel)
  apply choose_checked ok403
  apply advance_checked (by decide +kernel)
  decide +kernel

def row405 : Cert := .tail
theorem ok405 : check row405 [131071, 262111, 1048573, 8662657, 16248703] 3565997093288912455838005911771466982444927140250453921035714560 1783001800409580410004920553128279581047157080136388813912021985 16248704 = true := by
  decide +kernel

def row406 : Cert := .tail
theorem ok406 : check row406 [126943, 131071, 262111, 1048573, 17325313] 3802273668368732731909239380279003279984105219220016120945704960 1901140310808777094516625734563587807171493267710599356190123935 17325314 = true := by
  decide +kernel

def row404 : Cert := (.advance 16248703 [] (.choose row405 (.advance 17325313 [3, 71] (.choose row406 (.advance 17325315 [] .tail)))))
theorem ok404 : check row404 [126943, 131071, 262111, 1048573, 8662657] 219463478028088422057414912092156210270365386694868336640 109731946014988421537701843225781133487833279993879438495 8662658 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok405
  apply advance_checked (by decide +kernel)
  apply choose_checked ok406
  apply advance_checked (by decide +kernel)
  decide +kernel

def row407 : Cert := .tail
theorem ok407 : check row407 [223, 19423, 131071, 262111, 1048573, 16248703] 411651607773146816581932001906512641090636054228442808320 205826203254911329168974432801423348638547858946324299105 16248704 = true := by
  decide +kernel

def row398 : Cert := (.advance 4194271 [3, 5, 7, 11, 13] (.choose row399 (.advance 8662657 [3, 7, 17, 47, 137] (.choose row404 (.advance 16248703 [3, 5] (.choose row407 (.advance 16777169 [3, 71] .tail)))))))
theorem ok398 : check row398 [223, 19423, 126943, 131071, 262111, 1048573] 25334427150198983043935811859611242908396636078080 12667238933157392880464024285595185575030072181535 1048574 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok399
  apply advance_checked (by decide +kernel)
  apply choose_checked ok404
  apply advance_checked (by decide +kernel)
  apply choose_checked ok407
  apply advance_checked (by decide +kernel)
  decide +kernel

def row409 : Cert := .tail
theorem ok409 : check row409 [126943, 262111, 524287, 4194271, 8662657] 877848888982395598364634025038378037566357711695558737920 438925586434355549676902082819641799412294593808164721365 8662658 = true := by
  decide +kernel

def row410 : Cert := .tail
theorem ok410 : check row410 [223, 19423, 262111, 524287, 4194271, 16248703] 1646597009117040900002034287995346621385333094698933288960 823300690893414378879566385211576790473863781435015553835 16248704 = true := by
  decide +kernel

def row408 : Cert := (.advance 8662657 [3, 5, 7, 17, 47, 137] (.choose row409 (.advance 16248703 [3, 5] (.choose row410 (.advance 16777085 [3] .tail)))))
theorem ok408 : check row408 [223, 19423, 126943, 262111, 524287, 4194271] 101337128740670080518546850751625890987080144650240 50668702043074722879701006610286174254884453327445 4194272 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok409
  apply advance_checked (by decide +kernel)
  apply choose_checked ok410
  apply advance_checked (by decide +kernel)
  decide +kernel

def row397 : Cert := (.advance 1048573 [3, 5, 13, 211] (.choose row398 (.advance 4194271 [3, 5, 7, 11, 13] (.choose row408 (.advance 8388593 [3, 5, 17, 137] .tail)))))
theorem ok397 : check row397 [223, 19423, 126943, 131071, 262111, 524287] 24160838577152383183195284128360271099985920 12080454992792483575739623550859296944542795 524288 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok398
  apply advance_checked (by decide +kernel)
  apply choose_checked ok408
  apply advance_checked (by decide +kernel)
  decide +kernel

def row411 : Cert := (.advance 8388543 [3, 7, 17, 137] .tail)
theorem ok411 : check row411 [223, 19423, 126943, 262111, 4194271] 193285233956661377942174626830341131185684480 96643063900258299137115752651288653456760235 4194272 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row291 : Cert := (.advance 524221 [3, 11, 13] (.choose row292 (.advance 524287 [3] (.choose row397 (.advance 4194271 [3, 5, 7, 11, 13, 211] (.choose row411 (.advance 8387553 [3, 17, 137] .tail)))))))
theorem ok291 : check row291 [223, 19423, 126943, 131071, 262111] 46083142427735105863943641907425443840 23041683262778752049430223428883983285 262112 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok292
  apply advance_checked (by decide +kernel)
  apply choose_checked ok397
  apply advance_checked (by decide +kernel)
  apply choose_checked ok411
  apply advance_checked (by decide +kernel)
  decide +kernel

def row416 : Cert := (.advance 8388543 [3, 7, 17] .tail)
theorem ok416 : check row416 [223, 19423, 126943, 1048573, 2096893, 4194271] 891259451069762216392043911474453123533641860195227688249589760 445631573977926073143111940165722561138686186321597794420709085 4194272 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row415 : Cert := (.advance 4194271 [3, 5, 7, 11] (.choose row416 (.advance 8387573 [3, 17] .tail)))
theorem ok415 : check row415 [223, 19423, 126943, 131071, 1048573, 2096893] 212494433138757385403722961094190630348637823249237934080 106247682607520132376546947053665001889168865417040957635 2096894 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok416
  apply advance_checked (by decide +kernel)
  decide +kernel

def row417 : Cert := (.advance 8388543 [3, 5, 7, 17] .tail)
theorem ok417 : check row417 [223, 19423, 126943, 1048447, 1048573, 4194271] 425037913728477556038618981920141468063546302385923031040 212519939728887488843308619069128735294879703600325717345 4194272 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row414 : Cert := (.advance 2096893 [3, 5] (.choose row415 (.advance 4194271 [3, 5, 7, 11] (.choose row417 (.advance 8388585 [3, 5, 7, 17] .tail)))))
theorem ok414 : check row414 [223, 19423, 126943, 131071, 1048447, 1048573] 101337708600795932175743247438444971633586544312320 50669100715925959205618477935528900086541786069695 1048574 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok415
  apply advance_checked (by decide +kernel)
  apply choose_checked ok417
  apply advance_checked (by decide +kernel)
  decide +kernel

def row419 : Cert := (.advance 8388543 [3, 5, 7, 17] .tail)
theorem ok419 : check row419 [223, 19423, 126943, 524287, 2096893, 4194271] 849972868934154591275431120239919284221849731344881418240 424988602584585024736581945334967199363979604969418242145 4194272 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row418 : Cert := (.advance 4194271 [3, 5, 7, 11] (.choose row419 (.advance 8387573 [3, 5, 17] .tail)))
theorem ok418 : check row418 [223, 19423, 126943, 131071, 524287, 2096893] 202650869789597477530172368468215529231735502929920 101325975976417600278232366324199652183652321218495 2096894 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok419
  apply advance_checked (by decide +kernel)
  decide +kernel

def row413 : Cert := (.advance 1048573 [13] (.choose row414 (.advance 2096893 [3, 5] (.choose row418 (.advance 4193789 [3, 5, 7, 11] .tail)))))
theorem ok413 : check row413 [223, 19423, 126943, 131071, 524287, 1048447] 96643354308609532732781136513441084399943680 48321958238411592903515995486750946368580715 1048448 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok414
  apply advance_checked (by decide +kernel)
  apply choose_checked ok418
  apply advance_checked (by decide +kernel)
  decide +kernel

def row421 : Cert := (.advance 8388543 [3, 7, 17] .tail)
theorem ok421 : check row421 [223, 8191, 19423, 126943, 1048573, 4194271] 405397228788149298809878011995007351879679585812480 202699745174422253908217219438969003960028216591135 4194272 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row420 : Cert := (.advance 4194271 [3, 5, 7, 11] (.choose row421 (.advance 4194293 [3] .tail)))
theorem ok420 : check row420 [223, 8191, 19423, 126943, 131071, 1048573] 96654968678271056052129669223886136111267840 48327765462561254126931049385928807165781185 1048574 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok421
  apply advance_checked (by decide +kernel)
  decide +kernel

def row422 : Cert := .tail
theorem ok422 : check row422 [223, 8191, 19423, 126943, 524287, 4194271] 386617662452196315004833242093555010785771520 193310093979553406303821688560518918530257995 4194272 = true := by
  decide +kernel

def row412 : Cert := (.advance 1048447 [3, 5, 211] (.choose row413 (.advance 1048573 [13] (.choose row420 (.advance 4194271 [3, 5, 7, 11] (.choose row422 (.advance 4194297 [5] .tail)))))))
theorem ok412 : check row412 [223, 8191, 19423, 126943, 131071, 524287] 92177536996216820226450082897235804160 46089080552866852500427771252863469845 524288 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok413
  apply advance_checked (by decide +kernel)
  apply choose_checked ok420
  apply advance_checked (by decide +kernel)
  apply choose_checked ok422
  apply advance_checked (by decide +kernel)
  decide +kernel

def row424 : Cert := (.advance 4193787 [3, 5, 7, 11] .tail)
theorem ok424 : check row424 [223, 19423, 126943, 131071, 2096893] 386525859431452708301872956215315874541731840 193264330369468631261565452365211519995064385 2096894 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row423 : Cert := (.advance 2096893 [3, 5, 13] (.choose row424 (.advance 4193789 [3, 5, 7, 11] .tail)))
theorem ok423 : check row423 [223, 19423, 126943, 131071, 1048447] 184332569710940423455774567629701775360 92166996775452362739331693303001879445 1048448 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok424
  apply advance_checked (by decide +kernel)
  decide +kernel

def row425 : Cert := .tail
theorem ok425 : check row425 [223, 8191, 19423, 126943, 4194271] 737414669899361257562319263636693975040 368710446720123532156665506794024872885 4194272 = true := by
  decide +kernel

def row147 : Cert := (.advance 155383 [] (.choose row148 (.advance 262111 [3, 5] (.choose row291 (.advance 524287 [3, 11, 13] (.choose row412 (.advance 1048447 [3, 5, 211] (.choose row423 (.advance 4194271 [3, 5, 7, 11, 13] (.choose row425 (.advance 4194273 [] .tail)))))))))))
theorem ok147 : check row147 [223, 8191, 19423, 126943, 131071] 175814699165757790043735662264320 87908112451513870266529155315435 131072 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok148
  apply advance_checked (by decide +kernel)
  apply choose_checked ok291
  apply advance_checked (by decide +kernel)
  apply choose_checked ok412
  apply advance_checked (by decide +kernel)
  apply choose_checked ok423
  apply advance_checked (by decide +kernel)
  apply choose_checked ok425
  apply advance_checked (by decide +kernel)
  decide +kernel

def row431 : Cert := (.advance 32497407 [3, 5, 7, 1447] .tail)
theorem ok431 : check row431 [223, 155383, 524221, 1048573, 16248703] 255824085216860957182375118112697442499852830733414511285370880 127912199487967223204354901676937812321504656407922014954776965 16248704 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row430 : Cert := (.advance 16248703 [3, 5, 7, 17, 41, 47, 89] (.choose row431 (.advance 33554337 [3, 5, 7, 1447] .tail)))
theorem ok430 : check row430 [223, 126943, 155383, 524221, 1048573] 15744276295319365604935330110801294829412415336842526720 7872148287033569584252657069117320460685671736871676155 1048574 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok431
  apply advance_checked (by decide +kernel)
  decide +kernel

def row432 : Cert := .tail
theorem ok432 : check row432 [223, 155383, 524221, 524287, 16248703] 243973324931631870695225246966544509495612928351660933120 121986928414108720331684014061908720061936228005033521705 16248704 = true := by
  decide +kernel

def row433 : Cert := .tail
theorem ok433 : check row433 [223, 126943, 155383, 524221, 16777183] 251908420725109849678965281772820717270598645389480427520 125954485204843844022534192550089439494024565011137954505 16777184 = true := by
  decide +kernel

def row429 : Cert := (.advance 1048573 [3, 17, 211] (.choose row430 (.advance 16248703 [3, 5, 7, 17, 41, 47, 89] (.choose row432 (.advance 16777183 [1447] (.choose row433 (.advance 16777185 [] .tail)))))))
theorem ok429 : check row429 [223, 126943, 155383, 524221, 524287] 15014940571976193959544419479027035602077121249280 7507487115378299445296280820808203587814746075735 524288 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok430
  apply advance_checked (by decide +kernel)
  apply choose_checked ok432
  apply advance_checked (by decide +kernel)
  apply choose_checked ok433
  apply advance_checked (by decide +kernel)
  decide +kernel

def row428 : Cert := (.advance 524287 [] (.choose row429 (.advance 8387537 [3, 5, 7, 17, 41, 89, 211] .tail)))
theorem ok428 : check row428 [223, 126943, 155383, 524221] 28638726371719730300034369428686209873346560 14319422597505372907007575661437730837908905 524222 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok429
  apply advance_checked (by decide +kernel)
  decide +kernel

def row435 : Cert := (.advance 8388585 [3, 5, 7, 13, 17, 89, 137] .tail)
theorem ok435 : check row435 [223, 126943, 155383, 262111, 1048573] 30033604647113943338767411727858225769640372469760 15016850311287738538236081860736827522525178764055 1048574 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row434 : Cert := (.advance 1048573 [3, 211] (.choose row435 (.advance 8388593 [3, 5, 7, 13, 17, 89, 137] .tail)))
theorem ok434 : check row434 [223, 126943, 155383, 262111, 524287] 28642332011964766758252075416573580662538240 14321225428546928576490222293285090806768035 524288 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok435
  apply advance_checked (by decide +kernel)
  decide +kernel

def row427 : Cert := (.advance 524221 [3, 5, 13] (.choose row428 (.advance 524287 [] (.choose row434 (.advance 4193777 [3, 5, 7, 13, 89, 211] .tail)))))
theorem ok427 : check row427 [223, 126943, 155383, 262111] 54630912803582700268272543748042260480 27315621841752567918888361323635891805 262112 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok428
  apply advance_checked (by decide +kernel)
  apply choose_checked ok434
  apply advance_checked (by decide +kernel)
  decide +kernel

def row439 : Cert := (.advance 4193787 [3, 5, 7] .tail)
theorem ok439 : check row439 [223, 126943, 155383, 1048573, 2096893] 251909141531621380413605412190702185868017116758419701760 125955273604415169862631659741969077740649921150338939355 2096894 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row438 : Cert := (.advance 2096893 [3, 5, 89] (.choose row439 (.advance 4194293 [3, 5, 7] .tail)))
theorem ok438 : check row438 [223, 126943, 155383, 1048447, 1048573] 120134418588455773355069646911432903078561489879040 60067573121001009523438563504179315654470648311735 1048574 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok439
  apply advance_checked (by decide +kernel)
  decide +kernel

def row440 : Cert := (.advance 4193787 [3, 5, 7] .tail)
theorem ok440 : check row440 [223, 126943, 155383, 524287, 2096893] 240239736567587390507112909714242567399169840906240 120120653120398074204305908832259726066425438334135 2096894 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row437 : Cert := (.advance 1048573 [] (.choose row438 (.advance 2096893 [3, 5, 89] (.choose row440 (.advance 4193789 [3, 5, 7] .tail)))))
theorem ok437 : check row437 [223, 126943, 155383, 524287, 1048447] 114569328047859067033008301666294322650152960 57285065628240484471218087347451551446080195 1048448 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok438
  apply advance_checked (by decide +kernel)
  apply choose_checked ok440
  apply advance_checked (by decide +kernel)
  decide +kernel

def row441 : Cert := (.advance 4194293 [3, 5, 7, 89] .tail)
theorem ok441 : check row441 [223, 8191, 126943, 155383, 1048573] 114583096718631513775666172200655543315988480 57291950018456831412020410668521456644418505 1048574 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row436 : Cert := (.advance 1048447 [3, 211] (.choose row437 (.advance 1048573 [] (.choose row441 (.advance 4194297 [3, 5, 7, 89] .tail)))))
theorem ok436 : check row436 [223, 8191, 126943, 155383, 524287] 109275164860688433792623288581116395520 54638017590055085732724770396073002685 524288 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok437
  apply advance_checked (by decide +kernel)
  apply choose_checked ok441
  apply advance_checked (by decide +kernel)
  decide +kernel

def row443 : Cert := (.advance 4193787 [3, 5, 7] .tail)
theorem ok443 : check row443 [223, 126943, 155383, 2096893] 458220933089422970785356349400029310987796480 229112400498959680870030935026540284360332105 2096894 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row442 : Cert := (.advance 2096893 [3, 5, 89] (.choose row443 (.advance 4193789 [3, 5, 7] .tail)))
theorem ok442 : check row442 [223, 126943, 155383, 1048447] 218523651214330801073090174992169041920 109262800008851038593781816729103623485 1048448 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok443
  apply advance_checked (by decide +kernel)
  decide +kernel

def row426 : Cert := (.advance 262111 [3, 5] (.choose row427 (.advance 524287 [3, 5, 13] (.choose row436 (.advance 1048447 [3, 211] (.choose row442 (.advance 2486129 [3, 5, 7, 89] .tail)))))))
theorem ok426 : check row426 [223, 8191, 126943, 155383] 208425836297394626221891953623040 104213946922306076123811520018755 155384 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok427
  apply advance_checked (by decide +kernel)
  apply choose_checked ok436
  apply advance_checked (by decide +kernel)
  apply choose_checked ok442
  apply advance_checked (by decide +kernel)
  decide +kernel

def row447 : Cert := (.advance 4194293 [3, 5, 7, 11, 41] .tail)
theorem ok447 : check row447 [223, 19423, 126943, 524221, 1048573] 101324951702359094919266656224587440337566386094080 50662867154280517072348050102761051470789415424285 1048574 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row446 : Cert := (.advance 1048573 [3, 5, 17, 211] (.choose row447 (.advance 4194297 [3, 5, 7, 11, 41] .tail)))
theorem ok446 : check row446 [223, 19423, 126943, 524221, 524287] 96631188359008610664833055391977524082769920 48316013433762377128104624191888453613424545 524288 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok447
  apply advance_checked (by decide +kernel)
  decide +kernel

def row445 : Cert := (.advance 524287 [] (.choose row446 (.advance 2096885 [3, 5, 17, 211] .tail)))
theorem ok445 : check row445 [223, 19423, 126943, 524221] 184309365003602238969484434875445411840 92155657938805229059855812163735613535 524222 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok446
  apply advance_checked (by decide +kernel)
  decide +kernel

def row449 : Cert := (.advance 4194293 [3, 5, 7, 11, 13] .tail)
theorem ok449 : check row449 [223, 19423, 126943, 262111, 1048573] 193286339952079643584715361477746909396336640 96644100778642055683286343169695703664655585 1048574 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row448 : Cert := (.advance 1048573 [3, 5, 211] (.choose row449 (.advance 2097149 [3, 5, 13] .tail)))
theorem ok448 : check row448 [223, 19423, 126943, 262111, 524287] 184332569710940423455774567629701775360 92167260437415473870952564265621662645 524288 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok449
  apply advance_checked (by decide +kernel)
  decide +kernel

def row444 : Cert := (.advance 524221 [3, 13] (.choose row445 (.advance 524287 [] (.choose row448 (.advance 2096889 [3, 5, 13, 211] .tail)))))
theorem ok444 : check row444 [223, 19423, 126943, 262111] 351586474820977065002011428126720 175795433488557743890183361909835 262112 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok445
  apply advance_checked (by decide +kernel)
  apply choose_checked ok448
  apply advance_checked (by decide +kernel)
  decide +kernel

def row453 : Cert := .tail
theorem ok453 : check row453 [223, 19423, 126943, 1048573, 2096893] 1621203866109904368619712532762074511326887689584640 810611673120065707719838462006584232127387945594685 2096894 = true := by
  decide +kernel

def row452 : Cert := (.advance 2096893 [3, 5] (.choose row453 (.advance 2097147 [5] .tail)))
theorem ok452 : check row452 [223, 19423, 126943, 1048447, 1048573] 773145359808318574338861445910987637585346560 386577509257776008465781736124153322142516545 1048574 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok453
  apply advance_checked (by decide +kernel)
  decide +kernel

def row454 : Cert := .tail
theorem ok454 : check row454 [223, 19423, 126943, 524287, 2096893] 1546103437725810833207491824861263498166927360 773061744981098795906282597402931633875169345 2096894 = true := by
  decide +kernel

def row451 : Cert := (.advance 1048573 [] (.choose row452 (.advance 2096893 [3, 5] (.choose row454 (.advance 2096895 [] .tail)))))
theorem ok451 : check row451 [223, 19423, 126943, 524287, 1048447] 737330278843761693823098270518807101440 368670096653047530754446029150238774165 1048448 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok452
  apply advance_checked (by decide +kernel)
  apply choose_checked ok454
  apply advance_checked (by decide +kernel)
  decide +kernel

def row455 : Cert := (.advance 2097147 [3, 5] .tail)
theorem ok455 : check row455 [223, 8191, 19423, 126943, 1048573] 737418889452141235749280313292588318720 368714402595244212121148456835827964735 1048574 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row450 : Cert := (.advance 1048447 [3, 5, 211] (.choose row451 (.advance 1048573 [] (.choose row455 (.advance 2097149 [3, 5] .tail)))))
theorem ok450 : check row450 [223, 8191, 19423, 126943, 524287] 703258796663031160174942649057280 351634461878423545257362584041195 524288 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok451
  apply advance_checked (by decide +kernel)
  apply choose_checked ok455
  apply advance_checked (by decide +kernel)
  decide +kernel

def row457 : Cert := .tail
theorem ok457 : check row457 [223, 19423, 126943, 2096893] 2948958278133031526961311006281401630720 1474501074756953340262647361851298303935 2096894 = true := by
  decide +kernel

def row456 : Cert := (.advance 2096893 [3, 5] (.choose row457 (.advance 2096895 [] .tail)))
theorem ok456 : check row456 [223, 19423, 126943, 1048447] 1406345899283908260008045712506880 703183746026599039751979410418795 1048448 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok457
  apply advance_checked (by decide +kernel)
  decide +kernel

def row146 : Cert := (.advance 131071 [3] (.choose row147 (.advance 155383 [] (.choose row426 (.advance 262111 [3, 5] (.choose row444 (.advance 524287 [3, 13] (.choose row450 (.advance 1048447 [3, 5, 211] (.choose row456 (.advance 2031089 [3, 5] .tail)))))))))))
theorem ok146 : check row146 [223, 8191, 19423, 126943] 1341359704328596420621762560 670690789354730415320926485 126944 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok147
  apply advance_checked (by decide +kernel)
  apply choose_checked ok426
  apply advance_checked (by decide +kernel)
  apply choose_checked ok444
  apply advance_checked (by decide +kernel)
  apply choose_checked ok450
  apply advance_checked (by decide +kernel)
  apply choose_checked ok456
  apply advance_checked (by decide +kernel)
  decide +kernel

def row468 : Cert := (.advance 67108335 [3, 5, 17, 29, 31] .tail)
theorem ok468 : check row468 [155383, 524221, 1048573, 28308493, 33554167] 1621900252739321889016088979393617569144869515457867619857436642874632741882567926522839040 810950610267021115027627018196941469322653041652302688689848579131640373037352429207911745 33554168 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row467 : Cert := (.advance 33554167 [3] (.choose row468 (.advance 56616987 [3, 5, 31] .tail)))
theorem ok467 : check row467 [155383, 524221, 1048573, 4194271, 28308493] 48336774517530039457872684531877457642367097746481677622208860695775044753980129280 24168402400423801759931248425775000443988165215137144924201175345275010791874297735 28308494 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok468
  apply advance_checked (by decide +kernel)
  decide +kernel

def row469 : Cert := (.advance 67108335 [3, 5, 17, 29, 31] .tail)
theorem ok469 : check row469 [155383, 524221, 1048573, 14154247, 33554167] 57293766766233551280265526643473777486886780888374620700678624686803640698179420160 28646901488787167689485520059190062477810211997237107912803715094676370552023112965 33554168 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row466 : Cert := (.advance 28308493 [3, 7, 1447] (.choose row467 (.advance 33554167 [3] (.choose row469 (.advance 56616989 [3, 5, 31] .tail)))))
theorem ok466 : check row466 [155383, 524221, 1048573, 4194271, 14154247] 1707500742269441795733559140655008268626621315372046200063092748620786565120 853750936173953228804205452610105399958527118173939705098437255041270151395 14154248 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok467
  apply advance_checked (by decide +kernel)
  apply choose_checked ok469
  apply advance_checked (by decide +kernel)
  decide +kernel

def row470 : Cert := .tail
theorem ok470 : check row470 [155383, 524221, 1048573, 1769281, 33554167] 4047814250974940617139499508802853919677455198494093130251683076826380369920 2023908547645605427790367093296454589057984645685292047878189146669290888595 33554168 = true := by
  decide +kernel

def row465 : Cert := (.advance 14154247 [3, 5, 7, 47] (.choose row466 (.advance 33554167 [3, 7, 1447] (.choose row470 (.advance 33554169 [] .tail)))))
theorem ok465 : check row465 [155383, 524221, 1048573, 1769281, 4194271] 120635214408384097532667163995926047687353034606433785819147209277440 60317651385760982467255619646181488846317795512113057310532821353285 4194272 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok466
  apply advance_checked (by decide +kernel)
  apply choose_checked ok470
  apply advance_checked (by decide +kernel)
  decide +kernel

def row472 : Cert := .tail
theorem ok472 : check row472 [131071, 155383, 524221, 1048573, 28308493] 11524473023573587849780053494832346982352860698228841053276673686345340682240 5762241495703020086191676318906193816276574693227296215290136318152787645785 28308494 = true := by
  decide +kernel

def row471 : Cert := (.advance 28308493 [3, 7, 71, 1447] (.choose row472 (.advance 28308495 [] .tail)))
theorem ok471 : check row471 [131071, 155383, 524221, 1048573, 14154247] 407103006736196840770832015819433806063751067019984922309066447912960 203551686615851295446623609349540218063765340430778007691548127205245 14154248 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok472
  apply advance_checked (by decide +kernel)
  decide +kernel

def row464 : Cert := (.advance 4194271 [3, 5, 7, 13, 41] (.choose row465 (.advance 14154247 [3, 5, 7, 47] (.choose row471 (.advance 28308497 [3, 7, 71, 1447] .tail)))))
theorem ok464 : check row464 [131071, 155383, 524221, 1048573, 1769281] 28761895844710142196945540011693578215087870935989317292523520 14380961884856982886240688702799959479565768523806176880447835 1769282 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok465
  apply advance_checked (by decide +kernel)
  apply choose_checked ok471
  apply advance_checked (by decide +kernel)
  decide +kernel

def row475 : Cert := (.advance 32497647 [3, 5, 7, 1447] .tail)
theorem ok475 : check row475 [223, 155383, 524221, 1048573, 4194271, 16248823] 2250251901272506346426137253709992829000789507657300782411788436824727224320 1125126787501780979837124435303797385493690163420704049897761843688197105965 16248824 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row476 : Cert := .tail
theorem ok476 : check row476 [223, 155383, 524221, 1048573, 2031103, 33554167] 4646818153585582053756555489926146203755284891544788526208210168912795402240 2323410878683845088033669029563822143118837419158027319753919027202257149485 33554168 = true := by
  decide +kernel

def row474 : Cert := (.advance 16248823 [3, 5, 7, 17, 47] (.choose row475 (.advance 33554167 [3, 5, 7, 1447] (.choose row476 (.advance 33554169 [] .tail)))))
theorem ok474 : check row474 [223, 155383, 524221, 1048573, 2031103, 4194271] 138487062280476811517321946111915104071580165288103359505388724551680 69243586904834952035425854248261390101528594620096732538582138760955 4194272 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok475
  apply advance_checked (by decide +kernel)
  apply choose_checked ok476
  apply advance_checked (by decide +kernel)
  decide +kernel

def row477 : Cert := (.advance 32497647 [3, 5, 7, 71, 1447] .tail)
theorem ok477 : check row477 [223, 131071, 155383, 524221, 1048573, 16248823] 536505954137572943868718398260769170192297854706919527968569619906560 268253240551643177047244785876686886825789311997413626801358768588915 16248824 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row473 : Cert := (.advance 4194271 [3, 5, 7, 41] (.choose row474 (.advance 16248823 [3, 5, 7, 17, 47] (.choose row477 (.advance 32497649 [3, 5, 7, 71, 1447] .tail)))))
theorem ok473 : check row473 [223, 131071, 155383, 524221, 1048573, 2031103] 33018140521281598217121337412527157054091905648489978595901440 16509087492161320056673937913945329260204835266986022729237605 2031104 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok474
  apply advance_checked (by decide +kernel)
  apply choose_checked ok477
  apply advance_checked (by decide +kernel)
  decide +kernel

def row479 : Cert := (.advance 28308509 [3, 7, 47, 197, 1447] .tail)
theorem ok479 : check row479 [155383, 524221, 1048573, 4194271, 7077127] 482540857633536390130668655983704190749412138425735143276588837109760 241270707817896910985615830215619487020136722883054836933714437890595 7077128 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row480 : Cert := .tail
theorem ok480 : check row480 [223, 3967, 155383, 524221, 1048573, 33554167] 2287828763857282568374911127114193169702430250516363773695591249346560 1143915832276278006597237574639898687126569858425706288530871662934995 33554168 = true := by
  decide +kernel

def row478 : Cert := (.advance 7077127 [3, 5] (.choose row479 (.advance 33554167 [3, 5, 7, 11, 17, 47, 1447] (.choose row480 (.advance 33554169 [] .tail)))))
theorem ok478 : check row478 [223, 3967, 155383, 524221, 1048573, 4194271] 68183146840573801990110770355390518689136629777748140669009920 34091617660372197783876964510544955180278200869230527717492485 4194272 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok479
  apply advance_checked (by decide +kernel)
  apply choose_checked ok480
  apply advance_checked (by decide +kernel)
  decide +kernel

def row481 : Cert := (.advance 28308509 [3, 7, 47, 71, 197, 1447] .tail)
theorem ok481 : check row481 [131071, 155383, 524221, 1048573, 7077127] 115047583378840568787782160046774312860351483743957269170094080 57523871923844909159569286346928819577975939771906688178640445 7077128 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row463 : Cert := (.advance 1769281 [3, 89] (.choose row464 (.advance 2031103 [5] (.choose row473 (.advance 4194271 [3, 5, 7, 41] (.choose row478 (.advance 7077127 [3, 5] (.choose row481 (.advance 16777169 [3, 5, 7, 17, 47, 71, 1447] .tail)))))))))
theorem ok463 : check row463 [223, 3967, 131071, 155383, 524221, 1048573] 16256253013770638144142957432276809584389526901867151360 8128138992538202177178576327219904288558893993552283035 1048574 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok464
  apply advance_checked (by decide +kernel)
  apply choose_checked ok473
  apply advance_checked (by decide +kernel)
  apply choose_checked ok478
  apply advance_checked (by decide +kernel)
  apply choose_checked ok481
  apply advance_checked (by decide +kernel)
  decide +kernel

def row484 : Cert := .tail
theorem ok484 : check row484 [155383, 524221, 524287, 4194271, 14154247] 1628402709078655198139148158027004549632759648219435347493922935930880 814202669889414689110062392041474842436842373562870401105537959723615 14154248 = true := by
  decide +kernel

def row483 : Cert := (.advance 14154247 [3, 5, 7, 47] (.choose row484 (.advance 16777085 [3, 1447] .tail)))
theorem ok483 : check row483 [155383, 524221, 524287, 1769281, 4194271] 115046925070032346341476294468417152902277793085117298177474560 57523559528770035531389440359594886427857474407707481797197545 4194272 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok484
  apply advance_checked (by decide +kernel)
  decide +kernel

def row485 : Cert := .tail
theorem ok485 : check row485 [131071, 155383, 524221, 524287, 14154247] 388244422173539340829385447111442593525827521014239264285655040 194122570975841734859302699334753248523245725791888602597576065 14154248 = true := by
  decide +kernel

def row482 : Cert := (.advance 4194271 [3, 7, 13, 41] (.choose row483 (.advance 14154247 [3, 5, 47] (.choose row485 (.advance 14154249 [] .tail)))))
theorem ok482 : check row482 [131071, 155383, 524221, 524287, 1769281] 27429533675935262744399098214998253070444118332124692480 13714793233143503491164362140547162171413691296463075895 1769282 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok483
  apply advance_checked (by decide +kernel)
  apply choose_checked ok485
  apply advance_checked (by decide +kernel)
  decide +kernel

def row488 : Cert := .tail
theorem ok488 : check row488 [223, 155383, 524221, 524287, 4194271, 16248823] 2146011536880092722522337244400483732193235296371358418587327586631680 1073007589840460301607159859450698602284905450951630501546160204094705 16248824 = true := by
  decide +kernel

def row487 : Cert := (.advance 16248823 [3, 5, 7, 17, 47] (.choose row488 (.advance 16777085 [3, 1447] .tail)))
theorem ok487 : check row487 [223, 155383, 524221, 524287, 2031103, 4194271] 132071806358422783244026598134147045484229215380224342302392320 66036019337552036944901169730921347489901604008587606717493335 4194272 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok488
  apply advance_checked (by decide +kernel)
  decide +kernel

def row489 : Cert := .tail
theorem ok489 : check row489 [223, 131071, 155383, 524221, 524287, 16248823] 511652924960539689014526774706190664838435679987220289620541440 255826957733646753299240764235477059609382763047888536898583855 16248824 = true := by
  decide +kernel

def row486 : Cert := (.advance 4194271 [3, 5, 7, 41] (.choose row487 (.advance 16248823 [3, 5, 17, 47] (.choose row489 (.advance 16248825 [] .tail)))))
theorem ok486 : check row486 [223, 131071, 155383, 524221, 524287, 2031103] 31488612650401019114646498399280505766967238982170050560 15744337773489609265805945712835757987479016975438069385 2031104 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok487
  apply advance_checked (by decide +kernel)
  apply choose_checked ok489
  apply advance_checked (by decide +kernel)
  decide +kernel

def row491 : Cert := (.advance 14154255 [3, 7, 47, 197] .tail)
theorem ok491 : check row491 [155383, 524221, 524287, 4194271, 7077127] 460187700280129385365905177873668611609111172340469192709898240 230094335652259700550763590341940415231115738134640923363194015 7077128 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row490 : Cert := (.advance 7077127 [3, 5] (.choose row491 (.advance 16777085 [3, 5, 7, 17, 47, 1447] .tail)))
theorem ok490 : check row490 [223, 3967, 155383, 524221, 524287, 4194271] 65024639978269346741489651999182240537278847060625326080 32512393186141735276301186956506561946834603665391467945 4194272 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok491
  apply advance_checked (by decide +kernel)
  decide +kernel

def row492 : Cert := (.advance 14154255 [3, 47, 197] .tail)
theorem ok492 : check row492 [131071, 155383, 524221, 524287, 7077127] 109718134703741050977596392859993012281776473328498769920 54859196187432738740716465469670513715283475515683398465 7077128 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row493 : Cert := .tail
theorem ok493 : check row493 [223, 3967, 131071, 155383, 524221, 16777183] 260100048220330210306287318916428953350232430429874421760 130050340154904858715152305772927793765085855545992002985 16777184 = true := by
  decide +kernel

def row462 : Cert := (.advance 1048573 [3, 13, 17] (.choose row463 (.advance 1769281 [3, 89] (.choose row482 (.advance 2031103 [5] (.choose row486 (.advance 4194271 [3, 7, 41] (.choose row490 (.advance 7077127 [3, 5] (.choose row492 (.advance 16777183 [3, 5, 17, 47, 71, 1447] (.choose row493 (.advance 16777185 [] .tail)))))))))))))
theorem ok462 : check row462 [223, 3967, 131071, 155383, 524221, 524287] 15503200550243128424072080208241678302522785136640 7751619574925353005635827288343209570109943698295 524288 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok463
  apply advance_checked (by decide +kernel)
  apply choose_checked ok482
  apply advance_checked (by decide +kernel)
  apply choose_checked ok486
  apply advance_checked (by decide +kernel)
  apply choose_checked ok490
  apply advance_checked (by decide +kernel)
  apply choose_checked ok492
  apply advance_checked (by decide +kernel)
  apply choose_checked ok493
  apply advance_checked (by decide +kernel)
  decide +kernel

def row495 : Cert := (.advance 8388543 [3, 5, 7] .tail)
theorem ok495 : check row495 [155383, 524221, 1769281, 4194271] 219434595241608326609566296517214113049083315057978245120 109717691891597608812328820587950657612829374765552992535 4194272 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row494 : Cert := (.advance 4194271 [3, 7, 13, 41] (.choose row495 (.advance 7077125 [3, 5] .tail)))
theorem ok494 : check row494 [131071, 155383, 524221, 1769281] 52317683555479550827787586622234827175987469352960 26158942016764679443061457065590339206224246064585 1769282 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok495
  apply advance_checked (by decide +kernel)
  decide +kernel

def row497 : Cert := (.advance 8388543 [3, 5, 7, 17] .tail)
theorem ok497 : check row497 [223, 155383, 524221, 2031103, 4194271] 251906979290814939964345165508550730675180845985840496640 125953951437956762126280395529397729659330870322147233705 4194272 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row496 : Cert := (.advance 4194271 [3, 5, 7, 41] (.choose row497 (.advance 8124413 [3, 5, 17] .tail)))
theorem ok496 : check row496 [223, 131071, 155383, 524221, 2031103] 60059762287904775838177677916108142408308484997120 30029998404480006686806931533369620050619254292855 2031104 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok497
  apply advance_checked (by decide +kernel)
  decide +kernel

def row499 : Cert := .tail
theorem ok499 : check row499 [155383, 524221, 4194271, 7077127] 877738380966433306438265186068856452196333260231912980480 438870953604151353267892567128195845464632421049236245345 7077128 = true := by
  decide +kernel

def row498 : Cert := (.advance 7077127 [3, 5] (.choose row499 (.advance 8388543 [3, 5, 7, 17] .tail)))
theorem ok498 : check row498 [223, 3967, 155383, 524221, 4194271] 124024658161677068217257789610256653856809324380160 62012586972672859094925464405004438307329008091735 4194272 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok499
  apply advance_checked (by decide +kernel)
  decide +kernel

def row500 : Cert := .tail
theorem ok500 : check row500 [131071, 155383, 524221, 7077127] 209270734221918203311150346488939308703949877411840 104635812422266313566265166730570305415323049237695 7077128 = true := by
  decide +kernel

def row461 : Cert := (.advance 524287 [3] (.choose row462 (.advance 1769281 [3, 13, 17, 89] (.choose row494 (.advance 2031103 [5] (.choose row496 (.advance 4194271 [3, 7, 41] (.choose row498 (.advance 7077127 [3, 5] (.choose row500 (.advance 8387537 [3, 5, 17] .tail)))))))))))
theorem ok461 : check row461 [223, 3967, 131071, 155383, 524221] 29570008373724228714126739899142605404897280 14785069198598006446156069649530142021659785 524222 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok462
  apply advance_checked (by decide +kernel)
  apply choose_checked ok494
  apply advance_checked (by decide +kernel)
  apply choose_checked ok496
  apply advance_checked (by decide +kernel)
  apply choose_checked ok498
  apply advance_checked (by decide +kernel)
  apply choose_checked ok500
  apply advance_checked (by decide +kernel)
  decide +kernel

def row504 : Cert := (.advance 8388543 [3, 5, 7, 137] .tail)
theorem ok504 : check row504 [155383, 262111, 1048573, 1769281, 4194271] 230122380228956620539899439542648053090776492795864702013931520 115061493884756586377225673229766622943983158843527934421804585 4194272 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row505 : Cert := .tail
theorem ok505 : check row505 [131071, 155383, 262111, 1048573, 14154247] 776585123738028622932330226162644463726724683473766691037511680 388293652134979894827989739727214701554812455874102730893169345 14154248 = true := by
  decide +kernel

def row503 : Cert := (.advance 4194271 [3, 5, 7, 13] (.choose row504 (.advance 14154247 [3, 5, 7, 47, 137] (.choose row505 (.advance 14154249 [] .tail)))))
theorem ok503 : check row503 [131071, 155383, 262111, 1048573, 1769281] 54865869507022105514353728023039052567591346673717084160 27433013719131783896945541484984309059663326199839718135 1769282 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok504
  apply advance_checked (by decide +kernel)
  apply choose_checked ok505
  apply advance_checked (by decide +kernel)
  decide +kernel

def row508 : Cert := .tail
theorem ok508 : check row508 [223, 155383, 262111, 1048573, 4194271, 16248823] 4292555255736131536688916630187197082535241763331757885803702318530560 2146283318489303137106534143622245933477846487303454172758744582319665 16248824 = true := by
  decide +kernel

def row507 : Cert := (.advance 16248823 [3, 5, 7, 17, 47, 137] (.choose row508 (.advance 16777085 [3] .tail)))
theorem ok507 : check row507 [223, 155383, 262111, 1048573, 2031103, 4194271] 264176364747143026270019087546717047494344314599737057020477440 132088540720106504766931989081439679260328362694544347781912855 4194272 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok508
  apply advance_checked (by decide +kernel)
  decide +kernel

def row509 : Cert := .tail
theorem ok509 : check row509 [223, 131071, 155383, 262111, 1048573, 16248823] 1023432732959648667680330848878469751731704992745286401502740480 511717845243977591602100613818765152151076191143455959988933615 16248824 = true := by
  decide +kernel

def row506 : Cert := (.advance 4194271 [3, 5, 7, 13] (.choose row507 (.advance 16248823 [3, 5, 7, 17, 47, 137] (.choose row509 (.advance 16248825 [] .tail)))))
theorem ok506 : check row506 [223, 131071, 155383, 262111, 1048573, 2031103] 62985034052904300500782755039901333889252846405702123520 31492609972056289344902126992137532186243655380051586505 2031104 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok507
  apply advance_checked (by decide +kernel)
  apply choose_checked ok509
  apply advance_checked (by decide +kernel)
  decide +kernel

def row511 : Cert := (.advance 14154255 [3, 7, 47, 137, 197] .tail)
theorem ok511 : check row511 [155383, 262111, 1048573, 4194271, 7077127] 920489520915826482159597758170592212363105971183458808055726080 460246170637759477368544621859138582811708655095951587085817695 7077128 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row510 : Cert := (.advance 7077127 [3, 5] (.choose row511 (.advance 8388543 [5, 7, 17, 137] .tail)))
theorem ok510 : check row510 [223, 3967, 155383, 262111, 1048573, 4194271] 130065405192025138185941777253511906576100640144343695360 65032911043953213976313357363678592006573946616466199785 4194272 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok511
  apply advance_checked (by decide +kernel)
  decide +kernel

def row512 : Cert := .tail
theorem ok512 : check row512 [131071, 155383, 262111, 1048573, 7077127] 219463478028088422057414912092156210270365386694868336640 109732101392055848887338138584545105171246363216862140545 7077128 = true := by
  decide +kernel

def row502 : Cert := (.advance 1769281 [3, 89] (.choose row503 (.advance 2031103 [5] (.choose row506 (.advance 4194271 [3, 5, 7, 13] (.choose row510 (.advance 7077127 [3, 5] (.choose row512 (.advance 8388585 [3, 5, 7, 17, 137] .tail)))))))))
theorem ok502 : check row502 [223, 3967, 131071, 155383, 262111, 1048573] 31010245685550469351043942131915122952469615738880 15505176237766518657548202622977531019472501089335 1048574 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok503
  apply advance_checked (by decide +kernel)
  apply choose_checked ok506
  apply advance_checked (by decide +kernel)
  apply choose_checked ok510
  apply advance_checked (by decide +kernel)
  apply choose_checked ok512
  apply advance_checked (by decide +kernel)
  decide +kernel

def row514 : Cert := (.advance 8388543 [3, 5, 7, 137] .tail)
theorem ok514 : check row514 [155383, 262111, 524287, 1769281, 4194271] 219462222245598899591158506259594509391589427923889684480 109731505469582553028950462418702963879465863457792575645 4194272 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row513 : Cert := (.advance 4194271 [3, 7, 13] (.choose row514 (.advance 7077125 [3, 5] .tail)))
theorem ok513 : check row513 [131071, 155383, 262111, 524287, 1769281] 52324270396769427350243023404203282331615457443840 26162235456312325319215296870112342259111503156995 1769282 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok514
  apply advance_checked (by decide +kernel)
  decide +kernel

def row516 : Cert := (.advance 8388543 [3, 5, 7, 17, 137] .tail)
theorem ok516 : check row516 [223, 155383, 262111, 524287, 2031103, 4194271] 251938694595844476660702141715050199122183379141326274560 125969809178861657478241370969345652863776163123162953635 4194272 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row515 : Cert := (.advance 4194271 [3, 5, 7, 13] (.choose row516 (.advance 8124413 [3, 5, 17] .tail)))
theorem ok515 : check row515 [223, 131071, 155383, 262111, 524287, 2031103] 60067323863555934536601856464018117833603395092480 30033779214281017482714247832184818974209383018685 2031104 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok516
  apply advance_checked (by decide +kernel)
  decide +kernel

def row518 : Cert := .tail
theorem ok518 : check row518 [155383, 262111, 524287, 4194271, 7077127] 877848888982395598364634025038378037566357711695558737920 438926207939513488682757063036277476925029211219392056715 7077128 = true := by
  decide +kernel

def row517 : Cert := (.advance 7077127 [3, 5] (.choose row518 (.advance 8388543 [5, 7, 17, 137] .tail)))
theorem ok517 : check row517 [223, 3967, 155383, 262111, 524287, 4194271] 124040272972651561249794270364811550330354023792640 62020394425522318404453821873802388585796073918045 4194272 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok518
  apply advance_checked (by decide +kernel)
  decide +kernel

def row519 : Cert := .tail
theorem ok519 : check row519 [131071, 155383, 262111, 524287, 7077127] 209297081587077709400972093616813129326461829775360 104648986186041266451966757283036188392459431262165 7077128 = true := by
  decide +kernel

def row501 : Cert := (.advance 1048573 [3, 13] (.choose row502 (.advance 1769281 [3, 89] (.choose row513 (.advance 2031103 [5] (.choose row515 (.advance 4194271 [3, 7, 13] (.choose row517 (.advance 7077127 [3, 5] (.choose row519 (.advance 8388593 [3, 5, 17, 137] .tail)))))))))))
theorem ok501 : check row501 [223, 3967, 131071, 155383, 262111, 524287] 29573731263173099229090118705894980184965120 14786930655058368523267528939785337806211395 524288 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok502
  apply advance_checked (by decide +kernel)
  apply choose_checked ok513
  apply advance_checked (by decide +kernel)
  apply choose_checked ok515
  apply advance_checked (by decide +kernel)
  apply choose_checked ok517
  apply advance_checked (by decide +kernel)
  apply choose_checked ok519
  apply advance_checked (by decide +kernel)
  decide +kernel

def row520 : Cert := (.advance 3538563 [3, 7, 13] .tail)
theorem ok520 : check row520 [131071, 155383, 262111, 1769281] 99800625604189734173284575279623570121031680 49900599206755699300603098818228074049349885 1769282 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row521 : Cert := (.advance 4062207 [3, 5, 7, 13] .tail)
theorem ok521 : check row521 [223, 131071, 155383, 262111, 2031103] 114569328047859067033008301666294322650152960 57284996985012059201762103260589751365586755 2031104 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row460 : Cert := (.advance 524221 [3, 5, 11, 13] (.choose row461 (.advance 524287 [3] (.choose row501 (.advance 1769281 [3, 13, 89] (.choose row520 (.advance 2031103 [5] (.choose row521 (.advance 4193777 [3, 7, 13] .tail)))))))))
theorem ok460 : check row460 [223, 3967, 131071, 155383, 262111] 56407415891977499445133435642042122240 28203885763061774416049852351451281085 262112 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok461
  apply advance_checked (by decide +kernel)
  apply choose_checked ok501
  apply advance_checked (by decide +kernel)
  apply choose_checked ok520
  apply advance_checked (by decide +kernel)
  apply choose_checked ok521
  apply advance_checked (by decide +kernel)
  decide +kernel

def row526 : Cert := (.advance 4193787 [3, 5, 7, 13] .tail)
theorem ok526 : check row526 [131071, 155383, 1048573, 1769281, 2096893] 460191650296230443681660984676569804378667557168149245890396160 230097036140104801353527505527418674653044287868247945020530235 2096894 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row527 : Cert := .tail
theorem ok527 : check row527 [155383, 1048447, 1048573, 1769281, 4194271] 920489520915826482159597758170592212363105971183458808055726080 460247292479107663232154031767949939246160256303704660471089545 4194272 = true := by
  decide +kernel

def row525 : Cert := (.advance 2096893 [] (.choose row526 (.advance 4194271 [3, 5, 7, 13] (.choose row527 (.advance 7077125 [3, 5] .tail)))))
theorem ok525 : check row525 [131071, 155383, 1048447, 1048573, 1769281] 219463478028088422057414912092156210270365386694868336640 109732368861980464121692191984721525920990860224268927895 1769282 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok526
  apply advance_checked (by decide +kernel)
  apply choose_checked ok527
  apply advance_checked (by decide +kernel)
  decide +kernel

def row530 : Cert := (.advance 8388543 [3, 5, 7, 17] .tail)
theorem ok530 : check row530 [223, 155383, 1048573, 2031103, 2096893, 4194271] 2215799336720382915709781618248742786354422508873204145775588084285440 1107905315797361557463387468728882217399483481639626623155668784136155 4194272 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row529 : Cert := (.advance 4194271 [3, 5, 7] (.choose row530 (.advance 8387573 [3, 5, 17] .tail)))
theorem ok529 : check row529 [223, 131071, 155383, 1048573, 2031103, 2096893] 528291759981322841177153417386555470497483832444153394385387520 264147289432981692757427326162015334106805087615851866308988805 2096894 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok530
  apply advance_checked (by decide +kernel)
  decide +kernel

def row531 : Cert := (.advance 8388543 [3, 5, 7, 17] .tail)
theorem ok531 : check row531 [223, 155383, 1048447, 1048573, 2031103, 4194271] 1056705458988572105080076350186868189977377258398948228081909760 528355674704127276624695427343637571110916714224152888657489335 4194272 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row528 : Cert := (.advance 2096893 [] (.choose row529 (.advance 4194271 [3, 5, 7] (.choose row531 (.advance 8124413 [3, 5, 17] .tail)))))
theorem ok528 : check row528 [223, 131071, 155383, 1048447, 1048573, 2031103] 251940136211617202003131020159605335557011385622808494080 125970800337919814104690762076088448054719572060115545385 2031104 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok529
  apply advance_checked (by decide +kernel)
  apply choose_checked ok531
  apply advance_checked (by decide +kernel)
  decide +kernel

def row532 : Cert := (.advance 4193787 [3, 5, 7] .tail)
theorem ok532 : check row532 [223, 3967, 131071, 155383, 1048573, 2096893] 260100792466226663517551743971040119313183289700652154880 130051154192072825827851825418019339298304954310959053435 2096894 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row533 : Cert := .tail
theorem ok533 : check row533 [223, 3967, 155383, 1048447, 1048573, 4194271] 520261620768100552743767109014047626304402560577374781440 260132388512117443883788969512445981868431445487576399945 4194272 = true := by
  decide +kernel

def row524 : Cert := (.advance 1769281 [3, 89] (.choose row525 (.advance 2031103 [5] (.choose row528 (.advance 2096893 [] (.choose row532 (.advance 4194271 [3, 5, 7] (.choose row533 (.advance 4194293 [3] .tail)))))))))
theorem ok524 : check row524 [223, 3967, 131071, 155383, 1048447, 1048573] 124040982742201877404175768527660491809878462955520 62020882416066449660450879190316024374302815790295 1048574 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok525
  apply advance_checked (by decide +kernel)
  apply choose_checked ok528
  apply advance_checked (by decide +kernel)
  apply choose_checked ok532
  apply advance_checked (by decide +kernel)
  apply choose_checked ok533
  apply advance_checked (by decide +kernel)
  decide +kernel

def row535 : Cert := (.advance 4193787 [3, 5, 7, 13] .tail)
theorem ok535 : check row535 [131071, 155383, 524287, 1769281, 2096893] 438873794597453726376641977272533750005881852084973731840 219438261465920638194505776448009508782930981312934764695 2096894 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row534 : Cert := (.advance 2096893 [] (.choose row535 (.advance 3538563 [3, 7, 13] .tail)))
theorem ok534 : check row534 [131071, 155383, 524287, 1048447, 1769281] 209297081587077709400972093616813129326461829775360 104649241265968572642717476021909324311221879854115 1769282 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok535
  apply advance_checked (by decide +kernel)
  decide +kernel

def row537 : Cert := (.advance 4193787 [3, 5, 7] .tail)
theorem ok537 : check row537 [223, 131071, 155383, 524287, 2031103, 2096893] 503819244022189031176772852833043228706303830196203028480 251911206404305368112117445482589513659807269132289183785 2096894 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row536 : Cert := (.advance 2096893 [] (.choose row537 (.advance 4062207 [3, 5, 7] .tail)))
theorem ok536 : check row536 [223, 131071, 155383, 524287, 1048447, 2031103] 240269295454223738146407425856072471334413580369920 120135460609723704601101460819693476805829991865245 2031104 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok537
  apply advance_checked (by decide +kernel)
  decide +kernel

def row538 : Cert := (.advance 4193787 [3, 5, 7] .tail)
theorem ok538 : check row538 [223, 3967, 131071, 155383, 524287, 2096893] 248051918573440370939534781494715794319889001349120 124026800415491173077937182645385051206072399643095 2096894 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row523 : Cert := (.advance 1048573 [13] (.choose row524 (.advance 1769281 [3, 89] (.choose row534 (.advance 2031103 [5] (.choose row536 (.advance 2096893 [] (.choose row538 (.advance 4193789 [3, 7] .tail)))))))))
theorem ok523 : check row523 [223, 3967, 131071, 155383, 524287, 1048447] 118294925052692396916360474823579920739860480 59147891864530604603066147221334160210402915 1048448 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok524
  apply advance_checked (by decide +kernel)
  apply choose_checked ok534
  apply advance_checked (by decide +kernel)
  apply choose_checked ok536
  apply advance_checked (by decide +kernel)
  apply choose_checked ok538
  apply advance_checked (by decide +kernel)
  decide +kernel

def row540 : Cert := (.advance 3538563 [3, 5, 7, 13] .tail)
theorem ok540 : check row540 [8191, 131071, 155383, 1048573, 1769281] 209322234415143547469607374034912757018340811079680 104661817776177970008681594763227445851808303351785 1769282 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row541 : Cert := (.advance 4062207 [3, 5, 7] .tail)
theorem ok541 : check row541 [223, 8191, 131071, 155383, 1048573, 2031103] 240298170449671516377665864362949173976211872808960 120149898218908360751369179439769914983513303066455 2031104 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row542 : Cert := .tail
theorem ok542 : check row542 [223, 3967, 8191, 155383, 1048573, 4194271] 496220719356706820694747959854992928885745941217280 248112101529326178513352577204614045219673903866935 4194272 = true := by
  decide +kernel

def row539 : Cert := (.advance 1769281 [3, 89] (.choose row540 (.advance 2031103 [5] (.choose row541 (.advance 4194271 [3, 5, 7] (.choose row542 (.advance 4194293 [3] .tail)))))))
theorem ok539 : check row539 [223, 3967, 8191, 131071, 155383, 1048573] 118309141456898079260178634064503429650186240 59155000125010086022899468633432137603810985 1048574 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok540
  apply advance_checked (by decide +kernel)
  apply choose_checked ok541
  apply advance_checked (by decide +kernel)
  apply choose_checked ok542
  apply advance_checked (by decide +kernel)
  decide +kernel

def row543 : Cert := (.advance 3538563 [3, 7, 13] .tail)
theorem ok543 : check row543 [8191, 131071, 155383, 524287, 1769281] 199625619570143401867304905552600729198264320 99813573090455285429513819985091591955742045 1769282 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row544 : Cert := (.advance 4062207 [3, 5, 7] .tail)
theorem ok544 : check row544 [223, 8191, 131071, 155383, 524287, 2031103] 229166630537922470305067514894465411097559040 114584199878223414823163651400302997486596835 2031104 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row545 : Cert := .tail
theorem ok545 : check row545 [223, 3967, 8191, 155383, 524287, 4194271] 473233857941076948975225363069266383570206720 236618815789960430521625654298378887516342595 4194272 = true := by
  decide +kernel

def row522 : Cert := (.advance 1048447 [3] (.choose row523 (.advance 1048573 [13] (.choose row539 (.advance 1769281 [3, 89] (.choose row543 (.advance 2031103 [5] (.choose row544 (.advance 4194271 [3, 5, 7] (.choose row545 (.advance 4194297 [5] .tail)))))))))))
theorem ok522 : check row522 [223, 3967, 8191, 131071, 155383, 524287] 112828604807002728715549531138959605760 56414765710169998677154064269661852445 524288 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok523
  apply advance_checked (by decide +kernel)
  apply choose_checked ok539
  apply advance_checked (by decide +kernel)
  apply choose_checked ok543
  apply advance_checked (by decide +kernel)
  apply choose_checked ok544
  apply advance_checked (by decide +kernel)
  apply choose_checked ok545
  apply advance_checked (by decide +kernel)
  decide +kernel

def row548 : Cert := (.advance 4193787 [3, 5, 7, 13] .tail)
theorem ok548 : check row548 [131071, 155383, 1769281, 2096893] 837085332102687313798221544785563945781482414407680 418546066307042971110299848075595062976825634266985 2096894 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row547 : Cert := (.advance 2096893 [] (.choose row548 (.advance 3538563 [3, 7, 13] .tail)))
theorem ok547 : check row547 [131071, 155383, 1048447, 1769281] 399202502416758936693138301118494280484126720 199602967965958668902180439381310855144647645 1769282 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok548
  apply advance_checked (by decide +kernel)
  decide +kernel

def row550 : Cert := (.advance 4193787 [3, 5, 7] .tail)
theorem ok550 : check row550 [223, 131071, 155383, 2031103, 2096893] 960958946270349562028451638856970269596679363624960 480483411574777494219992953253827605223488793604055 2096894 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row549 : Cert := (.advance 2096893 [] (.choose row550 (.advance 4062207 [3, 5, 7] .tail)))
theorem ok549 : check row549 [223, 131071, 155383, 1048447, 2031103] 458277312191436268132033206665177290600611840 229140643597349742795647156652164705220289635 2031104 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok550
  apply advance_checked (by decide +kernel)
  decide +kernel

def row551 : Cert := (.advance 4193787 [3, 5, 7] .tail)
theorem ok551 : check row551 [223, 3967, 131071, 155383, 2096893] 473121487757569066886014521588737095489290240 236562799412327929317219733934629413290950185 2096894 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row546 : Cert := (.advance 1769281 [3, 13, 89] (.choose row547 (.advance 2031103 [5] (.choose row549 (.advance 2096893 [] (.choose row551 (.advance 4193789 [3, 7] .tail)))))))
theorem ok546 : check row546 [223, 3967, 131071, 155383, 1048447] 225629663567909997780533742568168488960 112815865860741549195509610616578630045 1048448 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok547
  apply advance_checked (by decide +kernel)
  apply choose_checked ok549
  apply advance_checked (by decide +kernel)
  apply choose_checked ok551
  apply advance_checked (by decide +kernel)
  decide +kernel

def row552 : Cert := (.advance 3538563 [3, 7, 13] .tail)
theorem ok552 : check row552 [8191, 131071, 155383, 1769281] 380755652561461261496171771149827440640 190379645290566589348036132852982416035 1769282 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row553 : Cert := (.advance 4062207 [3, 5, 7] .tail)
theorem ok553 : check row553 [223, 8191, 131071, 155383, 2031103] 437100659442753735170493154324465582080 218552433835329532914536601899919314205 2031104 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row459 : Cert := (.advance 262111 [3] (.choose row460 (.advance 524287 [3, 5, 11, 13] (.choose row522 (.advance 1048447 [3] (.choose row546 (.advance 1769281 [3, 13, 89] (.choose row552 (.advance 2031103 [5] (.choose row553 (.advance 2486129 [3, 7] .tail)))))))))))
theorem ok459 : check row459 [223, 3967, 8191, 131071, 155383] 215203485120778520041560232427520 107602831483843770067070257835235 155384 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok460
  apply advance_checked (by decide +kernel)
  apply choose_checked ok522
  apply advance_checked (by decide +kernel)
  apply choose_checked ok546
  apply advance_checked (by decide +kernel)
  apply choose_checked ok552
  apply advance_checked (by decide +kernel)
  apply choose_checked ok553
  apply advance_checked (by decide +kernel)
  decide +kernel

def row558 : Cert := (.advance 3538563 [3, 5, 7, 11, 13] .tail)
theorem ok558 : check row558 [19423, 131071, 524221, 1048573, 1769281] 185102042969096832344035035857575929407711675178842849280 92551706974746161975510118242021067166715590018252813245 1769282 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row559 : Cert := (.advance 4062207 [3, 5, 7, 11] .tail)
theorem ok559 : check row559 [223, 19423, 131071, 524221, 1048573, 2031103] 212493825112505780628129906634705999678808021729972060160 106247707227697496229793078483137339736038274888411362435 2031104 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row560 : Cert := .tail
theorem ok560 : check row560 [223, 3967, 19423, 524221, 1048573, 4194271] 438804168000397737155117453247377585138345194986280058880 219403780724868214565795257592818745810533976491833261795 4194272 = true := by
  decide +kernel

def row557 : Cert := (.advance 1769281 [3] (.choose row558 (.advance 2031103 [5] (.choose row559 (.advance 4194271 [3, 5, 7, 11, 41] (.choose row560 (.advance 4194293 [3] .tail)))))))
theorem ok557 : check row557 [223, 3967, 19423, 131071, 524221, 1048573] 104619864424719650312406408846965000156962923479040 52310349217985250491872188895953252856225545867645 1048574 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok558
  apply advance_checked (by decide +kernel)
  apply choose_checked ok559
  apply advance_checked (by decide +kernel)
  apply choose_checked ok560
  apply advance_checked (by decide +kernel)
  decide +kernel

def row561 : Cert := (.advance 3538563 [3, 7, 11, 13] .tail)
theorem ok561 : check row561 [19423, 131071, 524221, 524287, 1769281] 176527400993250674100287662918950812634789414174720 88264438407956491322502218006777846813446073872065 1769282 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row562 : Cert := (.advance 4062207 [3, 5, 7, 11] .tail)
theorem ok562 : check row562 [223, 19423, 131071, 524221, 524287, 2031103] 202650289929471625872975971781396448585229103267840 101325999456115593506406400396669893022267667476095 2031104 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row563 : Cert := .tail
theorem ok563 : check row563 [223, 3967, 19423, 524221, 524287, 4194271] 418477063135646828125737862322904807041129376645120 209240349241176546187814541851467418873587224248415 4194272 = true := by
  decide +kernel

def row556 : Cert := (.advance 1048573 [3, 5, 13, 17] (.choose row557 (.advance 1769281 [3] (.choose row561 (.advance 2031103 [5] (.choose row562 (.advance 4194271 [3, 7, 11, 41] (.choose row563 (.advance 4194297 [5] .tail)))))))))
theorem ok556 : check row556 [223, 3967, 19423, 131071, 524221, 524287] 99773467990546828657211039799732780096552960 49887179259799032105415825980597681664724865 524288 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok557
  apply advance_checked (by decide +kernel)
  apply choose_checked ok561
  apply advance_checked (by decide +kernel)
  apply choose_checked ok562
  apply advance_checked (by decide +kernel)
  apply choose_checked ok563
  apply advance_checked (by decide +kernel)
  decide +kernel

def row564 : Cert := (.advance 3538563 [3, 7, 11, 13] .tail)
theorem ok564 : check row564 [19423, 131071, 524221, 1769281] 336699296938420627785277677381421685475901440 168351377028147734585260015996539770800050495 1769282 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row565 : Cert := (.advance 4062207 [3, 5, 7, 11] .tail)
theorem ok565 : check row565 [223, 19423, 131071, 524221, 2031103] 386524753436034442659332221567910096331079680 193264375153523916302342801550810706773709185 2031104 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row555 : Cert := (.advance 524287 [3] (.choose row556 (.advance 1769281 [3, 5, 13, 17] (.choose row564 (.advance 2031103 [5] (.choose row565 (.advance 2096885 [3] .tail)))))))
theorem ok555 : check row555 [223, 3967, 19423, 131071, 524221] 190302787762731225313589171981301841920 95152424644896844868203533523809824895 524222 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok556
  apply advance_checked (by decide +kernel)
  apply choose_checked ok564
  apply advance_checked (by decide +kernel)
  apply choose_checked ok565
  apply advance_checked (by decide +kernel)
  decide +kernel

def row568 : Cert := (.advance 3538563 [3, 5, 7, 11, 13] .tail)
theorem ok568 : check row568 [19423, 131071, 262111, 1048573, 1769281] 353098578405898326174855377793331698035778115338240 176550933622930332770930806362242388547417196217345 1769282 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row569 : Cert := (.advance 4062207 [3, 5, 7, 11, 13] .tail)
theorem ok569 : check row569 [223, 19423, 131071, 262111, 1048573, 2031103] 405350834403183728702972989753779886534346177249280 202677319732894134782454496258519478876348476860735 2031104 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row570 : Cert := .tail
theorem ok570 : check row570 [223, 3967, 19423, 262111, 1048573, 4194271] 837057902950272474552989865452761587911886939095040 418532986516885463508320455671975647313888563204895 4194272 = true := by
  decide +kernel

def row567 : Cert := (.advance 1769281 [3] (.choose row568 (.advance 2031103 [5] (.choose row569 (.advance 4194271 [3, 5, 7, 11, 13] (.choose row570 (.advance 4194293 [3] .tail)))))))
theorem ok567 : check row567 [223, 3967, 19423, 131071, 262111, 1048573] 199571678458209785763295719841908581015224320 99786825056579668673845933100645057821463745 1048574 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok568
  apply advance_checked (by decide +kernel)
  apply choose_checked ok569
  apply advance_checked (by decide +kernel)
  apply choose_checked ok570
  apply advance_checked (by decide +kernel)
  decide +kernel

def row571 : Cert := (.advance 3538563 [3, 7, 11, 13] .tail)
theorem ok571 : check row571 [19423, 131071, 262111, 524287, 1769281] 336741687669061340615784272539021278456053760 168372572651527678827254570127442141412583765 1769282 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row572 : Cert := (.advance 4062207 [3, 5, 7, 11, 13] .tail)
theorem ok572 : check row572 [223, 19423, 131071, 262111, 524287, 2031103] 386573417234438130931124546053764337599774720 193288707350746333142713474654143754298793195 2031104 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row573 : Cert := .tail
theorem ok573 : check row573 [223, 3967, 19423, 262111, 524287, 4194271] 798282145990910011647236976553644843293736960 399145301773825440392152435426027226825303115 4194272 = true := by
  decide +kernel

def row566 : Cert := (.advance 1048573 [3, 5, 13] (.choose row567 (.advance 1769281 [3] (.choose row571 (.advance 2031103 [5] (.choose row572 (.advance 4194271 [3, 7, 11, 13] (.choose row573 (.advance 4194297 [5] .tail)))))))))
theorem ok566 : check row566 [223, 3967, 19423, 131071, 262111, 524287] 190326747047141914412617249561698631680 95164404439728725299856026333545740565 524288 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok567
  apply advance_checked (by decide +kernel)
  apply choose_checked ok571
  apply advance_checked (by decide +kernel)
  apply choose_checked ok572
  apply advance_checked (by decide +kernel)
  apply choose_checked ok573
  apply advance_checked (by decide +kernel)
  decide +kernel

def row574 : Cert := .tail
theorem ok574 : check row574 [19423, 131071, 262111, 1769281] 642283797586558037978714509084742123520 321145808787033969614456528823797159595 1769282 = true := by
  decide +kernel

def row575 : Cert := .tail
theorem ok575 : check row575 [223, 19423, 131071, 262111, 2031103] 737330278843761693823098270518807101440 368669654885103641979895505046174622485 2031104 = true := by
  decide +kernel

def row554 : Cert := (.advance 524221 [3, 5, 11, 13] (.choose row555 (.advance 524287 [3] (.choose row566 (.advance 1769281 [3, 5, 13] (.choose row574 (.advance 2031103 [5] (.choose row575 (.advance 2096889 [13] .tail)))))))))
theorem ok554 : check row554 [223, 3967, 19423, 131071, 262111] 363019460768016651940569399951360 181512042907279267462012268725995 262112 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok555
  apply advance_checked (by decide +kernel)
  apply choose_checked ok566
  apply advance_checked (by decide +kernel)
  apply choose_checked ok574
  apply advance_checked (by decide +kernel)
  apply choose_checked ok575
  apply advance_checked (by decide +kernel)
  decide +kernel

def row580 : Cert := .tail
theorem ok580 : check row580 [19423, 131071, 1048573, 1769281, 2096893] 2961641161871431059064388770250281910484139661536253706240 1480837904662059564775602900751167596539159932992978286045 2096894 = true := by
  decide +kernel

def row579 : Cert := (.advance 2096893 [] (.choose row580 (.advance 3538563 [3, 5, 7, 11, 13] .tail)))
theorem ok579 : check row579 [19423, 131071, 1048447, 1048573, 1769281] 1412394313623593304699421511173326792143112461352960 706205755211190826034329315206435233719202616916065 1769282 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok580
  apply advance_checked (by decide +kernel)
  decide +kernel

def row581 : Cert := .tail
theorem ok581 : check row581 [223, 19423, 131071, 1048447, 1048573, 2031103] 1621403337612734914811891959015119546137384708997120 810711598681450442485283216800347837631655792848095 2031104 = true := by
  decide +kernel

def row582 : Cert := .tail
theorem ok582 : check row582 [223, 3967, 19423, 131071, 1048573, 2096893] 1673922620515797402033360860648716208317351141048320 836971574702977969455164499449871216917583997676445 2096894 = true := by
  decide +kernel

def row578 : Cert := (.advance 1769281 [3] (.choose row579 (.advance 2031103 [5] (.choose row581 (.advance 2096893 [] (.choose row582 (.advance 2097147 [3, 5] .tail)))))))
theorem ok578 : check row578 [223, 3967, 19423, 131071, 1048447, 1048573] 798286713832839143053182879367634324060897280 399148442339679692504655459029083132481048865 1048574 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok579
  apply advance_checked (by decide +kernel)
  apply choose_checked ok581
  apply advance_checked (by decide +kernel)
  apply choose_checked ok582
  apply advance_checked (by decide +kernel)
  decide +kernel

def row583 : Cert := .tail
theorem ok583 : check row583 [19423, 131071, 524287, 1048447, 1769281] 1346966750676245362463137090156085113824215040 673492217719882951434310548914033866711428405 1769282 = true := by
  decide +kernel

def row584 : Cert := .tail
theorem ok584 : check row584 [223, 19423, 131071, 524287, 1048447, 2031103] 1546293668937752523724498184215057350399098880 773157041695189979605886492214035491693621515 2031104 = true := by
  decide +kernel

def row585 : Cert := .tail
theorem ok585 : check row585 [223, 3967, 19423, 131071, 524287, 2096893] 1596380055690678389921322539609713962312007680 798200578026496933885542064739289698397330465 2096894 = true := by
  decide +kernel

def row577 : Cert := (.advance 1048573 [13] (.choose row578 (.advance 1769281 [3] (.choose row583 (.advance 2031103 [5] (.choose row584 (.advance 2096893 [] (.choose row585 (.advance 2096895 [] .tail)))))))))
theorem ok577 : check row577 [223, 3967, 19423, 131071, 524287, 1048447] 761306988188567657650468998246794526720 380658706966209975370961734689986422005 1048448 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok578
  apply advance_checked (by decide +kernel)
  apply choose_checked ok583
  apply advance_checked (by decide +kernel)
  apply choose_checked ok584
  apply advance_checked (by decide +kernel)
  apply choose_checked ok585
  apply advance_checked (by decide +kernel)
  decide +kernel

def row587 : Cert := .tail
theorem ok587 : check row587 [8191, 19423, 131071, 1048573, 1769281] 1347128625953402843726557264807913022050795520 673573156498316868696585821893176511277348895 1769282 = true := by
  decide +kernel

def row588 : Cert := .tail
theorem ok588 : check row588 [223, 8191, 19423, 131071, 1048573, 2031103] 1546479498852336896834074707582178177780285440 773249957967785155077255423307375420628468385 2031104 = true := by
  decide +kernel

def row586 : Cert := (.advance 1769281 [3] (.choose row587 (.advance 2031103 [5] (.choose row588 (.advance 2097147 [3, 5] .tail)))))
theorem ok586 : check row586 [223, 3967, 8191, 19423, 131071, 1048573] 761398480261147088890610578080776847360 380704453672603090575542167633731731295 1048574 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok587
  apply advance_checked (by decide +kernel)
  apply choose_checked ok588
  apply advance_checked (by decide +kernel)
  decide +kernel

def row589 : Cert := .tail
theorem ok589 : check row589 [8191, 19423, 131071, 524287, 1769281] 1284724421884771931906148030380224020480 642371257412041764089468088433687031115 1769282 = true := by
  decide +kernel

def row590 : Cert := .tail
theorem ok590 : check row590 [223, 8191, 19423, 131071, 524287, 2031103] 1474840591939469123623201326355772866560 737430734882345010864532486824832816245 2031104 = true := by
  decide +kernel

def row576 : Cert := (.advance 1048447 [3, 5] (.choose row577 (.advance 1048573 [13] (.choose row586 (.advance 1769281 [3] (.choose row589 (.advance 2031103 [5] (.choose row590 (.advance 2097149 [3] .tail)))))))))
theorem ok576 : check row576 [223, 3967, 8191, 19423, 131071, 524287] 726127560154216191599839952240640 363069098358057179209785267819915 524288 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok577
  apply advance_checked (by decide +kernel)
  apply choose_checked ok586
  apply advance_checked (by decide +kernel)
  apply choose_checked ok589
  apply advance_checked (by decide +kernel)
  apply choose_checked ok590
  apply advance_checked (by decide +kernel)
  decide +kernel

def row592 : Cert := .tail
theorem ok592 : check row592 [19423, 131071, 1048447, 1769281] 2569135190346232151914858036338968494080 1284586910832965439605236347485315994315 1769282 = true := by
  decide +kernel

def row593 : Cert := .tail
theorem ok593 : check row593 [223, 19423, 131071, 1048447, 2031103] 2949321115375046775292393082075228405760 1474682839160974770699800857572351577845 2031104 = true := by
  decide +kernel

def row594 : Cert := .tail
theorem ok594 : check row594 [223, 3967, 19423, 131071, 2096893] 3044853316670758037417073325366428303360 1522449685051311464685452938446480073695 2096894 = true := by
  decide +kernel

def row591 : Cert := (.advance 1769281 [3, 13] (.choose row592 (.advance 2031103 [5] (.choose row593 (.advance 2096893 [] (.choose row594 (.advance 2096895 [] .tail)))))))
theorem ok591 : check row591 [223, 3967, 19423, 131071, 1048447] 1452077843072066607762277599805440 726050249131124699584314954767115 1048448 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok592
  apply advance_checked (by decide +kernel)
  apply choose_checked ok593
  apply advance_checked (by decide +kernel)
  apply choose_checked ok594
  apply advance_checked (by decide +kernel)
  decide +kernel

def row595 : Cert := .tail
theorem ok595 : check row595 [8191, 19423, 131071, 1769281] 2450417369622749198734565792808960 1225228276520382470077396709118645 1769282 = true := by
  decide +kernel

def row596 : Cert := .tail
theorem ok596 : check row596 [223, 8191, 19423, 131071, 2031103] 2813035186652124640699770596229120 1406540186734260072945795884362635 2031104 = true := by
  decide +kernel

def row458 : Cert := (.advance 155383 [] (.choose row459 (.advance 262111 [3] (.choose row554 (.advance 524287 [3, 5, 11, 13] (.choose row576 (.advance 1048447 [3, 5] (.choose row591 (.advance 1769281 [3, 13] (.choose row595 (.advance 2031103 [5] (.choose row596 (.advance 2097137 [3] .tail)))))))))))))
theorem ok458 : check row458 [223, 3967, 8191, 19423, 131071] 1384978409107620604705505280 692500669209912088626621045 131072 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok459
  apply advance_checked (by decide +kernel)
  apply choose_checked ok554
  apply advance_checked (by decide +kernel)
  apply choose_checked ok576
  apply advance_checked (by decide +kernel)
  apply choose_checked ok591
  apply advance_checked (by decide +kernel)
  apply choose_checked ok595
  apply advance_checked (by decide +kernel)
  apply choose_checked ok596
  apply advance_checked (by decide +kernel)
  decide +kernel

def row602 : Cert := (.advance 3538563 [3, 5, 7, 13] .tail)
theorem ok602 : check row602 [155383, 524221, 1048573, 1769281] 219435850866013658118786163419293046684935538757242716160 109718869046982039400330269112160275572519996977257950885 1769282 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row603 : Cert := (.advance 4062207 [3, 5, 7] .tail)
theorem ok603 : check row603 [223, 155383, 524221, 1048573, 2031103] 251908420725109849678965281772820717270598645389480427520 125955302791321650530429598568297558271508077812681849755 2031104 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row601 : Cert := (.advance 1769281 [3, 89] (.choose row602 (.advance 2031103 [5] (.choose row603 (.advance 4194293 [3, 5, 7, 41] .tail)))))
theorem ok601 : check row601 [223, 3967, 155383, 524221, 1048573] 124025367841878037598746928652014233279339041914880 62013252302478825805697494695393369155334849002085 1048574 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok602
  apply advance_checked (by decide +kernel)
  apply choose_checked ok603
  apply advance_checked (by decide +kernel)
  decide +kernel

def row604 : Cert := (.advance 3538563 [3, 7, 13] .tail)
theorem ok604 : check row604 [155383, 524221, 524287, 1769281] 209270734221918203311150346488939308703949877411840 104636366802294203074397556595640242093321110668745 1769282 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row605 : Cert := (.advance 4062207 [3, 5, 7] .tail)
theorem ok605 : check row605 [223, 155383, 524221, 524287, 2031103] 240239049151619103352710711664432569633233939988480 120120680955280796406573122298874335188401835458935 2031104 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row600 : Cert := (.advance 1048573 [3, 17] (.choose row601 (.advance 1769281 [3, 89] (.choose row604 (.advance 2031103 [5] (.choose row605 (.advance 4194297 [3, 5, 7, 41] .tail)))))))
theorem ok600 : check row600 [223, 3967, 155383, 524221, 524287] 118280033494896914856506959596570421619589120 59140615200352122175277729538518891059883145 524288 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok601
  apply advance_checked (by decide +kernel)
  apply choose_checked ok604
  apply advance_checked (by decide +kernel)
  apply choose_checked ok605
  apply advance_checked (by decide +kernel)
  decide +kernel

def row606 : Cert := .tail
theorem ok606 : check row606 [155383, 524221, 1769281] 399152248805843741056729023912314050109767680 199578411828434050576111092961756141375470135 1769282 = true := by
  decide +kernel

def row607 : Cert := .tail
theorem ok607 : check row607 [223, 155383, 524221, 2031103] 458219621947515684800549910858979357973544960 229112453589886448465388465284995308272762505 2031104 = true := by
  decide +kernel

def row599 : Cert := (.advance 524287 [] (.choose row600 (.advance 1769281 [3, 17, 89] (.choose row606 (.advance 2031103 [5] (.choose row607 (.advance 2096885 [3] .tail)))))))
theorem ok599 : check row599 [223, 3967, 155383, 524221] 225601260175508336747182769005909770240 112801986698796884483646799440991081335 524222 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok600
  apply advance_checked (by decide +kernel)
  apply choose_checked ok606
  apply advance_checked (by decide +kernel)
  apply choose_checked ok607
  apply advance_checked (by decide +kernel)
  decide +kernel

def row610 : Cert := (.advance 3538563 [3, 5, 7, 13] .tail)
theorem ok610 : check row610 [155383, 262111, 1048573, 1769281] 418593364769150585284070800957024021664362691297280 209298881668193451617409964713661367195362255570185 1769282 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row611 : Cert := (.advance 4062207 [3, 5, 7, 13] .tail)
theorem ok611 : check row611 [223, 155383, 262111, 1048573, 2031103] 480537674353823093420278587645731612314245959516160 240271379420743637760466670675721801056249325785655 2031104 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row609 : Cert := (.advance 1769281 [3, 89] (.choose row610 (.advance 2031103 [5] (.choose row611 (.advance 2097147 [5, 13] .tail)))))
theorem ok609 : check row609 [223, 3967, 155383, 262111, 1048573] 236589398846057658012725388579674705142743040 118296009321409912624060262170713056431037385 1048574 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok610
  apply advance_checked (by decide +kernel)
  apply choose_checked ok611
  apply advance_checked (by decide +kernel)
  decide +kernel

def row612 : Cert := .tail
theorem ok612 : check row612 [155383, 262111, 524287, 1769281] 399202502416758936693138301118494280484126720 199603538969812737517950552525824494046062845 1769282 = true := by
  decide +kernel

def row613 : Cert := .tail
theorem ok613 : check row613 [223, 155383, 262111, 524287, 2031103] 458277312191436268132033206665177290600611840 229141299099579750537603648649852514852327235 2031104 = true := by
  decide +kernel

def row608 : Cert := (.advance 1048573 [3] (.choose row609 (.advance 1769281 [3, 89] (.choose row612 (.advance 2031103 [5] (.choose row613 (.advance 2097149 [3, 13] .tail)))))))
theorem ok608 : check row608 [223, 3967, 155383, 262111, 524287] 225629663567909997780533742568168488960 112816188592887584006130486070796269245 524288 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok609
  apply advance_checked (by decide +kernel)
  apply choose_checked ok612
  apply advance_checked (by decide +kernel)
  apply choose_checked ok613
  apply advance_checked (by decide +kernel)
  decide +kernel

def row614 : Cert := .tail
theorem ok614 : check row614 [155383, 262111, 1769281] 761418347199933884989048578488339005440 380714263313438512719084304065949554435 1769282 = true := by
  decide +kernel

def row615 : Cert := .tail
theorem ok615 : check row615 [223, 155383, 262111, 2031103] 874094604857323204292360699968676167680 437053177171243518411869164503129993405 2031104 = true := by
  decide +kernel

def row598 : Cert := (.advance 524221 [3, 5, 13] (.choose row599 (.advance 524287 [] (.choose row608 (.advance 1769281 [3, 89] (.choose row614 (.advance 2031103 [5] (.choose row615 (.advance 2096889 [13] .tail)))))))))
theorem ok598 : check row598 [223, 3967, 155383, 262111] 430354430328197475014750943313920 215180213495447310358888330381635 262112 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok599
  apply advance_checked (by decide +kernel)
  apply choose_checked ok608
  apply advance_checked (by decide +kernel)
  apply choose_checked ok614
  apply advance_checked (by decide +kernel)
  apply choose_checked ok615
  apply advance_checked (by decide +kernel)
  decide +kernel

def row619 : Cert := .tail
theorem ok619 : check row619 [155383, 1048447, 1048573, 1769281] 1674373459076602341136283203828096086657450765189120 837197922209950821476086945126851293733860733680745 1769282 = true := by
  decide +kernel

def row620 : Cert := .tail
theorem ok620 : check row620 [223, 155383, 1048447, 1048573, 2031103] 1922150697415292373681114350582926449256983838064640 961088267716884849468538136400030884442169298014935 2031104 = true := by
  decide +kernel

def row621 : Cert := .tail
theorem ok621 : check row621 [223, 3967, 155383, 1048573, 2096893] 1984411563615620906963743163841553644662348096471040 992219134606990301652171917647834679664494467204485 2096894 = true := by
  decide +kernel

def row618 : Cert := (.advance 1769281 [3, 89] (.choose row619 (.advance 2031103 [5] (.choose row620 (.advance 2096893 [] (.choose row621 (.advance 2097147 [5] .tail)))))))
theorem ok618 : check row618 [223, 3967, 155383, 1048447, 1048573] 946357595384230632050901554318698820570972160 473185391246472901408022210788931375928335145 1048574 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok619
  apply advance_checked (by decide +kernel)
  apply choose_checked ok620
  apply advance_checked (by decide +kernel)
  apply choose_checked ok621
  apply advance_checked (by decide +kernel)
  decide +kernel

def row622 : Cert := .tail
theorem ok622 : check row622 [155383, 524287, 1048447, 1769281] 1596810009667035746772553204473977121936506880 798416440448066869427390315339848817138969565 1769282 = true := by
  decide +kernel

def row623 : Cert := .tail
theorem ok623 : check row623 [223, 155383, 524287, 1048447, 2031103] 1833109248765745072528132826660709162402447360 916567819042531945289968496613999105872618595 2031104 = true := by
  decide +kernel

def row624 : Cert := .tail
theorem ok624 : check row624 [223, 3967, 155383, 524287, 2096893] 1892485951030276267544058086354948381957160960 946256612183405734891296950854003183054011945 2096894 = true := by
  decide +kernel

def row617 : Cert := (.advance 1048573 [] (.choose row618 (.advance 1769281 [3, 89] (.choose row622 (.advance 2031103 [5] (.choose row623 (.advance 2096893 [] (.choose row624 (.advance 2096895 [] .tail)))))))))
theorem ok617 : check row617 [223, 3967, 155383, 524287, 1048447] 902518654271639991122134970272673955840 451266045612916698606603651618849022365 1048448 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok618
  apply advance_checked (by decide +kernel)
  apply choose_checked ok622
  apply advance_checked (by decide +kernel)
  apply choose_checked ok623
  apply advance_checked (by decide +kernel)
  apply choose_checked ok624
  apply advance_checked (by decide +kernel)
  decide +kernel

def row626 : Cert := .tail
theorem ok626 : check row626 [8191, 155383, 1048573, 1769281] 1597001910515926723248347275046636634966589440 798512392338335482362090735274984137237133335 1769282 = true := by
  decide +kernel

def row627 : Cert := .tail
theorem ok627 : check row627 [223, 8191, 155383, 1048573, 2031103] 1833329547498104220410658755210488693055815680 916677970099475557151232381226739057331624105 2031104 = true := by
  decide +kernel

def row625 : Cert := (.advance 1769281 [3, 89] (.choose row626 (.advance 2031103 [5] (.choose row627 (.advance 2097147 [3, 5] .tail)))))
theorem ok625 : check row625 [223, 3967, 8191, 155383, 1048573] 902627116828140863496235916629817425920 451320277750303927054035359716734728535 1048574 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok626
  apply advance_checked (by decide +kernel)
  apply choose_checked ok627
  apply advance_checked (by decide +kernel)
  decide +kernel

def row628 : Cert := .tail
theorem ok628 : check row628 [8191, 155383, 524287, 1769281] 1523022610245845045984687084599309762560 761522938639785196035078850280318239395 1769282 = true := by
  decide +kernel

def row629 : Cert := .tail
theorem ok629 : check row629 [223, 8191, 155383, 524287, 2031103] 1748402637771014940681972617297862328320 874214737647713184634004863015487769885 2031104 = true := by
  decide +kernel

def row616 : Cert := (.advance 1048447 [3] (.choose row617 (.advance 1048573 [] (.choose row625 (.advance 1769281 [3, 89] (.choose row628 (.advance 2031103 [5] (.choose row629 (.advance 2097149 [3] .tail)))))))))
theorem ok616 : check row616 [223, 3967, 8191, 155383, 524287] 860813940483114080166240929710080 430413788787527360569111887981795 524288 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok617
  apply advance_checked (by decide +kernel)
  apply choose_checked ok625
  apply advance_checked (by decide +kernel)
  apply choose_checked ok628
  apply advance_checked (by decide +kernel)
  apply choose_checked ok629
  apply advance_checked (by decide +kernel)
  decide +kernel

def row631 : Cert := .tail
theorem ok631 : check row631 [155383, 1048447, 1769281] 3045673388799735539956194313953356021760 1522861410731272889519271535132186792995 1769282 = true := by
  decide +kernel

def row632 : Cert := .tail
theorem ok632 : check row632 [223, 155383, 1048447, 2031103] 3496378419429292817169442799874704670720 1748217710991369126623335113428330486685 2031104 = true := by
  decide +kernel

def row633 : Cert := .tail
theorem ok633 : check row633 [223, 3967, 155383, 2096893] 3609630491314461264694324658117195857920 1804844698005874139338371828509963403735 2096894 = true := by
  decide +kernel

def row630 : Cert := (.advance 1769281 [3, 89] (.choose row631 (.advance 2031103 [5] (.choose row632 (.advance 2096893 [] (.choose row633 (.advance 2096895 [] .tail)))))))
theorem ok630 : check row630 [223, 3967, 155383, 1048447] 1721417721312789900059003773255680 860723316833941521736384178167395 1048448 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok631
  apply advance_checked (by decide +kernel)
  apply choose_checked ok632
  apply advance_checked (by decide +kernel)
  apply choose_checked ok633
  apply advance_checked (by decide +kernel)
  decide +kernel

def row597 : Cert := (.advance 262111 [3] (.choose row598 (.advance 524287 [3, 5, 13] (.choose row616 (.advance 1048447 [3] (.choose row630 (.advance 1243065 [3, 89] .tail)))))))
theorem ok597 : check row597 [223, 3967, 8191, 155383] 1641872292486408386547548160 820950717426766943618880285 155384 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok598
  apply advance_checked (by decide +kernel)
  apply choose_checked ok616
  apply advance_checked (by decide +kernel)
  apply choose_checked ok630
  apply advance_checked (by decide +kernel)
  decide +kernel

def row638 : Cert := .tail
theorem ok638 : check row638 [19423, 524221, 1048573, 1769281] 1412216514351629885437279021130187449704831506186240 706118874310458926654333286859954277961681760406595 1769282 = true := by
  decide +kernel

def row639 : Cert := .tail
theorem ok639 : check row639 [223, 19423, 524221, 1048573, 2031103] 1621199227237745518708266499593399045401062177505280 810611860958545339776099049241535806822548655983485 2031104 = true := by
  decide +kernel

def row637 : Cert := (.advance 1769281 [3] (.choose row638 (.advance 2031103 [5] (.choose row639 (.advance 2097147 [3, 5] .tail)))))
theorem ok637 : check row637 [223, 3967, 19423, 524221, 1048573] 798186221502072527407885809684486390357688320 399099337137774568683173157265552661200612995 1048574 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok638
  apply advance_checked (by decide +kernel)
  apply choose_checked ok639
  apply advance_checked (by decide +kernel)
  decide +kernel

def row640 : Cert := .tail
theorem ok640 : check row640 [19423, 524221, 524287, 1769281] 1346797187753682511141110709525686741903605760 673409361399214863108561146300690822633886015 1769282 = true := by
  decide +kernel

def row641 : Cert := .tail
theorem ok641 : check row641 [223, 19423, 524221, 524287, 2031103] 1546099013744137770637328886271640385324318720 773061924118344969569213635332528881463234945 2031104 = true := by
  decide +kernel

def row636 : Cert := (.advance 1048573 [3, 5, 17] (.choose row637 (.advance 1769281 [3] (.choose row640 (.advance 2031103 [5] (.choose row641 (.advance 2097149 [3] .tail)))))))
theorem ok636 : check row636 [223, 3967, 19423, 524221, 524287] 761211151050924901254356687925207367680 380611876462367969309884154241576562815 524288 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok637
  apply advance_checked (by decide +kernel)
  apply choose_checked ok640
  apply advance_checked (by decide +kernel)
  apply choose_checked ok641
  apply advance_checked (by decide +kernel)
  decide +kernel

def row642 : Cert := .tail
theorem ok642 : check row642 [19423, 524221, 1769281] 2568811774737706205637189311076520427520 1284428874641589173694104843913144561345 1769282 = true := by
  decide +kernel

def row643 : Cert := .tail
theorem ok643 : check row643 [223, 19423, 524221, 2031103] 2948949840057635823511750958007126589440 1474501416434786614143043095351456132735 2031104 = true := by
  decide +kernel

def row635 : Cert := (.advance 524287 [] (.choose row636 (.advance 1769281 [3, 5, 17] (.choose row642 (.advance 2031103 [5] (.choose row643 (.advance 2096885 [3] .tail)))))))
theorem ok635 : check row635 [223, 3967, 19423, 524221] 1451895048238611032971108795023360 725960926863279023340048779087745 524222 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok636
  apply advance_checked (by decide +kernel)
  apply choose_checked ok642
  apply advance_checked (by decide +kernel)
  apply choose_checked ok643
  apply advance_checked (by decide +kernel)
  decide +kernel

def row646 : Cert := .tail
theorem ok646 : check row646 [19423, 262111, 1048573, 1769281] 2693928363082110032461970350596097549711441920 1346987004165149672856168079607559174397213695 1769282 = true := by
  decide +kernel

def row647 : Cert := .tail
theorem ok647 : check row647 [223, 19423, 262111, 1048573, 2031103] 3092581439233274297355445783643950550341386240 1546317032241259582840250675271566394369070785 2031104 = true := by
  decide +kernel

def row645 : Cert := (.advance 1769281 [3] (.choose row646 (.advance 2031103 [5] (.choose row647 (.advance 2097147 [5, 13] .tail)))))
theorem ok645 : check row645 [223, 3967, 19423, 262111, 1048573] 1522611072221449171167722471938389442560 761318865779460511278970429009048972095 1048574 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok646
  apply advance_checked (by decide +kernel)
  apply choose_checked ok647
  apply advance_checked (by decide +kernel)
  decide +kernel

def row648 : Cert := .tail
theorem ok648 : check row648 [19423, 262111, 524287, 1769281] 2569135190346232151914858036338968494080 1284590585648447626303717604408619308715 1769282 = true := by
  decide +kernel

def row649 : Cert := .tail
theorem ok649 : check row649 [223, 19423, 262111, 524287, 2031103] 2949321115375046775292393082075228405760 1474687057783539708575607683271995745045 2031104 = true := by
  decide +kernel

def row644 : Cert := (.advance 1048573 [3, 5] (.choose row645 (.advance 1769281 [3] (.choose row648 (.advance 2031103 [5] (.choose row649 (.advance 2097149 [3, 13] .tail)))))))
theorem ok644 : check row644 [223, 3967, 19423, 262111, 524287] 1452077843072066607762277599805440 726052326141776024443668136609515 524288 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok645
  apply advance_checked (by decide +kernel)
  apply choose_checked ok648
  apply advance_checked (by decide +kernel)
  apply choose_checked ok649
  apply advance_checked (by decide +kernel)
  decide +kernel

def row634 : Cert := (.advance 524221 [3, 5, 13] (.choose row635 (.advance 524287 [] (.choose row644 (.advance 1048445 [3, 5] .tail)))))
theorem ok634 : check row634 [223, 3967, 19423, 262111] 2769618688720830169224314880 1384837552984865206353901845 262112 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok635
  apply advance_checked (by decide +kernel)
  apply choose_checked ok644
  apply advance_checked (by decide +kernel)
  decide +kernel

def row651 : Cert := .tail
theorem ok651 : check row651 [223, 3967, 19423, 524287, 1048447] 5808311372288266431049110399221760 2904217614622685226869114714086155 1048448 = true := by
  decide +kernel

def row652 : Cert := .tail
theorem ok652 : check row652 [223, 3967, 8191, 19423, 1048573] 5809009401406456671833881973882880 2904566636957092648835685755306145 1048574 = true := by
  decide +kernel

def row650 : Cert := (.advance 1048447 [3, 5] (.choose row651 (.advance 1048573 [] (.choose row652 (.advance 1048575 [] .tail)))))
theorem ok650 : check row650 [223, 3967, 8191, 19423, 524287] 5539913636430482418822021120 2770018527043031480722549365 524288 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok651
  apply advance_checked (by decide +kernel)
  apply choose_checked ok652
  apply advance_checked (by decide +kernel)
  decide +kernel

def row653 : Cert := .tail
theorem ok653 : check row653 [223, 3967, 19423, 1048447] 11078474754883320676897259520 5539366062142843951631672565 1048448 = true := by
  decide +kernel

def row145 : Cert := (.advance 126943 [3, 5, 7, 17] (.choose row146 (.advance 131071 [3] (.choose row458 (.advance 155383 [] (.choose row597 (.advance 262111 [3] (.choose row634 (.advance 524287 [3, 5, 13] (.choose row650 (.advance 1048447 [3, 5] (.choose row653 (.advance 1243073 [3] .tail)))))))))))))
theorem ok145 : check row145 [223, 3967, 8191, 19423] 10566546700345005834240 5283401127708738688395 19424 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok146
  apply advance_checked (by decide +kernel)
  apply choose_checked ok458
  apply advance_checked (by decide +kernel)
  apply choose_checked ok597
  apply advance_checked (by decide +kernel)
  apply choose_checked ok634
  apply advance_checked (by decide +kernel)
  apply choose_checked ok650
  apply advance_checked (by decide +kernel)
  apply choose_checked ok653
  apply advance_checked (by decide +kernel)
  decide +kernel

def row657 : Cert := .tail
theorem ok657 : check row657 [223, 607, 126943, 131071, 524221] 1243708664011128123260310123970056683520 621888186258412200901218202961076589695 524222 = true := by
  decide +kernel

def row656 : Cert := (.advance 524221 [3, 11, 13] (.choose row657 (.advance 524223 [] .tail)))
theorem ok656 : check row656 [223, 607, 126943, 131071, 262111] 2372484680175818876850475798364160 1186309183070522166989148093954795 262112 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok657
  apply advance_checked (by decide +kernel)
  decide +kernel

def row655 : Cert := (.advance 262111 [3, 5] (.choose row656 (.advance 524285 [3, 11, 13] .tail)))
theorem ok655 : check row655 [223, 607, 8191, 126943, 131071] 9051415731350792321032519680 4525980149900317678346761845 131072 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok656
  apply advance_checked (by decide +kernel)
  decide +kernel

def row659 : Cert := .tail
theorem ok659 : check row659 [223, 607, 126943, 524221] 9488744079674744592745285979996160 4744666526221759206088442164636545 524222 = true := by
  decide +kernel

def row658 : Cert := (.advance 524221 [3, 11, 13] (.choose row659 (.advance 524223 [] .tail)))
theorem ok658 : check row658 [223, 607, 126943, 262111] 18100621644407797827533537280 9050889846499394732543034645 262112 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok659
  apply advance_checked (by decide +kernel)
  decide +kernel

def row654 : Cert := (.advance 131071 [3] (.choose row655 (.advance 262111 [3, 5] (.choose row658 (.advance 507773 [3, 11, 13] .tail)))))
theorem ok654 : check row654 [223, 607, 8191, 126943] 69056821680837954109440 34530751652923359693195 126944 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok655
  apply advance_checked (by decide +kernel)
  apply choose_checked ok658
  apply advance_checked (by decide +kernel)
  decide +kernel

def row662 : Cert := .tail
theorem ok662 : check row662 [223, 607, 3967, 131071, 524221] 9797301676417381863343758854062080 4898956116197129427390389410688865 524222 = true := by
  decide +kernel

def row661 : Cert := (.advance 524221 [3, 5, 11, 13] (.choose row662 (.advance 524223 [] .tail)))
theorem ok661 : check row661 [223, 607, 3967, 131071, 262111] 18689222650742208192986480640 9345211497053970419709224565 262112 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok662
  apply advance_checked (by decide +kernel)
  decide +kernel

def row660 : Cert := (.advance 262111 [3] (.choose row661 (.advance 524285 [3, 5, 11, 13] .tail)))
theorem ok660 : check row660 [223, 607, 3967, 8191, 131071] 71302430452410451230720 35653641003444992463915 131072 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok661
  apply advance_checked (by decide +kernel)
  decide +kernel

def row664 : Cert := .tail
theorem ok664 : check row664 [223, 607, 3967, 524221] 74747479831065230280637808640 37376354160700150509192646815 524222 = true := by
  decide +kernel

def row663 : Cert := (.advance 524221 [3, 5, 11, 13] (.choose row664 (.advance 524223 [] .tail)))
theorem ok663 : check row663 [223, 607, 3967, 262111] 142587453084886231941120 71298849456050311813515 262112 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok664
  apply advance_checked (by decide +kernel)
  decide +kernel

def row110 : Cert := (.advance 16381 [3] (.choose row111 (.advance 19423 [3] (.choose row145 (.advance 126943 [3, 5, 7, 17] (.choose row654 (.advance 131071 [3] (.choose row660 (.advance 262111 [3] (.choose row663 (.advance 524225 [3, 5, 11, 13] .tail)))))))))))
theorem ok110 : check row110 [223, 607, 3967, 8191] 543994372958453760 272017769021713365 8192 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok111
  apply advance_checked (by decide +kernel)
  apply choose_checked ok145
  apply advance_checked (by decide +kernel)
  apply choose_checked ok654
  apply advance_checked (by decide +kernel)
  apply choose_checked ok660
  apply advance_checked (by decide +kernel)
  apply choose_checked ok663
  apply advance_checked (by decide +kernel)
  decide +kernel

def row668 : Cert := (.advance 310767 [3, 5, 11] .tail)
theorem ok668 : check row668 [223, 126943, 131071, 155383] 3334813380758314019550271257968640 1667613995489388316887327522937155 155384 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row667 : Cert := (.advance 155383 [] (.choose row668 (.advance 262143 [3, 5, 11] .tail)))
theorem ok667 : check row667 [223, 19423, 126943, 131071] 21461755269257542729948200960 10732280851118773076123691285 131072 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok668
  apply advance_checked (by decide +kernel)
  decide +kernel

def row669 : Cert := .tail
theorem ok669 : check row669 [223, 126943, 155383] 25442606969896804958727045120 12722982166073260422880175805 155384 = true := by
  decide +kernel

def row666 : Cert := (.advance 131071 [] (.choose row667 (.advance 155383 [] (.choose row669 (.advance 253887 [3, 5] .tail)))))
theorem ok666 : check row666 [223, 19423, 126943] 163740198282299367751680 81881429539095399257835 126944 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok667
  apply advance_checked (by decide +kernel)
  apply choose_checked ok669
  apply advance_checked (by decide +kernel)
  decide +kernel

def row671 : Cert := .tail
theorem ok671 : check row671 [223, 3967, 131071, 155383] 26269956679782534184760770560 13136714868006808700655629085 155384 = true := by
  decide +kernel

def row670 : Cert := (.advance 155383 [] (.choose row671 (.advance 262143 [3, 11] .tail)))
theorem ok670 : check row670 [223, 3967, 19423, 131071] 169064747205520093347840 84544093420817005081995 131072 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok671
  apply advance_checked (by decide +kernel)
  decide +kernel

def row672 : Cert := .tail
theorem ok672 : check row672 [223, 3967, 155383] 200423863828907273748480 100225945235840183569635 155384 = true := by
  decide +kernel

def row665 : Cert := (.advance 126943 [3, 5, 7, 17] (.choose row666 (.advance 131071 [] (.choose row670 (.advance 155383 [] (.choose row672 (.advance 155385 [] .tail)))))))
theorem ok665 : check row665 [223, 3967, 19423] 1289861657756958720 645025165145737845 19424 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok666
  apply advance_checked (by decide +kernel)
  apply choose_checked ok670
  apply advance_checked (by decide +kernel)
  apply choose_checked ok672
  apply advance_checked (by decide +kernel)
  decide +kernel

def row673 : Cert := .tail
theorem ok673 : check row673 [223, 607, 126943] 8429787802836664320 4215694256247510645 126944 = true := by
  decide +kernel

def row62 : Cert := (.advance 7933 [3, 5] (.choose row63 (.advance 8191 [] (.choose row110 (.advance 19423 [3] (.choose row665 (.advance 126943 [3, 5, 7, 17] (.choose row673 (.advance 126945 [] .tail)))))))))
theorem ok62 : check row62 [223, 607, 3967] 66405563105280 33209347945515 3968 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok63
  apply advance_checked (by decide +kernel)
  apply choose_checked ok110
  apply advance_checked (by decide +kernel)
  apply choose_checked ok665
  apply advance_checked (by decide +kernel)
  apply choose_checked ok673
  apply advance_checked (by decide +kernel)
  decide +kernel

def row677 : Cert := (.advance 126975 [3, 5, 7] .tail)
theorem ok677 : check row677 [223, 16381, 19423, 63487] 2769618688720830169224314880 1385085554528598668474185695 63488 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row678 : Cert := .tail
theorem ok678 : check row678 [31, 223, 16381, 19423, 131071] 5717922454133326800979230720 2859554691789152993141587935 131072 = true := by
  decide +kernel

def row679 : Cert := .tail
theorem ok679 : check row679 [31, 223, 16381, 155383] 6778516102699683011195043840 3389965642089203252689911255 155384 = true := by
  decide +kernel

def row676 : Cert := (.advance 63487 [3, 5, 7, 17, 29, 181] (.choose row677 (.advance 131071 [3, 5, 7] (.choose row678 (.advance 155383 [] (.choose row679 (.advance 155385 [] .tail)))))))
theorem ok676 : check row676 [31, 223, 16381, 19423] 43624286301676382453760 21816837376606213373985 19424 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok677
  apply advance_checked (by decide +kernel)
  apply choose_checked ok678
  apply advance_checked (by decide +kernel)
  apply choose_checked ok679
  apply advance_checked (by decide +kernel)
  decide +kernel

def row680 : Cert := (.advance 75267 [3, 5] .tail)
theorem ok680 : check row680 [223, 16381, 37633] 84522054709497991004160 42271175461762942279935 37634 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row681 : Cert := (.advance 126975 [3, 5, 7] .tail)
theorem ok681 : check row681 [223, 607, 16381, 63487] 142587453084886231941120 71311617902929447998465 63488 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row675 : Cert := (.advance 19423 [3] (.choose row676 (.advance 37633 [3, 7, 17, 181] (.choose row680 (.advance 63487 [3, 29] (.choose row681 (.advance 131049 [3, 5, 7] .tail)))))))
theorem ok675 : check row675 [31, 223, 607, 16381] 2245896123438858240 1123247560964125695 16382 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok676
  apply advance_checked (by decide +kernel)
  apply choose_checked ok680
  apply advance_checked (by decide +kernel)
  apply choose_checked ok681
  apply advance_checked (by decide +kernel)
  decide +kernel

def row683 : Cert := (.advance 126975 [3, 5, 7] .tail)
theorem ok683 : check row683 [223, 8191, 19423, 63487] 169064747205520093347840 84554395612514417219595 63488 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row682 : Cert := (.advance 63487 [3, 5, 7, 17, 29] (.choose row683 (.advance 77693 [3, 7] .tail)))
theorem ok682 : check row682 [31, 223, 8191, 19423] 2662940196659527680 1331837944973213685 19424 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok683
  apply advance_checked (by decide +kernel)
  decide +kernel

def row684 : Cert := (.advance 75267 [3, 5, 7] .tail)
theorem ok684 : check row684 [223, 8191, 37633] 5159446631027834880 2580500302897438635 37634 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row685 : Cert := (.advance 126975 [3, 5, 7] .tail)
theorem ok685 : check row685 [223, 607, 8191, 63487] 8703909967335260160 4353312856536807765 63488 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row674 : Cert := (.advance 16381 [3, 5, 59] (.choose row675 (.advance 19423 [3] (.choose row682 (.advance 37633 [3, 7, 17] (.choose row684 (.advance 63487 [3, 29] (.choose row685 (.advance 65529 [7] .tail)))))))))
theorem ok674 : check row674 [31, 223, 607, 8191] 137095356088320 68570145959595 8192 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok675
  apply advance_checked (by decide +kernel)
  apply choose_checked ok682
  apply advance_checked (by decide +kernel)
  apply choose_checked ok684
  apply advance_checked (by decide +kernel)
  apply choose_checked ok685
  apply advance_checked (by decide +kernel)
  decide +kernel

def row687 : Cert := .tail
theorem ok687 : check row687 [223, 19423, 63487] 20637786524111339520 10322841608169261045 63488 = true := by
  decide +kernel

def row686 : Cert := (.advance 63487 [3, 5, 7, 17, 29] (.choose row687 (.advance 77693 [3] .tail)))
theorem ok686 : check row686 [31, 223, 19423] 325065941975040 162597722497035 19424 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok687
  apply advance_checked (by decide +kernel)
  decide +kernel

def row688 : Cert := (.advance 75267 [3, 5] .tail)
theorem ok688 : check row688 [223, 37633] 629815262576640 315040935526485 37634 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row689 : Cert := .tail
theorem ok689 : check row689 [223, 607, 63487] 1062489009684480 531475138143915 63488 = true := by
  decide +kernel

def row58 : Cert := (.advance 991 [3] (.choose row59 (.advance 1213 [3] (.choose row60 (.advance 1783 [] (.choose row61 (.advance 3967 [3, 23] (.choose row62 (.advance 8191 [3, 5] (.choose row674 (.advance 19423 [3, 5, 59] (.choose row686 (.advance 37633 [3, 7, 17] (.choose row688 (.advance 63487 [3, 29] (.choose row689 (.advance 77697 [3, 5] .tail)))))))))))))))))
theorem ok58 : check row58 [31, 223, 607] 16735272960 8371401045 608 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok59
  apply advance_checked (by decide +kernel)
  apply choose_checked ok60
  apply advance_checked (by decide +kernel)
  apply choose_checked ok61
  apply advance_checked (by decide +kernel)
  apply choose_checked ok62
  apply advance_checked (by decide +kernel)
  apply choose_checked ok674
  apply advance_checked (by decide +kernel)
  apply choose_checked ok686
  apply advance_checked (by decide +kernel)
  apply choose_checked ok688
  apply advance_checked (by decide +kernel)
  apply choose_checked ok689
  apply advance_checked (by decide +kernel)
  decide +kernel

def row694 : Cert := (.advance 131049 [3, 5, 7, 167, 181] .tail)
theorem ok694 : check row694 [19, 1783, 7927, 16381] 51827021413796485288427520 25919143671222432361861935 16382 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row693 : Cert := (.advance 16381 [17, 71, 83] (.choose row694 (.advance 131057 [3, 5, 7, 167] .tail)))
theorem ok693 : check row693 [19, 1783, 7927, 8191] 3163656538505462415360 1582268705892340660635 8192 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok694
  apply advance_checked (by decide +kernel)
  decide +kernel

def row692 : Cert := (.advance 8191 [] (.choose row693 (.advance 63417 [3, 5, 7, 17, 71, 83, 167] .tail)))
theorem ok692 : check row692 [19, 1783, 7927] 386188542298030080 193171615906768485 7928 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok693
  apply advance_checked (by decide +kernel)
  decide +kernel

def row697 : Cert := (.advance 75315 [3, 5, 7] .tail)
theorem ok697 : check row697 [1783, 16381, 37657] 246178351715533305120030720 123128193922949808937887585 37658 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row696 : Cert := (.advance 37657 [3, 7, 19, 181] (.choose row697 (.advance 65525 [3, 5, 167] .tail)))
theorem ok696 : check row696 [19, 991, 1783, 16381] 6537212590034874531840 3269729238201391744905 16382 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok697
  apply advance_checked (by decide +kernel)
  decide +kernel

def row698 : Cert := (.advance 75315 [3, 5, 7] .tail)
theorem ok698 : check row698 [1783, 8191, 37657] 15027368557900946472960 7516524871677541599285 37658 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row695 : Cert := (.advance 16381 [3, 17, 71] (.choose row696 (.advance 37657 [3, 7, 19] (.choose row698 (.advance 65529 [3, 5, 7, 167] .tail)))))
theorem ok695 : check row695 [19, 991, 1783, 8191] 399048503847813120 199604983712923005 8192 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok696
  apply advance_checked (by decide +kernel)
  apply choose_checked ok698
  apply advance_checked (by decide +kernel)
  decide +kernel

def row699 : Cert := .tail
theorem ok699 : check row699 [1783, 37657] 1834395575915642880 917656558622578635 37658 = true := by
  decide +kernel

def row691 : Cert := (.advance 7927 [3, 5, 7, 11, 23] (.choose row692 (.advance 8191 [] (.choose row695 (.advance 37657 [3, 7, 17, 19, 71] (.choose row699 (.advance 57057 [5, 167] .tail)))))))
theorem ok691 : check row691 [19, 991, 1783] 48711975567360 24368817447555 1784 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok692
  apply advance_checked (by decide +kernel)
  apply choose_checked ok695
  apply advance_checked (by decide +kernel)
  apply choose_checked ok699
  apply advance_checked (by decide +kernel)
  decide +kernel

def row702 : Cert := (.advance 32763 [3, 17, 181] .tail)
theorem ok702 : check row702 [19, 223, 7927, 16381] 29051020971859016417280 14536816416838156119945 16382 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row701 : Cert := (.advance 16381 [3, 37, 71, 83] (.choose row702 (.advance 32765 [3, 17] .tail)))
theorem ok701 : check row701 [19, 223, 7927, 8191] 1773350077637591040 887419352715838845 8192 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok702
  apply advance_checked (by decide +kernel)
  decide +kernel

def row700 : Cert := (.advance 8191 [] (.choose row701 (.advance 31709 [3, 17, 37, 71, 83] .tail)))
theorem ok700 : check row700 [19, 223, 7927] 216473398149120 108340782897795 7928 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok701
  apply advance_checked (by decide +kernel)
  decide +kernel

def row704 : Cert := (.advance 32763 [3, 17, 19, 181] .tail)
theorem ok704 : check row704 [19, 223, 991, 16381] 3664356832979189760 1833835803814577535 16382 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row703 : Cert := (.advance 16381 [3, 37, 71] (.choose row704 (.advance 32765 [3, 17, 19] .tail)))
theorem ok703 : check row703 [19, 223, 991, 8191] 223681896775680 111948953288235 8192 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok704
  apply advance_checked (by decide +kernel)
  decide +kernel

def row690 : Cert := (.advance 1783 [3] (.choose row691 (.advance 7927 [3, 5, 7, 11, 23] (.choose row700 (.advance 8191 [] (.choose row703 (.advance 31713 [3, 17, 19, 37, 71] .tail)))))))
theorem ok690 : check row690 [19, 223, 991] 27304919040 13667312085 992 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok691
  apply advance_checked (by decide +kernel)
  apply choose_checked ok700
  apply advance_checked (by decide +kernel)
  apply choose_checked ok703
  apply advance_checked (by decide +kernel)
  decide +kernel

def row709 : Cert := (.advance 32763 [3, 181] .tail)
theorem ok709 : check row709 [19, 1783, 7933, 16381] 207464978757346778142474240 103833571179684216655720005 16382 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row708 : Cert := (.advance 16381 [5, 17, 71] (.choose row709 (.advance 32765 [3] .tail)))
theorem ok708 : check row708 [19, 1783, 7933, 8191] 12664203318114197176320 6338658884053734000105 8192 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok709
  apply advance_checked (by decide +kernel)
  decide +kernel

def row707 : Cert := (.advance 8191 [] (.choose row708 (.advance 15867 [5, 17, 71] .tail)))
theorem ok707 : check row707 [19, 1783, 7933] 1545923256605736960 773856535716485655 7934 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok708
  apply advance_checked (by decide +kernel)
  decide +kernel

def row711 : Cert := (.advance 32763 [3, 5, 181] .tail)
theorem ok711 : check row711 [19, 1783, 3967, 16381] 26148850360139498127360 13088815224969647882985 16382 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row710 : Cert := (.advance 16381 [3, 17, 71] (.choose row711 (.advance 32765 [3, 5] .tail)))
theorem ok710 : check row710 [19, 1783, 3967, 8191] 1596194015391252480 799024188081902685 8192 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok711
  apply advance_checked (by decide +kernel)
  decide +kernel

def row706 : Cert := (.advance 7933 [3] (.choose row707 (.advance 8191 [] (.choose row710 (.advance 15869 [3, 17, 71] .tail)))))
theorem ok706 : check row706 [19, 1783, 3967] 194847902269440 97549040176035 3968 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok707
  apply advance_checked (by decide +kernel)
  apply choose_checked ok710
  apply advance_checked (by decide +kernel)
  decide +kernel

def row713 : Cert := .tail
theorem ok713 : check row713 [19, 31, 1783, 16381] 6589932046406123520 3299424054693634455 16382 = true := by
  decide +kernel

def row712 : Cert := (.advance 16381 [3, 17, 59, 71] (.choose row713 (.advance 16383 [] .tail)))
theorem ok712 : check row712 [19, 31, 1783, 8191] 402266636943360 201417743403555 8192 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok713
  apply advance_checked (by decide +kernel)
  decide +kernel

def row705 : Cert := (.advance 3967 [3, 5, 11, 23] (.choose row706 (.advance 8191 [3, 7] (.choose row712 (.advance 14265 [3, 17, 71] .tail)))))
theorem ok705 : check row705 [19, 31, 1783] 49104814080 24590128605 1784 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok706
  apply advance_checked (by decide +kernel)
  apply choose_checked ok712
  apply advance_checked (by decide +kernel)
  decide +kernel

def row717 : Cert := .tail
theorem ok717 : check row717 [19, 223, 7933, 16381] 116292028451427566223360 58235317543288960547235 16382 = true := by
  decide +kernel

def row716 : Cert := (.advance 16381 [3, 5, 37, 71] (.choose row717 (.advance 16383 [] .tail)))
theorem ok716 : check row716 [19, 223, 7933, 8191] 7098768676072980480 3555052655105851935 8192 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok717
  apply advance_checked (by decide +kernel)
  decide +kernel

def row715 : Cert := (.advance 8191 [] (.choose row716 (.advance 15867 [3, 5, 37, 71] .tail)))
theorem ok715 : check row715 [19, 223, 7933] 866548910653440 434019369442785 7934 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok716
  apply advance_checked (by decide +kernel)
  decide +kernel

def row719 : Cert := .tail
theorem ok719 : check row719 [19, 223, 3967, 16381] 14657427331916759040 7340894685905579295 16382 = true := by
  decide +kernel

def row718 : Cert := (.advance 16381 [3, 37, 71] (.choose row719 (.advance 16383 [] .tail)))
theorem ok718 : check row718 [19, 223, 3967, 8191] 894727587102720 448134710085195 8192 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok719
  apply advance_checked (by decide +kernel)
  decide +kernel

def row714 : Cert := (.advance 7933 [3, 5] (.choose row715 (.advance 8191 [] (.choose row718 (.advance 15869 [3, 37, 71] .tail)))))
theorem ok714 : check row714 [19, 223, 3967] 109219676160 54710622645 3968 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok715
  apply advance_checked (by decide +kernel)
  apply choose_checked ok718
  apply advance_checked (by decide +kernel)
  decide +kernel

def row721 : Cert := .tail
theorem ok721 : check row721 [19, 31, 223, 16381] 3693908097761280 1850490215756385 16382 = true := by
  decide +kernel

def row720 : Cert := (.advance 16381 [3, 5, 37, 59, 71] (.choose row721 (.advance 16383 [] .tail)))
theorem ok720 : check row720 [19, 31, 223, 8191] 225485783040 112965644085 8192 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok721
  apply advance_checked (by decide +kernel)
  decide +kernel

def row57 : Cert := (.advance 607 [3, 5, 7, 13] (.choose row58 (.advance 991 [3] (.choose row690 (.advance 1783 [3, 11] (.choose row705 (.advance 3967 [3, 11, 23] (.choose row714 (.advance 8191 [3, 5, 7] (.choose row720 (.advance 14273 [3, 5, 37, 71] .tail)))))))))))
theorem ok57 : check row57 [19, 31, 223] 27525120 13791435 224 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok58
  apply advance_checked (by decide +kernel)
  apply choose_checked ok690
  apply advance_checked (by decide +kernel)
  apply choose_checked ok705
  apply advance_checked (by decide +kernel)
  apply choose_checked ok714
  apply advance_checked (by decide +kernel)
  apply choose_checked ok720
  apply advance_checked (by decide +kernel)
  decide +kernel

def row727 : Cert := .tail
theorem ok727 : check row727 [1213, 3463, 16381] 18299024844606315052400640 9161610201988257940110555 16382 = true := by
  decide +kernel

def row726 : Cert := (.advance 16381 [3, 31] (.choose row727 (.advance 16383 [] .tail)))
theorem ok726 : check row726 [1213, 3463, 8191] 1117020195617526251520 559282717904173001655 8192 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok727
  apply advance_checked (by decide +kernel)
  decide +kernel

def row725 : Cert := (.advance 8191 [3, 5] (.choose row726 (.advance 13853 [3, 31] .tail)))
theorem ok725 : check row725 [1213, 3463] 136355004347842560 68280151129797705 3464 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok726
  apply advance_checked (by decide +kernel)
  decide +kernel

def row729 : Cert := .tail
theorem ok729 : check row729 [433, 1213, 16381] 5282628419343624437760 2645570373083528137485 16382 = true := by
  decide +kernel

def row728 : Cert := (.advance 16381 [5, 31] (.choose row729 (.advance 16383 [] .tail)))
theorem ok728 : check row728 [433, 1213, 8191] 322465414439239680 161502373059247185 8192 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok729
  apply advance_checked (by decide +kernel)
  decide +kernel

def row724 : Cert := (.advance 3463 [3, 5, 23] (.choose row725 (.advance 8191 [3] (.choose row728 (.advance 9705 [31] .tail)))))
theorem ok724 : check row724 [433, 1213] 39363453911040 19717052015535 1214 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok725
  apply advance_checked (by decide +kernel)
  apply choose_checked ok728
  apply advance_checked (by decide +kernel)
  decide +kernel

def row730 : Cert := (.advance 6927 [3, 5] .tail)
theorem ok730 : check row730 [607, 3463] 112318784471040 56290314204285 3464 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row731 : Cert := .tail
theorem ok731 : check row731 [433, 607, 8191] 265622252421120 133142929150245 8192 = true := by
  decide +kernel

def row723 : Cert := (.advance 1213 [3, 5] (.choose row724 (.advance 3463 [3, 23] (.choose row730 (.advance 8191 [3, 5] (.choose row731 (.advance 9713 [3] .tail)))))))
theorem ok723 : check row723 [433, 607] 32424591360 16254783195 608 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok724
  apply advance_checked (by decide +kernel)
  apply choose_checked ok730
  apply advance_checked (by decide +kernel)
  apply choose_checked ok731
  apply advance_checked (by decide +kernel)
  decide +kernel

def row732 : Cert := (.advance 6927 [3, 5] .tail)
theorem ok732 : check row732 [19, 3463] 184734842880 92735278755 3464 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row722 : Cert := (.advance 607 [7] (.choose row723 (.advance 3463 [3, 5, 11, 23] (.choose row732 (.advance 6929 [3] .tail)))))
theorem ok722 : check row722 [19, 433] 53329920 26778885 434 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok723
  apply advance_checked (by decide +kernel)
  apply choose_checked ok732
  apply advance_checked (by decide +kernel)
  decide +kernel

def row736 : Cert := (.advance 7167 [3, 5] .tail)
theorem ok736 : check row736 [991, 1213, 3583] 322465414439239680 161686793522671935 3584 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row737 : Cert := .tail
theorem ok737 : check row737 [7, 1213, 7927] 713310771672514560 357714544307625015 7928 = true := by
  decide +kernel

def row738 : Cert := .tail
theorem ok738 : check row738 [7, 991, 1213, 8191] 737063804432547840 369627833029362495 8192 = true := by
  decide +kernel

def row735 : Cert := (.advance 3583 [3, 5, 7, 23] (.choose row736 (.advance 7927 [3] (.choose row737 (.advance 8191 [] (.choose row738 (.advance 9705 [31] .tail)))))))
theorem ok735 : check row735 [7, 991, 1213] 89973608939520 45126093642945 1214 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok736
  apply advance_checked (by decide +kernel)
  apply choose_checked ok737
  apply advance_checked (by decide +kernel)
  apply choose_checked ok738
  apply advance_checked (by decide +kernel)
  decide +kernel

def row739 : Cert := (.advance 7167 [3, 5] .tail)
theorem ok739 : check row739 [607, 991, 3583] 265622252421120 133294965805995 3584 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row740 : Cert := .tail
theorem ok740 : check row740 [7, 607, 7927] 587570652119040 294900696049155 7928 = true := by
  decide +kernel

def row734 : Cert := (.advance 1213 [3] (.choose row735 (.advance 3583 [3, 7, 23] (.choose row739 (.advance 7927 [3, 5] (.choose row740 (.advance 7929 [] .tail)))))))
theorem ok734 : check row734 [7, 607, 991] 74113351680 37202055765 992 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok735
  apply advance_checked (by decide +kernel)
  apply choose_checked ok739
  apply advance_checked (by decide +kernel)
  apply choose_checked ok740
  apply advance_checked (by decide +kernel)
  decide +kernel

def row744 : Cert := .tail
theorem ok744 : check row744 [1213, 3583, 7933] 10233762392643710484480 5134528262433823489635 7934 = true := by
  decide +kernel

def row743 : Cert := (.advance 7933 [3, 5] (.choose row744 (.advance 7935 [] .tail)))
theorem ok743 : check row743 [1213, 3583, 3967] 1289861657756958720 647236639661392095 3968 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok744
  apply advance_checked (by decide +kernel)
  decide +kernel

def row742 : Cert := (.advance 3967 [] (.choose row743 (.advance 7167 [3, 5] .tail)))
theorem ok742 : check row742 [31, 1213, 3583] 325065941975040 163155190234785 3584 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok743
  apply advance_checked (by decide +kernel)
  decide +kernel

def row746 : Cert := .tail
theorem ok746 : check row746 [7, 1213, 7933] 2855402453304606720 1433024912764114845 7934 = true := by
  decide +kernel

def row745 : Cert := (.advance 7933 [3] (.choose row746 (.advance 7935 [] .tail)))
theorem ok745 : check row745 [7, 1213, 3967] 359894435758080 180640982322465 3968 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok746
  apply advance_checked (by decide +kernel)
  decide +kernel

def row741 : Cert := (.advance 3583 [3, 5, 23] (.choose row742 (.advance 3967 [] (.choose row745 (.advance 4853 [3] .tail)))))
theorem ok741 : check row741 [7, 31, 1213] 90699202560 45535916895 1214 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok742
  apply advance_checked (by decide +kernel)
  apply choose_checked ok745
  apply advance_checked (by decide +kernel)
  decide +kernel

def row749 : Cert := .tail
theorem ok749 : check row749 [607, 3583, 7933] 8429787802836664320 4232916951717908895 7934 = true := by
  decide +kernel

def row748 : Cert := (.advance 7933 [3, 5] (.choose row749 (.advance 7935 [] .tail)))
theorem ok748 : check row748 [607, 3583, 3967] 1062489009684480 533583379770315 3968 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok749
  apply advance_checked (by decide +kernel)
  decide +kernel

def row747 : Cert := (.advance 3967 [] (.choose row748 (.advance 7167 [3, 5] .tail)))
theorem ok747 : check row747 [31, 607, 3583] 267764367360 134505515445 3584 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok748
  apply advance_checked (by decide +kernel)
  decide +kernel

def row750 : Cert := .tail
theorem ok750 : check row750 [7, 607, 3967] 296453406720 148920842805 3968 = true := by
  decide +kernel

def row733 : Cert := (.advance 991 [3, 5] (.choose row734 (.advance 1213 [3] (.choose row741 (.advance 3583 [3, 5, 23] (.choose row747 (.advance 3967 [] (.choose row750 (.advance 4857 [3, 5] .tail)))))))))
theorem ok733 : check row733 [7, 31, 607] 74711040 37539915 608 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok734
  apply advance_checked (by decide +kernel)
  apply choose_checked ok741
  apply advance_checked (by decide +kernel)
  apply choose_checked ok747
  apply advance_checked (by decide +kernel)
  apply choose_checked ok750
  apply advance_checked (by decide +kernel)
  decide +kernel

def row752 : Cert := (.advance 4253 [3, 5, 7, 23] .tail)
theorem ok752 : check row752 [991, 1063] 129698365440 65149563885 1064 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row753 : Cert := .tail
theorem ok753 : check row753 [19, 991, 3583] 436878704640 219596319285 3584 = true := by
  decide +kernel

def row751 : Cert := (.advance 1063 [3] (.choose row752 (.advance 3583 [3, 7, 11, 23] (.choose row753 (.advance 3965 [3] .tail)))))
theorem ok751 : check row751 [7, 19, 991] 121896960 61288395 992 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok752
  apply advance_checked (by decide +kernel)
  apply choose_checked ok753
  apply advance_checked (by decide +kernel)
  decide +kernel

def row755 : Cert := .tail
theorem ok755 : check row755 [1063, 3967] 518793461760 260795479245 3968 = true := by
  decide +kernel

def row754 : Cert := (.advance 3967 [3, 5, 23] (.choose row755 (.advance 4253 [3] .tail)))
theorem ok754 : check row754 [31, 1063] 130744320 65741235 1064 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok755
  apply advance_checked (by decide +kernel)
  decide +kernel

def row756 : Cert := .tail
theorem ok756 : check row756 [19, 31, 3583] 440401920 221590635 3584 = true := by
  decide +kernel

def row757 : Cert := .tail
theorem ok757 : check row757 [7, 19, 3967] 487587840 245339115 3968 = true := by
  decide +kernel

def row52 : Cert := (.advance 37 [] (.choose row53 (.advance 61 [5] (.choose row54 (.advance 127 [3] (.choose row55 (.advance 151 [] (.choose row56 (.advance 223 [] (.choose row57 (.advance 433 [3, 5, 13] (.choose row722 (.advance 607 [3, 7] (.choose row733 (.advance 991 [3, 5] (.choose row751 (.advance 1063 [3] (.choose row754 (.advance 3583 [3, 5, 11, 23] (.choose row756 (.advance 3967 [] (.choose row757 (.advance 3969 [] .tail)))))))))))))))))))))))
theorem ok52 : check row52 [7, 19, 31] 122880 61845 32 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok53
  apply advance_checked (by decide +kernel)
  apply choose_checked ok54
  apply advance_checked (by decide +kernel)
  apply choose_checked ok55
  apply advance_checked (by decide +kernel)
  apply choose_checked ok56
  apply advance_checked (by decide +kernel)
  apply choose_checked ok57
  apply advance_checked (by decide +kernel)
  apply choose_checked ok722
  apply advance_checked (by decide +kernel)
  apply choose_checked ok733
  apply advance_checked (by decide +kernel)
  apply choose_checked ok751
  apply advance_checked (by decide +kernel)
  apply choose_checked ok754
  apply advance_checked (by decide +kernel)
  apply choose_checked ok756
  apply advance_checked (by decide +kernel)
  apply choose_checked ok757
  apply advance_checked (by decide +kernel)
  decide +kernel

def row759 : Cert := .over
theorem ok759 : check row759 [7, 73] 10798080 5388495 74 = true := by
  decide +kernel

def row761 : Cert := .over
theorem ok761 : check row761 [37, 127, 223] 4183818240 2090514615 224 = true := by
  decide +kernel

def row762 : Cert := (.advance 7109 [3, 5, 11, 23] .tail)
theorem ok762 : check row762 [37, 1777] 33209057280 16658495385 1778 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row763 : Cert := (.advance 7167 [3, 5, 17] .tail)
theorem ok763 : check row763 [37, 127, 3583] 66941091840 33588851415 3584 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row760 : Cert := (.advance 223 [3] (.choose row761 (.advance 1777 [3, 5, 7, 11] (.choose row762 (.advance 3583 [3, 19, 23] (.choose row763 (.advance 8129 [3, 5, 13, 17] .tail)))))))
theorem ok760 : check row760 [7, 37, 127] 18677760 9374505 128 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok761
  apply advance_checked (by decide +kernel)
  apply choose_checked ok762
  apply advance_checked (by decide +kernel)
  apply choose_checked ok763
  apply advance_checked (by decide +kernel)
  decide +kernel

def row765 : Cert := (.advance 3567 [3, 5, 23] .tail)
theorem ok765 : check row765 [37, 1783] 58311966720 29349508335 1784 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row764 : Cert := (.advance 1783 [3, 5, 7] (.choose row765 (.advance 3569 [3, 23] .tail)))
theorem ok764 : check row764 [37, 223] 32686080 16460745 224 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok765
  apply advance_checked (by decide +kernel)
  decide +kernel

def row758 : Cert := (.advance 73 [3, 5] (.choose row759 (.advance 127 [3] (.choose row760 (.advance 223 [3] (.choose row764 (.advance 2369 [3, 5, 7, 11, 19, 23] .tail)))))))
theorem ok758 : check row758 [7, 37] 145920 73815 38 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok759
  apply advance_checked (by decide +kernel)
  apply choose_checked ok760
  apply advance_checked (by decide +kernel)
  apply choose_checked ok764
  apply advance_checked (by decide +kernel)
  decide +kernel

def row769 : Cert := .tail
theorem ok769 : check row769 [127, 151, 1783] 29855726960640 15211770847035 1784 = true := by
  decide +kernel

def row768 : Cert := (.advance 1783 [3, 5, 7, 11, 17] (.choose row769 (.advance 1785 [] .tail)))
theorem ok768 : check row768 [127, 151, 223] 16735272960 8531559645 224 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok769
  apply advance_checked (by decide +kernel)
  decide +kernel

def row767 : Cert := (.advance 223 [] (.choose row768 (.advance 1209 [3, 5, 7, 11, 17] .tail)))
theorem ok767 : check row767 [7, 127, 151] 74711040 38258115 152 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok768
  apply advance_checked (by decide +kernel)
  decide +kernel

def row772 : Cert := .tail
theorem ok772 : check row772 [127, 223, 1213] 81266485493760 41600732334945 1214 = true := by
  decide +kernel

def row771 : Cert := (.advance 1213 [3, 5] (.choose row772 (.advance 1215 [] .tail)))
theorem ok771 : check row771 [127, 223, 607] 66941091840 34295739765 608 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok772
  apply advance_checked (by decide +kernel)
  decide +kernel

def row770 : Cert := (.advance 607 [3, 5, 7, 11] (.choose row771 (.advance 893 [3] .tail)))
theorem ok770 : check row770 [19, 127, 223] 110100480 56500395 224 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok771
  apply advance_checked (by decide +kernel)
  decide +kernel

def row774 : Cert := .tail
theorem ok774 : check row774 [7, 127, 1213] 362796810240 186550369215 1214 = true := by
  decide +kernel

def row773 : Cert := (.advance 1213 [3, 5] (.choose row774 (.advance 1215 [] .tail)))
theorem ok773 : check row773 [7, 127, 607] 298844160 153792555 608 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok774
  apply advance_checked (by decide +kernel)
  decide +kernel

def row766 : Cert := (.advance 151 [] (.choose row767 (.advance 223 [] (.choose row770 (.advance 607 [3, 5, 7, 11] (.choose row773 (.advance 1017 [5] .tail)))))))
theorem ok766 : check row766 [7, 19, 127] 491520 253365 128 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok767
  apply advance_checked (by decide +kernel)
  apply choose_checked ok770
  apply advance_checked (by decide +kernel)
  apply choose_checked ok773
  apply advance_checked (by decide +kernel)
  decide +kernel

def row776 : Cert := (.advance 893 [3, 5, 7] .tail)
theorem ok776 : check row776 [151, 223] 130744320 67177635 224 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row775 : Cert := (.advance 223 [] (.choose row776 (.advance 605 [3, 7] .tail)))
theorem ok775 : check row775 [7, 151] 583680 301245 152 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok776
  apply advance_checked (by decide +kernel)
  decide +kernel

def row778 : Cert := .tail
theorem ok778 : check row778 [223, 607] 522977280 270045195 608 = true := by
  decide +kernel

def row777 : Cert := (.advance 607 [3, 5, 7] (.choose row778 (.advance 893 [3] .tail)))
theorem ok777 : check row777 [19, 223] 860160 444885 224 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok778
  apply advance_checked (by decide +kernel)
  decide +kernel

def row779 : Cert := .tail
theorem ok779 : check row779 [7, 607] 2334720 1210965 608 = true := by
  decide +kernel

def row51 : Cert := (.advance 31 [3] (.choose row52 (.advance 37 [] (.choose row758 (.advance 127 [3, 5] (.choose row766 (.advance 151 [] (.choose row775 (.advance 223 [] (.choose row777 (.advance 607 [3, 5, 7] (.choose row779 (.advance 609 [] .tail)))))))))))))
theorem ok51 : check row51 [7, 19] 3840 1995 20 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok52
  apply advance_checked (by decide +kernel)
  apply choose_checked ok758
  apply advance_checked (by decide +kernel)
  apply choose_checked ok766
  apply advance_checked (by decide +kernel)
  apply choose_checked ok775
  apply advance_checked (by decide +kernel)
  apply choose_checked ok777
  apply advance_checked (by decide +kernel)
  apply choose_checked ok779
  apply advance_checked (by decide +kernel)
  decide +kernel

def row789 : Cert := (.advance 5007 [3, 5, 17] .tail)
theorem ok789 : check row789 [127, 487, 1783, 2503] 94498867340433968049684480 47446223156637207963052335 2504 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row788 : Cert := (.advance 2503 [3, 23] (.choose row789 (.advance 7133 [3, 5, 17] .tail)))
theorem ok788 : check row788 [127, 313, 487, 1783] 37739164273336249221120 18955742371808712729945 1784 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok789
  apply advance_checked (by decide +kernel)
  decide +kernel

def row790 : Cert := (.advance 5007 [3, 5, 17] .tail)
theorem ok790 : check row790 [127, 223, 487, 2503] 52970217119077336350720 26610332673380374628745 2504 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row787 : Cert := (.advance 1783 [3, 5, 7] (.choose row788 (.advance 2503 [3, 23] (.choose row790 (.advance 7793 [3, 5, 17] .tail)))))
theorem ok787 : check row787 [127, 223, 313, 487] 21154240063529287680 10631375418849530415 488 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok788
  apply advance_checked (by decide +kernel)
  apply choose_checked ok790
  apply advance_checked (by decide +kernel)
  decide +kernel

def row793 : Cert := (.advance 5007 [3, 5, 17, 47] .tail)
theorem ok793 : check row793 [127, 1783, 1951, 2503] 377995469361735872198737920 190077169155234482003932455 2504 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row792 : Cert := (.advance 2503 [3, 23] (.choose row793 (.advance 3903 [5, 47] .tail)))
theorem ok792 : check row792 [127, 313, 1783, 1951] 150956657093344996884480 75939739974124842989985 1952 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok793
  apply advance_checked (by decide +kernel)
  decide +kernel

def row794 : Cert := (.advance 5007 [3, 5, 17] .tail)
theorem ok794 : check row794 [61, 127, 1783, 2503] 193645219959905672232960 97425509561883383907705 2504 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row791 : Cert := (.advance 1951 [] (.choose row792 (.advance 2503 [3, 23] (.choose row794 (.advance 3567 [5] .tail)))))
theorem ok791 : check row791 [61, 127, 313, 1783] 77334353019131658240 38923495629997356735 1784 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok792
  apply advance_checked (by decide +kernel)
  apply choose_checked ok794
  apply advance_checked (by decide +kernel)
  decide +kernel

def row796 : Cert := (.advance 5007 [3, 5, 17, 47] .tail)
theorem ok796 : check row796 [127, 223, 1951, 2503] 211880868476309345402880 106605254714096736962385 2504 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row795 : Cert := (.advance 2503 [3, 23] (.choose row796 (.advance 3903 [3, 47] .tail)))
theorem ok795 : check row795 [127, 223, 313, 1951] 84616960254117150720 42590992694405408295 1952 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok796
  apply advance_checked (by decide +kernel)
  decide +kernel

def row797 : Cert := (.advance 5007 [3, 5, 17] .tail)
theorem ok797 : check row797 [61, 127, 223, 2503] 108545526883355197440 54641340191746149135 2504 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row786 : Cert := (.advance 487 [5] (.choose row787 (.advance 1783 [3, 5, 7] (.choose row791 (.advance 1951 [] (.choose row795 (.advance 2503 [3, 23] (.choose row797 (.advance 5009 [3, 17] .tail)))))))))
theorem ok786 : check row786 [61, 127, 223, 313] 43348852589199360 21830339669095545 314 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok787
  apply advance_checked (by decide +kernel)
  apply choose_checked ok791
  apply advance_checked (by decide +kernel)
  apply choose_checked ok795
  apply advance_checked (by decide +kernel)
  apply choose_checked ok797
  apply advance_checked (by decide +kernel)
  decide +kernel

def row799 : Cert := (.advance 3567 [3, 5, 23] .tail)
theorem ok799 : check row799 [127, 157, 487, 1783] 120188421252663214080 60561477226225919265 1784 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row798 : Cert := (.advance 1783 [3, 5, 7] (.choose row799 (.advance 3897 [3, 5, 23] .tail)))
theorem ok798 : check row798 [127, 157, 223, 487] 67370191285125120 33966055651276455 488 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok799
  apply advance_checked (by decide +kernel)
  decide +kernel

def row801 : Cert := (.advance 3903 [3, 5, 23, 47] .tail)
theorem ok801 : check row801 [127, 157, 1783, 1951] 480753685010652856320 242618977553114514345 1952 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row800 : Cert := (.advance 1951 [] (.choose row801 (.advance 3567 [3, 5, 23] .tail)))
theorem ok800 : check row800 [61, 127, 157, 1783] 246287748468572160 124356216070279095 1784 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok801
  apply advance_checked (by decide +kernel)
  decide +kernel

def row802 : Cert := (.advance 3903 [3, 23, 47] .tail)
theorem ok802 : check row802 [127, 157, 223, 1951] 269480765140500480 136073459087557215 1952 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row785 : Cert := (.advance 313 [3, 11] (.choose row786 (.advance 487 [5] (.choose row798 (.advance 1783 [3, 5, 7] (.choose row800 (.advance 1951 [] (.choose row802 (.advance 3569 [3, 23] .tail)))))))))
theorem ok785 : check row785 [61, 127, 157, 223] 138053670666240 69745494150465 224 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok786
  apply advance_checked (by decide +kernel)
  apply choose_checked ok798
  apply advance_checked (by decide +kernel)
  apply choose_checked ok800
  apply advance_checked (by decide +kernel)
  apply choose_checked ok802
  apply advance_checked (by decide +kernel)
  decide +kernel

def row806 : Cert := .tail
theorem ok806 : check row806 [487, 1777, 2503] 420451098382676357283840 212047359464560205001255 2504 = true := by
  decide +kernel

def row805 : Cert := (.advance 2503 [3, 23] (.choose row806 (.advance 3555 [11] .tail)))
theorem ok805 : check row805 [313, 487, 1777] 167911780504263720960 84717283046168679585 1778 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok806
  apply advance_checked (by decide +kernel)
  decide +kernel

def row807 : Cert := .tail
theorem ok807 : check row807 [7, 127, 487, 2503] 236474183567309537280 119328846068970289815 2504 = true := by
  decide +kernel

def row808 : Cert := .tail
theorem ok808 : check row808 [127, 313, 487, 3583] 338467841016468602880 170817121640080123215 3584 = true := by
  decide +kernel

def row804 : Cert := (.advance 1777 [3, 5, 7] (.choose row805 (.advance 2503 [3, 23] (.choose row807 (.advance 3583 [3] (.choose row808 (.advance 3897 [5] .tail)))))))
theorem ok804 : check row804 [7, 127, 313, 487] 94438571712184320 47674329232509105 488 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok805
  apply advance_checked (by decide +kernel)
  apply choose_checked ok807
  apply advance_checked (by decide +kernel)
  apply choose_checked ok808
  apply advance_checked (by decide +kernel)
  decide +kernel

def row810 : Cert := .tail
theorem ok810 : check row810 [127, 853, 2503] 413829821242791690240 209009251944212848485 2504 = true := by
  decide +kernel

def row809 : Cert := (.advance 2503 [3, 5, 23] (.choose row810 (.advance 3413 [3] .tail)))
theorem ok809 : check row809 [127, 313, 853] 165267500496322560 83503496581786995 854 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok810
  apply advance_checked (by decide +kernel)
  decide +kernel

def row811 : Cert := .tail
theorem ok811 : check row811 [61, 313, 1777] 344081517426769920 173957460053734455 1778 = true := by
  decide +kernel

def row812 : Cert := .tail
theorem ok812 : check row812 [7, 127, 313, 1951] 377754286848737280 190990998629620665 1952 = true := by
  decide +kernel

def row813 : Cert := .tail
theorem ok813 : check row813 [7, 61, 127, 2503] 484578245014978560 245028431353121745 2504 = true := by
  decide +kernel

def row803 : Cert := (.advance 487 [3] (.choose row804 (.advance 853 [3, 5, 7] (.choose row809 (.advance 1777 [3, 5] (.choose row811 (.advance 1951 [3] (.choose row812 (.advance 2503 [3, 23] (.choose row813 (.advance 2505 [] .tail)))))))))))
theorem ok803 : check row803 [7, 61, 127, 313] 193521663344640 97893899861415 314 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok804
  apply advance_checked (by decide +kernel)
  apply choose_checked ok809
  apply advance_checked (by decide +kernel)
  apply choose_checked ok811
  apply advance_checked (by decide +kernel)
  apply choose_checked ok812
  apply advance_checked (by decide +kernel)
  apply choose_checked ok813
  apply advance_checked (by decide +kernel)
  decide +kernel

def row815 : Cert := .tail
theorem ok815 : check row815 [157, 487, 1777] 534750893325680640 270662246153893545 1778 = true := by
  decide +kernel

def row814 : Cert := (.advance 1777 [3, 5, 7] (.choose row815 (.advance 1949 [3] .tail)))
theorem ok814 : check row814 [7, 127, 157, 487] 300759782522880 152314150902585 488 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok815
  apply advance_checked (by decide +kernel)
  decide +kernel

def row816 : Cert := (.advance 1707 [3, 5] .tail)
theorem ok816 : check row816 [127, 157, 853] 526329619415040 266784334127115 854 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row817 : Cert := .tail
theorem ok817 : check row817 [61, 157, 1777] 1095801010913280 555774632759535 1778 = true := by
  decide +kernel

def row818 : Cert := .tail
theorem ok818 : check row818 [7, 127, 157, 1951] 1203039130091520 610194883800705 1952 = true := by
  decide +kernel

def row784 : Cert := (.advance 223 [] (.choose row785 (.advance 313 [3, 11] (.choose row803 (.advance 487 [3] (.choose row814 (.advance 853 [3, 7] (.choose row816 (.advance 1777 [3, 5] (.choose row817 (.advance 1951 [3] (.choose row818 (.advance 2513 [3, 13, 23] .tail)))))))))))))
theorem ok784 : check row784 [7, 61, 127, 157] 616311029760 312760063455 158 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok785
  apply advance_checked (by decide +kernel)
  apply choose_checked ok803
  apply advance_checked (by decide +kernel)
  apply choose_checked ok814
  apply advance_checked (by decide +kernel)
  apply choose_checked ok816
  apply advance_checked (by decide +kernel)
  apply choose_checked ok817
  apply advance_checked (by decide +kernel)
  apply choose_checked ok818
  apply advance_checked (by decide +kernel)
  decide +kernel

def row822 : Cert := .tail
theorem ok822 : check row822 [127, 487, 631, 1783] 480753685010652856320 243403134584385700995 1784 = true := by
  decide +kernel

def row821 : Cert := (.advance 1783 [3, 5, 7, 13] (.choose row822 (.advance 2525 [3, 23] .tail)))
theorem ok821 : check row821 [127, 223, 487, 631] 269480765140500480 136513255515639765 632 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok822
  apply advance_checked (by decide +kernel)
  decide +kernel

def row823 : Cert := .tail
theorem ok823 : check row823 [79, 127, 487, 1783] 760686210459893760 385741893160674645 1784 = true := by
  decide +kernel

def row820 : Cert := (.advance 631 [3, 7] (.choose row821 (.advance 1783 [3, 5, 7] (.choose row823 (.advance 1949 [3] .tail)))))
theorem ok820 : check row820 [79, 127, 223, 487] 426393615728640 216344303511315 488 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok821
  apply advance_checked (by decide +kernel)
  apply choose_checked ok823
  apply advance_checked (by decide +kernel)
  decide +kernel

def row825 : Cert := .tail
theorem ok825 : check row825 [61, 127, 631, 1783] 985150993874288640 499801097709210885 1784 = true := by
  decide +kernel

def row826 : Cert := .tail
theorem ok826 : check row826 [127, 223, 631, 1951] 1077923060562001920 546893966141710845 1952 = true := by
  decide +kernel

def row824 : Cert := (.advance 1783 [3, 5, 13] (.choose row825 (.advance 1951 [] (.choose row826 (.advance 2525 [3, 23] .tail)))))
theorem ok824 : check row824 [61, 127, 223, 631] 552214682664960 280314693050595 632 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok825
  apply advance_checked (by decide +kernel)
  apply choose_checked ok826
  apply advance_checked (by decide +kernel)
  decide +kernel

def row827 : Cert := .tail
theorem ok827 : check row827 [61, 79, 127, 1783] 1558783218155520 792077809364835 1784 = true := by
  decide +kernel

def row819 : Cert := (.advance 487 [3, 5, 11] (.choose row820 (.advance 631 [3, 7] (.choose row824 (.advance 1783 [3, 5] (.choose row827 (.advance 1785 [] .tail)))))))
theorem ok819 : check row819 [61, 79, 127, 223] 873757409280 444238816245 224 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok820
  apply advance_checked (by decide +kernel)
  apply choose_checked ok824
  apply advance_checked (by decide +kernel)
  apply choose_checked ok827
  apply advance_checked (by decide +kernel)
  decide +kernel

def row829 : Cert := (.advance 1263 [3, 5, 7, 13] .tail)
theorem ok829 : check row829 [7, 127, 487, 631] 1203039130091520 612167065092555 632 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row830 : Cert := .tail
theorem ok830 : check row830 [79, 487, 1777] 3384499324846080 1723963351298685 1778 = true := by
  decide +kernel

def row828 : Cert := (.advance 631 [3, 7] (.choose row829 (.advance 1777 [3, 5, 7] (.choose row830 (.advance 1949 [3] .tail)))))
theorem ok828 : check row828 [7, 79, 127, 487] 1903542927360 970153827405 488 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok829
  apply advance_checked (by decide +kernel)
  apply choose_checked ok830
  apply advance_checked (by decide +kernel)
  decide +kernel

def row832 : Cert := (.advance 1707 [3, 5, 13] .tail)
theorem ok832 : check row832 [127, 631, 853] 2105318477660160 1072235126332545 854 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row831 : Cert := (.advance 853 [] (.choose row832 (.advance 1263 [3, 5, 13] .tail)))
theorem ok831 : check row831 [7, 61, 127, 631] 2465244119040 1257016560765 632 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok832
  apply advance_checked (by decide +kernel)
  decide +kernel

def row833 : Cert := (.advance 1707 [3, 5] .tail)
theorem ok833 : check row833 [79, 127, 853] 3331200122880 1699263274695 854 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row783 : Cert := (.advance 157 [] (.choose row784 (.advance 223 [] (.choose row819 (.advance 487 [3, 11] (.choose row828 (.advance 631 [3, 7] (.choose row831 (.advance 853 [] (.choose row833 (.advance 1017 [3, 5] .tail)))))))))))
theorem ok783 : check row783 [7, 61, 79, 127] 3900702720 1992102315 128 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok784
  apply advance_checked (by decide +kernel)
  apply choose_checked ok819
  apply advance_checked (by decide +kernel)
  apply choose_checked ok828
  apply advance_checked (by decide +kernel)
  apply choose_checked ok831
  apply advance_checked (by decide +kernel)
  apply choose_checked ok833
  apply advance_checked (by decide +kernel)
  decide +kernel

def row838 : Cert := .tail
theorem ok838 : check row838 [313, 487, 1783] 294837220885439447040 149257813951249706535 1784 = true := by
  decide +kernel

def row837 : Cert := (.advance 1783 [3, 5, 7] (.choose row838 (.advance 1949 [3] .tail)))
theorem ok837 : check row837 [223, 313, 487] 165267500496322560 83711617471256145 488 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok838
  apply advance_checked (by decide +kernel)
  decide +kernel

def row836 : Cert := (.advance 487 [5] (.choose row837 (.advance 1253 [3, 5, 7] .tail)))
theorem ok836 : check row836 [61, 223, 313] 338662910853120 171892438339335 314 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok837
  apply advance_checked (by decide +kernel)
  decide +kernel

def row840 : Cert := .tail
theorem ok840 : check row840 [157, 487, 1783] 938972041036431360 476862025403353695 1784 = true := by
  decide +kernel

def row839 : Cert := (.advance 1783 [3, 5, 7] (.choose row840 (.advance 1949 [3] .tail)))
theorem ok839 : check row839 [157, 223, 487] 526329619415040 267449257096665 488 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok840
  apply advance_checked (by decide +kernel)
  decide +kernel

def row841 : Cert := .tail
theorem ok841 : check row841 [61, 157, 1783] 1924123034910720 979182803702985 1784 = true := by
  decide +kernel

def row835 : Cert := (.advance 313 [3] (.choose row836 (.advance 487 [5] (.choose row839 (.advance 1783 [3, 5, 7] (.choose row841 (.advance 1785 [] .tail)))))))
theorem ok835 : check row835 [61, 157, 223] 1078544302080 549177119295 224 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok836
  apply advance_checked (by decide +kernel)
  apply choose_checked ok839
  apply advance_checked (by decide +kernel)
  apply choose_checked ok841
  apply advance_checked (by decide +kernel)
  decide +kernel

def row843 : Cert := (.advance 1949 [3, 5, 7] .tail)
theorem ok843 : check row843 [7, 313, 487] 737801341501440 375388419153615 488 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row844 : Cert := (.advance 1707 [3, 5] .tail)
theorem ok844 : check row844 [313, 853] 1291152347627520 657507847100685 854 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row842 : Cert := (.advance 487 [3] (.choose row843 (.advance 853 [5, 7] (.choose row844 (.advance 1253 [3, 5] .tail)))))
theorem ok842 : check row842 [7, 61, 313] 1511887994880 770818109145 314 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok843
  apply advance_checked (by decide +kernel)
  apply choose_checked ok844
  apply advance_checked (by decide +kernel)
  decide +kernel

def row845 : Cert := (.advance 975 [3, 5, 7] .tail)
theorem ok845 : check row845 [7, 157, 487] 2349685800960 1199324022855 488 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row846 : Cert := .tail
theorem ok846 : check row846 [157, 853] 4111950151680 2100664048245 854 = true := by
  decide +kernel

def row834 : Cert := (.advance 223 [] (.choose row835 (.advance 313 [3] (.choose row842 (.advance 487 [3] (.choose row845 (.advance 853 [3, 7] (.choose row846 (.advance 1257 [3, 5] .tail)))))))))
theorem ok834 : check row834 [7, 61, 157] 4814929920 2462677665 158 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok835
  apply advance_checked (by decide +kernel)
  apply choose_checked ok842
  apply advance_checked (by decide +kernel)
  apply choose_checked ok845
  apply advance_checked (by decide +kernel)
  apply choose_checked ok846
  apply advance_checked (by decide +kernel)
  decide +kernel

def row849 : Cert := (.advance 1263 [3, 7, 13] .tail)
theorem ok849 : check row849 [223, 487, 631] 2105318477660160 1074907523745195 632 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row848 : Cert := (.advance 631 [7] (.choose row849 (.advance 975 [3, 7] .tail)))
theorem ok848 : check row848 [79, 223, 487] 3331200122880 1703498452845 488 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok849
  apply advance_checked (by decide +kernel)
  decide +kernel

def row850 : Cert := (.advance 1263 [3, 13] .tail)
theorem ok850 : check row850 [61, 223, 631] 4314177208320 2207202307485 632 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row847 : Cert := (.advance 487 [3, 5] (.choose row848 (.advance 631 [7] (.choose row850 (.advance 893 [3] .tail)))))
theorem ok847 : check row847 [61, 79, 223] 6826229760 3497943435 224 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok848
  apply advance_checked (by decide +kernel)
  apply choose_checked ok850
  apply advance_checked (by decide +kernel)
  decide +kernel

def row852 : Cert := (.advance 1263 [3, 5, 7, 13] .tail)
theorem ok852 : check row852 [7, 487, 631] 9398743203840 4820213110965 632 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row851 : Cert := (.advance 631 [7] (.choose row852 (.advance 975 [5, 7] .tail)))
theorem ok851 : check row851 [7, 79, 487] 14871429120 7639006515 488 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok852
  apply advance_checked (by decide +kernel)
  decide +kernel

def row854 : Cert := .tail
theorem ok854 : check row854 [631, 853] 16447800606720 8442796270335 854 = true := by
  decide +kernel

def row853 : Cert := (.advance 853 [] (.choose row854 (.advance 1263 [3, 5, 13] .tail)))
theorem ok853 : check row853 [7, 61, 631] 19259719680 9897768195 632 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok854
  apply advance_checked (by decide +kernel)
  decide +kernel

def row782 : Cert := (.advance 127 [3, 11] (.choose row783 (.advance 157 [] (.choose row834 (.advance 223 [] (.choose row847 (.advance 487 [3] (.choose row851 (.advance 631 [7] (.choose row853 (.advance 633 [] .tail)))))))))))
theorem ok782 : check row782 [7, 61, 79] 30474240 15685845 80 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok783
  apply advance_checked (by decide +kernel)
  apply choose_checked ok834
  apply advance_checked (by decide +kernel)
  apply choose_checked ok847
  apply advance_checked (by decide +kernel)
  apply choose_checked ok851
  apply advance_checked (by decide +kernel)
  apply choose_checked ok853
  apply advance_checked (by decide +kernel)
  decide +kernel

def row858 : Cert := (.advance 975 [3, 7] .tail)
theorem ok858 : check row858 [127, 277, 487] 926073634160640 472833326792085 488 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row857 : Cert := (.advance 487 [] (.choose row858 (.advance 1109 [3, 5, 7] .tail)))
theorem ok857 : check row857 [61, 127, 277] 1897691873280 970910321955 278 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok858
  apply advance_checked (by decide +kernel)
  decide +kernel

def row859 : Cert := (.advance 975 [3, 7] .tail)
theorem ok859 : check row859 [127, 139, 487] 3331200122880 1706979519105 488 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row856 : Cert := (.advance 277 [3, 11] (.choose row857 (.advance 487 [] (.choose row859 (.advance 1113 [3, 5, 7, 11] .tail)))))
theorem ok856 : check row856 [61, 127, 139] 6826229760 3505091415 140 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok857
  apply advance_checked (by decide +kernel)
  apply choose_checked ok859
  apply advance_checked (by decide +kernel)
  decide +kernel

def row861 : Cert := (.advance 975 [3, 7] .tail)
theorem ok861 : check row861 [5, 127, 223, 487] 5329920196608 2738535487485 488 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row860 : Cert := (.advance 487 [3, 5, 11] (.choose row861 (.advance 893 [3, 7] .tail)))
theorem ok860 : check row860 [5, 61, 127, 223] 10921967616 5623276155 224 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok861
  apply advance_checked (by decide +kernel)
  decide +kernel

def row862 : Cert := (.advance 975 [3, 5, 7, 13] .tail)
theorem ok862 : check row862 [5, 7, 127, 487] 23794286592 12280428195 488 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row863 : Cert := .tail
theorem ok863 : check row863 [5, 127, 853] 41640001536 21509661705 854 = true := by
  decide +kernel

def row855 : Cert := (.advance 139 [] (.choose row856 (.advance 223 [3] (.choose row860 (.advance 487 [3, 11] (.choose row862 (.advance 853 [3, 7, 13] (.choose row863 (.advance 1017 [3, 5] .tail)))))))))
theorem ok855 : check row855 [5, 7, 61, 127] 48758784 25216485 128 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok856
  apply advance_checked (by decide +kernel)
  apply choose_checked ok860
  apply advance_checked (by decide +kernel)
  apply choose_checked ok862
  apply advance_checked (by decide +kernel)
  apply choose_checked ok863
  apply advance_checked (by decide +kernel)
  decide +kernel

def row866 : Cert := (.advance 975 [7] .tail)
theorem ok866 : check row866 [277, 487] 7234950266880 3723097061355 488 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row865 : Cert := (.advance 487 [] (.choose row866 (.advance 555 [7] .tail)))
theorem ok865 : check row865 [61, 277] 14825717760 7644963165 278 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok866
  apply advance_checked (by decide +kernel)
  decide +kernel

def row867 : Cert := (.advance 975 [3, 7] .tail)
theorem ok867 : check row867 [139, 487] 26025000960 13440783615 488 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row864 : Cert := (.advance 277 [3] (.choose row865 (.advance 487 [] (.choose row867 (.advance 557 [3, 7] .tail)))))
theorem ok864 : check row864 [61, 139] 53329920 27599145 140 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok865
  apply advance_checked (by decide +kernel)
  apply choose_checked ok867
  apply advance_checked (by decide +kernel)
  decide +kernel

def row869 : Cert := (.advance 975 [3, 7] .tail)
theorem ok869 : check row869 [5, 223, 487] 41640001536 21563271555 488 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row868 : Cert := (.advance 487 [3, 5, 11] (.choose row869 (.advance 893 [3, 7] .tail)))
theorem ok868 : check row868 [5, 61, 223] 85327872 44277765 224 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok869
  apply advance_checked (by decide +kernel)
  decide +kernel

def row870 : Cert := .tail
theorem ok870 : check row870 [5, 7, 487] 185892864 96696285 488 = true := by
  decide +kernel

def row781 : Cert := (.advance 79 [3] (.choose row782 (.advance 127 [3, 11] (.choose row855 (.advance 139 [] (.choose row864 (.advance 223 [3] (.choose row868 (.advance 487 [3, 11] (.choose row870 (.advance 489 [] .tail)))))))))))
theorem ok781 : check row781 [5, 7, 61] 380928 198555 62 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok782
  apply advance_checked (by decide +kernel)
  apply choose_checked ok855
  apply advance_checked (by decide +kernel)
  apply choose_checked ok864
  apply advance_checked (by decide +kernel)
  apply choose_checked ok868
  apply advance_checked (by decide +kernel)
  apply choose_checked ok870
  apply advance_checked (by decide +kernel)
  decide +kernel

def row876 : Cert := .tail
theorem ok876 : check row876 [127, 223, 313, 991] 693581641427189760 354653551017601395 992 = true := by
  decide +kernel

def row875 : Cert := (.advance 991 [3, 5, 7] (.choose row876 (.advance 1253 [3, 5] .tail)))
theorem ok875 : check row875 [31, 127, 223, 313] 699175041761280 357874420804845 314 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok876
  apply advance_checked (by decide +kernel)
  decide +kernel

def row874 : Cert := (.advance 313 [3, 11, 13] (.choose row875 (.advance 893 [3, 5, 7] .tail)))
theorem ok874 : check row874 [31, 127, 157, 223] 2226672107520 1143368756565 224 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok875
  apply advance_checked (by decide +kernel)
  decide +kernel

def row878 : Cert := (.advance 867 [3, 5, 7] .tail)
theorem ok878 : check row878 [127, 313, 433] 1354651643412480 694886207212995 434 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row879 : Cert := .tail
theorem ok879 : check row879 [7, 127, 313, 991] 3096346613514240 1590374668240365 992 = true := by
  decide +kernel

def row877 : Cert := (.advance 433 [] (.choose row878 (.advance 991 [3, 5, 7] (.choose row879 (.advance 1253 [3, 5] .tail)))))
theorem ok877 : check row877 [7, 31, 127, 313] 3121317150720 1604818030515 314 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok878
  apply advance_checked (by decide +kernel)
  apply choose_checked ok879
  apply advance_checked (by decide +kernel)
  decide +kernel

def row880 : Cert := (.advance 867 [3, 5, 7] .tail)
theorem ok880 : check row880 [127, 157, 433] 4314177208320 2220083729115 434 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row881 : Cert := .tail
theorem ok881 : check row881 [7, 127, 157, 991] 9860976476160 5081069227605 992 = true := by
  decide +kernel

def row873 : Cert := (.advance 223 [] (.choose row874 (.advance 313 [3, 11, 13] (.choose row877 (.advance 433 [] (.choose row880 (.advance 991 [3, 5, 7] (.choose row881 (.advance 1257 [3, 5] .tail)))))))))
theorem ok873 : check row873 [7, 31, 127, 157] 9940500480 5127214155 158 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok874
  apply advance_checked (by decide +kernel)
  apply choose_checked ok877
  apply advance_checked (by decide +kernel)
  apply choose_checked ok880
  apply advance_checked (by decide +kernel)
  apply choose_checked ok881
  apply advance_checked (by decide +kernel)
  decide +kernel

def row884 : Cert := .tail
theorem ok884 : check row884 [127, 223, 631, 991] 8835434922639360 4553964931362945 992 = true := by
  decide +kernel

def row883 : Cert := (.advance 991 [3] (.choose row884 (.advance 1263 [3, 5, 13] .tail)))
theorem ok883 : check row883 [31, 127, 223, 631] 8906688430080 4595322836895 632 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok884
  apply advance_checked (by decide +kernel)
  decide +kernel

def row882 : Cert := (.advance 631 [3, 5, 7, 11, 13] (.choose row883 (.advance 893 [3] .tail)))
theorem ok882 : check row882 [31, 79, 127, 223] 14092861440 7282603545 224 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok883
  apply advance_checked (by decide +kernel)
  decide +kernel

def row886 : Cert := .tail
theorem ok886 : check row886 [127, 433, 631] 17256708833280 8922756898545 632 = true := by
  decide +kernel

def row885 : Cert := (.advance 631 [3, 7] (.choose row886 (.advance 867 [5] .tail)))
theorem ok885 : check row885 [79, 127, 433] 27304919040 14140660695 434 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok886
  apply advance_checked (by decide +kernel)
  decide +kernel

def row887 : Cert := .tail
theorem ok887 : check row887 [7, 31, 127, 631] 39762001920 20606828865 632 = true := by
  decide +kernel

def row888 : Cert := .tail
theorem ok888 : check row888 [7, 79, 127, 991] 62411243520 32363498265 992 = true := by
  decide +kernel

def row872 : Cert := (.advance 157 [] (.choose row873 (.advance 223 [] (.choose row882 (.advance 433 [3, 11, 13] (.choose row885 (.advance 631 [3, 7] (.choose row887 (.advance 991 [3, 5] (.choose row888 (.advance 1017 [5] .tail)))))))))))
theorem ok872 : check row872 [7, 31, 79, 127] 62914560 32657415 128 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok873
  apply advance_checked (by decide +kernel)
  apply choose_checked ok882
  apply advance_checked (by decide +kernel)
  apply choose_checked ok885
  apply advance_checked (by decide +kernel)
  apply choose_checked ok887
  apply advance_checked (by decide +kernel)
  apply choose_checked ok888
  apply advance_checked (by decide +kernel)
  decide +kernel

def row891 : Cert := (.advance 627 [3, 5, 7] .tail)
theorem ok891 : check row891 [31, 223, 313] 5462305013760 2817908825235 314 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row890 : Cert := (.advance 313 [3, 13] (.choose row891 (.advance 893 [3, 5, 7] .tail)))
theorem ok890 : check row890 [31, 157, 223] 17395875840 9002903595 224 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok891
  apply advance_checked (by decide +kernel)
  decide +kernel

def row893 : Cert := (.advance 867 [5, 7] .tail)
theorem ok893 : check row893 [313, 433] 10583215964160 5471544938685 434 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row892 : Cert := (.advance 433 [] (.choose row893 (.advance 627 [3, 5, 7] .tail)))
theorem ok892 : check row892 [7, 31, 313] 24385290240 12636362445 314 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok893
  apply advance_checked (by decide +kernel)
  decide +kernel

def row894 : Cert := (.advance 867 [3, 5, 7] .tail)
theorem ok894 : check row894 [157, 433] 33704509440 17480974245 434 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row889 : Cert := (.advance 223 [] (.choose row890 (.advance 313 [3, 13] (.choose row892 (.advance 433 [] (.choose row894 (.advance 629 [3, 7] .tail)))))))
theorem ok889 : check row889 [7, 31, 157] 77660160 40371765 158 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok890
  apply advance_checked (by decide +kernel)
  apply choose_checked ok892
  apply advance_checked (by decide +kernel)
  apply choose_checked ok894
  apply advance_checked (by decide +kernel)
  decide +kernel

def row896 : Cert := .tail
theorem ok896 : check row896 [31, 223, 631] 69583503360 36183644385 632 = true := by
  decide +kernel

def row895 : Cert := (.advance 631 [3, 5, 7, 13] (.choose row896 (.advance 893 [3] .tail)))
theorem ok895 : check row895 [31, 79, 223] 110100480 57343335 224 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok896
  apply advance_checked (by decide +kernel)
  decide +kernel

def row897 : Cert := .tail
theorem ok897 : check row897 [79, 433] 213319680 111343785 434 = true := by
  decide +kernel

def row898 : Cert := .tail
theorem ok898 : check row898 [7, 31, 631] 310640640 162258495 632 = true := by
  decide +kernel

def row871 : Cert := (.advance 127 [3] (.choose row872 (.advance 157 [] (.choose row889 (.advance 223 [] (.choose row895 (.advance 433 [3, 13] (.choose row897 (.advance 631 [3, 7] (.choose row898 (.advance 633 [] .tail)))))))))))
theorem ok871 : check row871 [7, 31, 79] 491520 257145 80 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok872
  apply advance_checked (by decide +kernel)
  apply choose_checked ok889
  apply advance_checked (by decide +kernel)
  apply choose_checked ok895
  apply advance_checked (by decide +kernel)
  apply choose_checked ok897
  apply advance_checked (by decide +kernel)
  apply choose_checked ok898
  apply advance_checked (by decide +kernel)
  decide +kernel

def row901 : Cert := (.advance 555 [3, 7] .tail)
theorem ok901 : check row901 [31, 127, 277] 30607933440 15916562655 278 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row900 : Cert := (.advance 277 [3, 11, 13] (.choose row901 (.advance 557 [3, 7] .tail)))
theorem ok900 : check row900 [31, 127, 139] 110100480 57460515 140 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok901
  apply advance_checked (by decide +kernel)
  decide +kernel

def row903 : Cert := .tail
theorem ok903 : check row903 [127, 223, 619] 109219676160 57062425245 620 = true := by
  decide +kernel

def row902 : Cert := (.advance 619 [3, 5, 7, 11, 13] (.choose row903 (.advance 893 [3] .tail)))
theorem ok902 : check row902 [5, 31, 127, 223] 176160768 92184855 224 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok903
  apply advance_checked (by decide +kernel)
  decide +kernel

def row904 : Cert := .tail
theorem ok904 : check row904 [5, 127, 433] 341311488 178995705 434 = true := by
  decide +kernel

def row899 : Cert := (.advance 139 [] (.choose row900 (.advance 223 [3] (.choose row902 (.advance 433 [3, 11, 13] (.choose row904 (.advance 509 [3] .tail)))))))
theorem ok899 : check row899 [5, 7, 31, 127] 786432 413385 128 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok900
  apply advance_checked (by decide +kernel)
  apply choose_checked ok902
  apply advance_checked (by decide +kernel)
  apply choose_checked ok904
  apply advance_checked (by decide +kernel)
  decide +kernel

def row906 : Cert := (.advance 555 [3, 7] .tail)
theorem ok906 : check row906 [31, 277] 239124480 125327265 278 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row905 : Cert := (.advance 277 [3, 13] (.choose row906 (.advance 557 [3, 7] .tail)))
theorem ok905 : check row905 [31, 139] 860160 452445 140 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok906
  apply advance_checked (by decide +kernel)
  decide +kernel

def row907 : Cert := (.advance 447 [3, 5, 11, 13] .tail)
theorem ok907 : check row907 [5, 31, 223] 1376256 725865 224 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row908 : Cert := .tail
theorem ok908 : check row908 [5, 433] 2666496 1409415 434 = true := by
  decide +kernel

def row780 : Cert := (.advance 61 [3, 5] (.choose row781 (.advance 79 [3] (.choose row871 (.advance 127 [3] (.choose row899 (.advance 139 [] (.choose row905 (.advance 223 [3] (.choose row907 (.advance 433 [3, 11, 13] (.choose row908 (.advance 497 [3] .tail)))))))))))))
theorem ok780 : check row780 [5, 7, 31] 6144 3255 32 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok781
  apply advance_checked (by decide +kernel)
  apply choose_checked ok871
  apply advance_checked (by decide +kernel)
  apply choose_checked ok899
  apply advance_checked (by decide +kernel)
  apply choose_checked ok905
  apply advance_checked (by decide +kernel)
  apply choose_checked ok907
  apply advance_checked (by decide +kernel)
  apply choose_checked ok908
  apply advance_checked (by decide +kernel)
  decide +kernel

def row913 : Cert := (.advance 627 [3, 5, 7] .tail)
theorem ok913 : check row913 [127, 223, 313] 21849220055040 11544336154995 314 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row912 : Cert := (.advance 313 [3, 11] (.choose row913 (.advance 447 [5] .tail)))
theorem ok912 : check row912 [127, 157, 223] 69583503360 36882863115 224 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok913
  apply advance_checked (by decide +kernel)
  decide +kernel

def row914 : Cert := .tail
theorem ok914 : check row914 [7, 127, 313] 97541160960 51768323565 314 = true := by
  decide +kernel

def row911 : Cert := (.advance 223 [] (.choose row912 (.advance 313 [3, 11] (.choose row914 (.advance 315 [] .tail)))))
theorem ok911 : check row911 [7, 127, 157] 310640640 165394005 158 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok912
  apply advance_checked (by decide +kernel)
  apply choose_checked ok914
  apply advance_checked (by decide +kernel)
  decide +kernel

def row915 : Cert := (.advance 447 [3, 5, 11] .tail)
theorem ok915 : check row915 [79, 127, 223] 440401920 234922695 224 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row910 : Cert := (.advance 157 [] (.choose row911 (.advance 223 [] (.choose row915 (.advance 509 [3, 11] .tail)))))
theorem ok910 : check row910 [7, 79, 127] 1966080 1053465 128 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok911
  apply advance_checked (by decide +kernel)
  apply choose_checked ok915
  apply advance_checked (by decide +kernel)
  decide +kernel

def row918 : Cert := .tail
theorem ok918 : check row918 [223, 313] 170697031680 90900284685 314 = true := by
  decide +kernel

def row917 : Cert := (.advance 313 [3] (.choose row918 (.advance 447 [5] .tail)))
theorem ok917 : check row917 [157, 223] 543621120 290416245 224 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok918
  apply advance_checked (by decide +kernel)
  decide +kernel

def row919 : Cert := .tail
theorem ok919 : check row919 [7, 313] 762040320 407624595 314 = true := by
  decide +kernel

def row916 : Cert := (.advance 223 [] (.choose row917 (.advance 313 [3] (.choose row919 (.advance 315 [] .tail)))))
theorem ok916 : check row916 [7, 157] 2426880 1302315 158 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok917
  apply advance_checked (by decide +kernel)
  apply choose_checked ok919
  apply advance_checked (by decide +kernel)
  decide +kernel

def row920 : Cert := (.advance 447 [3, 5] .tail)
theorem ok920 : check row920 [79, 223] 3440640 1849785 224 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row909 : Cert := (.advance 127 [3] (.choose row910 (.advance 157 [] (.choose row916 (.advance 223 [] (.choose row920 (.advance 317 [3] .tail)))))))
theorem ok909 : check row909 [7, 79] 15360 8295 80 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok910
  apply advance_checked (by decide +kernel)
  apply choose_checked ok916
  apply advance_checked (by decide +kernel)
  apply choose_checked ok920
  apply advance_checked (by decide +kernel)
  decide +kernel

def row923 : Cert := .tail
theorem ok923 : check row923 [127, 277] 956497920 513437505 278 = true := by
  decide +kernel

def row922 : Cert := (.advance 277 [3, 11] (.choose row923 (.advance 279 [] .tail)))
theorem ok922 : check row922 [127, 139] 3440640 1853565 140 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok923
  apply advance_checked (by decide +kernel)
  decide +kernel

def row924 : Cert := (.advance 447 [3, 5, 11] .tail)
theorem ok924 : check row924 [5, 127, 223] 5505024 2973705 224 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row921 : Cert := (.advance 139 [] (.choose row922 (.advance 223 [3] (.choose row924 (.advance 255 [11] .tail)))))
theorem ok921 : check row921 [5, 7, 127] 24576 13335 128 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok922
  apply advance_checked (by decide +kernel)
  apply choose_checked ok924
  apply advance_checked (by decide +kernel)
  decide +kernel

def row926 : Cert := .tail
theorem ok926 : check row926 [277] 7472640 4042815 278 = true := by
  decide +kernel

def row925 : Cert := (.advance 277 [3] (.choose row926 (.advance 279 [] .tail)))
theorem ok925 : check row925 [139] 26880 14595 140 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok926
  apply advance_checked (by decide +kernel)
  decide +kernel

def row927 : Cert := .tail
theorem ok927 : check row927 [5, 223] 43008 23415 224 = true := by
  decide +kernel

def row3 : Cert := (.advance 13 [3] (.choose row4 (.advance 19 [3] (.choose row51 (.advance 31 [3] (.choose row780 (.advance 79 [3, 5] (.choose row909 (.advance 127 [3] (.choose row921 (.advance 139 [] (.choose row925 (.advance 223 [3] (.choose row927 (.advance 225 [] .tail)))))))))))))))
theorem ok3 : check row3 [5, 7] 192 105 8 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok4
  apply advance_checked (by decide +kernel)
  apply choose_checked ok51
  apply advance_checked (by decide +kernel)
  apply choose_checked ok780
  apply advance_checked (by decide +kernel)
  apply choose_checked ok909
  apply advance_checked (by decide +kernel)
  apply choose_checked ok921
  apply advance_checked (by decide +kernel)
  apply choose_checked ok925
  apply advance_checked (by decide +kernel)
  apply choose_checked ok927
  apply advance_checked (by decide +kernel)
  decide +kernel

def row933 : Cert := (.advance 255 [3, 5, 11] .tail)
theorem ok933 : check row933 [61, 73, 127] 342774251520 184869256245 128 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row932 : Cert := (.advance 127 [11] (.choose row933 (.advance 293 [3, 5] .tail)))
theorem ok932 : check row932 [61, 73] 2677923840 1455663435 74 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok933
  apply advance_checked (by decide +kernel)
  decide +kernel

def row934 : Cert := (.advance 255 [3, 11] .tail)
theorem ok934 : check row934 [37, 61, 127] 4632084480 2532455565 128 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row931 : Cert := (.advance 73 [3] (.choose row932 (.advance 127 [11] (.choose row934 (.advance 245 [3] .tail)))))
theorem ok931 : check row931 [37, 61] 36188160 19940595 62 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok932
  apply advance_checked (by decide +kernel)
  apply choose_checked ok934
  apply advance_checked (by decide +kernel)
  decide +kernel

def row936 : Cert := (.advance 255 [5, 11, 13] .tail)
theorem ok936 : check row936 [31, 73, 127] 5528616960 3030643545 128 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row935 : Cert := (.advance 127 [3] (.choose row936 (.advance 293 [3, 5, 13] .tail)))
theorem ok935 : check row935 [31, 73] 43192320 23863335 74 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok936
  apply advance_checked (by decide +kernel)
  decide +kernel

def row937 : Cert := (.advance 255 [3, 11, 13] .tail)
theorem ok937 : check row937 [31, 37, 127] 74711040 41515665 128 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row930 : Cert := (.advance 61 [] (.choose row931 (.advance 73 [3] (.choose row935 (.advance 127 [3] (.choose row937 (.advance 297 [3, 5, 13] .tail)))))))
theorem ok930 : check row930 [31, 37] 583680 326895 38 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok931
  apply advance_checked (by decide +kernel)
  apply choose_checked ok935
  apply advance_checked (by decide +kernel)
  apply choose_checked ok937
  apply advance_checked (by decide +kernel)
  decide +kernel

def row940 : Cert := (.advance 303 [3, 7, 11] .tail)
theorem ok940 : check row940 [61, 127, 151] 18528337920 10335156495 152 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row939 : Cert := (.advance 151 [] (.choose row940 (.advance 255 [3, 11] .tail)))
theorem ok939 : check row939 [19, 61, 127] 121896960 68444745 128 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok940
  apply advance_checked (by decide +kernel)
  decide +kernel

def row941 : Cert := .tail
theorem ok941 : check row941 [61, 151] 144752640 81379185 152 = true := by
  decide +kernel

def row938 : Cert := (.advance 127 [3, 11] (.choose row939 (.advance 151 [] (.choose row941 (.advance 245 [3] .tail)))))
theorem ok938 : check row938 [19, 61] 952320 538935 62 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok939
  apply advance_checked (by decide +kernel)
  apply choose_checked ok941
  apply advance_checked (by decide +kernel)
  decide +kernel

def row929 : Cert := (.advance 37 [] (.choose row930 (.advance 61 [] (.choose row938 (.advance 125 [3] .tail)))))
theorem ok929 : check row929 [19, 31] 15360 8835 32 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok930
  apply advance_checked (by decide +kernel)
  apply choose_checked ok938
  apply advance_checked (by decide +kernel)
  decide +kernel

def row944 : Cert := (.advance 255 [5, 11] .tail)
theorem ok944 : check row944 [73, 127] 172769280 97762695 128 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row943 : Cert := (.advance 127 [] (.choose row944 (.advance 147 [5] .tail)))
theorem ok943 : check row943 [73] 1349760 769785 74 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok944
  apply advance_checked (by decide +kernel)
  decide +kernel

def row945 : Cert := .tail
theorem ok945 : check row945 [37, 127] 2334720 1339215 128 = true := by
  decide +kernel

def row942 : Cert := (.advance 73 [3] (.choose row943 (.advance 127 [] (.choose row945 (.advance 149 [3] .tail)))))
theorem ok942 : check row942 [37] 18240 10545 38 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok943
  apply advance_checked (by decide +kernel)
  apply choose_checked ok945
  apply advance_checked (by decide +kernel)
  decide +kernel

def row946 : Cert := .tail
theorem ok946 : check row946 [19, 127] 61440 36195 128 = true := by
  decide +kernel

def row947 : Cert := .tail
theorem ok947 : check row947 [151] 72960 43035 152 = true := by
  decide +kernel

def row928 : Cert := (.advance 31 [] (.choose row929 (.advance 37 [] (.choose row942 (.advance 127 [3] (.choose row946 (.advance 151 [] (.choose row947 (.advance 153 [] .tail)))))))))
theorem ok928 : check row928 [19] 480 285 20 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok929
  apply advance_checked (by decide +kernel)
  apply choose_checked ok942
  apply advance_checked (by decide +kernel)
  apply choose_checked ok946
  apply advance_checked (by decide +kernel)
  apply choose_checked ok947
  apply advance_checked (by decide +kernel)
  decide +kernel

def row951 : Cert := .tail
theorem ok951 : check row951 [61, 79, 127] 487587840 284586045 128 = true := by
  decide +kernel

def row952 : Cert := .tail
theorem ok952 : check row952 [61, 157] 601866240 351811095 158 = true := by
  decide +kernel

def row950 : Cert := (.advance 127 [11] (.choose row951 (.advance 157 [] (.choose row952 (.advance 159 [] .tail)))))
theorem ok950 : check row950 [61, 79] 3809280 2240835 80 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok951
  apply advance_checked (by decide +kernel)
  apply choose_checked ok952
  apply advance_checked (by decide +kernel)
  decide +kernel

def row949 : Cert := (.advance 79 [3] (.choose row950 (.advance 123 [11] .tail)))
theorem ok949 : check row949 [5, 61] 47616 28365 62 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok950
  apply advance_checked (by decide +kernel)
  decide +kernel

def row954 : Cert := .tail
theorem ok954 : check row954 [31, 79, 127] 7864320 4665345 128 = true := by
  decide +kernel

def row955 : Cert := .tail
theorem ok955 : check row955 [31, 157] 9707520 5767395 158 = true := by
  decide +kernel

def row953 : Cert := (.advance 127 [3] (.choose row954 (.advance 157 [] (.choose row955 (.advance 159 [] .tail)))))
theorem ok953 : check row953 [31, 79] 61440 36735 80 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok954
  apply advance_checked (by decide +kernel)
  apply choose_checked ok955
  apply advance_checked (by decide +kernel)
  decide +kernel

def row948 : Cert := (.advance 61 [3] (.choose row949 (.advance 79 [3] (.choose row953 (.advance 125 [3] .tail)))))
theorem ok948 : check row948 [5, 31] 768 465 32 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok949
  apply advance_checked (by decide +kernel)
  apply choose_checked ok953
  apply advance_checked (by decide +kernel)
  decide +kernel

def row956 : Cert := .tail
theorem ok956 : check row956 [79] 1920 1185 80 = true := by
  decide +kernel

def row2 : Cert := (.advance 7 [] (.choose row3 (.advance 19 [3] (.choose row928 (.advance 31 [] (.choose row948 (.advance 79 [3] (.choose row956 (.advance 81 [] .tail)))))))))
theorem ok2 : check row2 [5] 24 15 6 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok3
  apply advance_checked (by decide +kernel)
  apply choose_checked ok928
  apply advance_checked (by decide +kernel)
  apply choose_checked ok948
  apply advance_checked (by decide +kernel)
  apply choose_checked ok956
  apply advance_checked (by decide +kernel)
  decide +kernel

def row966 : Cert := (.advance 1647 [3, 5, 7] .tail)
theorem ok966 : check row966 [43, 127, 487, 823] 2512140626426855424 1280221329800672259 824 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row965 : Cert := (.advance 823 [3, 7] (.choose row966 (.advance 1949 [3, 5, 7] .tail)))
theorem ok965 : check row965 [43, 103, 127, 487] 3048714352459776 1555554471203733 488 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok966
  apply advance_checked (by decide +kernel)
  decide +kernel

def row967 : Cert := (.advance 1647 [3, 5] .tail)
theorem ok967 : check row967 [43, 61, 127, 823] 5147829152514048 2628791231623557 824 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row964 : Cert := (.advance 487 [3, 5, 7, 11] (.choose row965 (.advance 823 [3, 7] (.choose row967 (.advance 1017 [3, 5] .tail)))))
theorem ok964 : check row964 [43, 61, 103, 127] 6247365476352 3194157025059 128 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok965
  apply advance_checked (by decide +kernel)
  apply choose_checked ok967
  apply advance_checked (by decide +kernel)
  decide +kernel

def row969 : Cert := .tail
theorem ok969 : check row969 [43, 487, 823] 19626098643959808 10080482911816317 824 = true := by
  decide +kernel

def row968 : Cert := (.advance 823 [3, 7] (.choose row969 (.advance 975 [7] .tail)))
theorem ok968 : check row968 [43, 103, 487] 23818080878592 12248460403179 488 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok969
  apply advance_checked (by decide +kernel)
  decide +kernel

def row970 : Cert := .tail
theorem ok970 : check row970 [43, 61, 823] 40217415254016 20699143556091 824 = true := by
  decide +kernel

def row963 : Cert := (.advance 127 [11] (.choose row964 (.advance 487 [3, 5, 7] (.choose row968 (.advance 823 [3, 7] (.choose row970 (.advance 825 [] .tail)))))))
theorem ok963 : check row963 [43, 61, 103] 48807542784 25150842717 104 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok964
  apply advance_checked (by decide +kernel)
  apply choose_checked ok968
  apply advance_checked (by decide +kernel)
  apply choose_checked ok970
  apply advance_checked (by decide +kernel)
  decide +kernel

def row972 : Cert := (.advance 975 [3, 7] .tail)
theorem ok972 : check row972 [13, 43, 127, 487] 29314561081344 15102470594211 488 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row971 : Cert := (.advance 487 [3, 5, 7, 11] (.choose row972 (.advance 1017 [3, 5, 7] .tail)))
theorem ok971 : check row971 [13, 43, 61, 127] 60070821888 31011233253 128 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok972
  apply advance_checked (by decide +kernel)
  decide +kernel

def row973 : Cert := .tail
theorem ok973 : check row973 [13, 43, 487] 229020008448 118917091293 488 = true := by
  decide +kernel

def row962 : Cert := (.advance 103 [3, 5] (.choose row963 (.advance 127 [11] (.choose row971 (.advance 487 [3, 5, 7] (.choose row973 (.advance 489 [] .tail)))))))
theorem ok962 : check row962 [13, 43, 61] 469303296 244182939 62 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok963
  apply advance_checked (by decide +kernel)
  apply choose_checked ok971
  apply advance_checked (by decide +kernel)
  apply choose_checked ok973
  apply advance_checked (by decide +kernel)
  decide +kernel

def row976 : Cert := .tail
theorem ok976 : check row976 [31, 43, 127, 823] 83029502459904 43094938223337 824 = true := by
  decide +kernel

def row977 : Cert := .tail
theorem ok977 : check row977 [43, 103, 127, 991] 99957847621632 51891960849729 992 = true := by
  decide +kernel

def row975 : Cert := (.advance 823 [3, 5, 7, 11, 13] (.choose row976 (.advance 991 [] (.choose row977 (.advance 1017 [5] .tail)))))
theorem ok975 : check row975 [31, 43, 103, 127] 100763959296 52363229919 128 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok976
  apply advance_checked (by decide +kernel)
  apply choose_checked ok977
  apply advance_checked (by decide +kernel)
  decide +kernel

def row974 : Cert := (.advance 127 [3] (.choose row975 (.advance 413 [3, 5, 7, 13] .tail)))
theorem ok974 : check row974 [31, 43, 103] 787218432 412308897 104 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok975
  apply advance_checked (by decide +kernel)
  decide +kernel

def row978 : Cert := (.advance 509 [3, 5, 7, 11, 13] .tail)
theorem ok978 : check row978 [13, 31, 43, 127] 968884224 508380873 128 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row961 : Cert := (.advance 61 [3] (.choose row962 (.advance 103 [3, 5] (.choose row974 (.advance 127 [3] (.choose row978 (.advance 345 [3, 7, 13] .tail)))))))
theorem ok961 : check row961 [13, 31, 43] 7569408 4002999 44 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok962
  apply advance_checked (by decide +kernel)
  apply choose_checked ok974
  apply advance_checked (by decide +kernel)
  apply choose_checked ok978
  apply advance_checked (by decide +kernel)
  decide +kernel

def row982 : Cert := .tail
theorem ok982 : check row982 [11, 103, 127, 487] 69288962555904 36175685376831 488 = true := by
  decide +kernel

def row981 : Cert := (.advance 487 [3, 5, 11] (.choose row982 (.advance 509 [3] .tail)))
theorem ok981 : check row981 [11, 61, 103, 127] 141985579008 74282721513 128 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok982
  apply advance_checked (by decide +kernel)
  decide +kernel

def row980 : Cert := (.advance 127 [11] (.choose row981 (.advance 413 [3, 5] .tail)))
theorem ok980 : check row980 [11, 61, 103] 1109262336 584903319 104 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok981
  apply advance_checked (by decide +kernel)
  decide +kernel

def row984 : Cert := .tail
theorem ok984 : check row984 [11, 13, 127, 487] 666240024576 351220246377 488 = true := by
  decide +kernel

def row983 : Cert := (.advance 487 [3, 5, 11] (.choose row984 (.advance 509 [3] .tail)))
theorem ok983 : check row983 [11, 13, 61, 127] 1365245952 721191471 128 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok984
  apply advance_checked (by decide +kernel)
  decide +kernel

def row985 : Cert := .tail
theorem ok985 : check row985 [11, 13, 487] 5205000192 2765513751 488 = true := by
  decide +kernel

def row979 : Cert := (.advance 103 [3] (.choose row980 (.advance 127 [11] (.choose row983 (.advance 487 [3, 5] (.choose row985 (.advance 489 [] .tail)))))))
theorem ok979 : check row979 [11, 13, 61] 10665984 5678673 62 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok980
  apply advance_checked (by decide +kernel)
  apply choose_checked ok983
  apply advance_checked (by decide +kernel)
  apply choose_checked ok985
  apply advance_checked (by decide +kernel)
  decide +kernel

def row987 : Cert := (.advance 509 [3, 5, 11, 13] .tail)
theorem ok987 : check row987 [11, 31, 103, 127] 2290089984 1217749533 128 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row986 : Cert := (.advance 127 [3] (.choose row987 (.advance 413 [3, 5, 13] .tail)))
theorem ok986 : check row986 [11, 31, 103] 17891328 9588579 104 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok987
  apply advance_checked (by decide +kernel)
  decide +kernel

def row988 : Cert := (.advance 509 [3, 5, 11, 13] .tail)
theorem ok988 : check row988 [11, 13, 31, 127] 22020096 11822811 128 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row960 : Cert := (.advance 43 [] (.choose row961 (.advance 61 [3] (.choose row979 (.advance 103 [3] (.choose row986 (.advance 127 [3] (.choose row988 (.advance 249 [3, 5, 13] .tail)))))))))
theorem ok960 : check row960 [11, 13, 31] 172032 93093 32 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok961
  apply advance_checked (by decide +kernel)
  apply choose_checked ok979
  apply advance_checked (by decide +kernel)
  apply choose_checked ok986
  apply advance_checked (by decide +kernel)
  apply choose_checked ok988
  apply advance_checked (by decide +kernel)
  decide +kernel

def row991 : Cert := (.advance 509 [3, 5, 7, 11] .tail)
theorem ok991 : check row991 [43, 103, 127] 3148873728 1689136449 128 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row990 : Cert := (.advance 127 [] (.choose row991 (.advance 413 [3, 5, 7] .tail)))
theorem ok990 : check row990 [43, 103] 24600576 13300287 104 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok991
  apply advance_checked (by decide +kernel)
  decide +kernel

def row992 : Cert := (.advance 255 [3, 11] .tail)
theorem ok992 : check row992 [13, 43, 127] 30277632 16399383 128 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row989 : Cert := (.advance 103 [3, 5] (.choose row990 (.advance 127 [] (.choose row992 (.advance 345 [3, 7] .tail)))))
theorem ok989 : check row989 [13, 43] 236544 129129 44 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok990
  apply advance_checked (by decide +kernel)
  apply choose_checked ok992
  apply advance_checked (by decide +kernel)
  decide +kernel

def row994 : Cert := (.advance 255 [5, 11] .tail)
theorem ok994 : check row994 [11, 103, 127] 71565312 39282243 128 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row993 : Cert := (.advance 127 [] (.choose row994 (.advance 207 [5] .tail)))
theorem ok993 : check row993 [11, 103] 559104 309309 104 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok994
  apply advance_checked (by decide +kernel)
  decide +kernel

def row995 : Cert := (.advance 255 [3, 5, 11] .tail)
theorem ok995 : check row995 [11, 13, 127] 688128 381381 128 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row959 : Cert := (.advance 31 [3, 5] (.choose row960 (.advance 43 [] (.choose row989 (.advance 103 [3] (.choose row993 (.advance 127 [] (.choose row995 (.advance 209 [3, 5] .tail)))))))))
theorem ok959 : check row959 [11, 13] 5376 3003 14 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok960
  apply advance_checked (by decide +kernel)
  apply choose_checked ok989
  apply advance_checked (by decide +kernel)
  apply choose_checked ok993
  apply advance_checked (by decide +kernel)
  apply choose_checked ok995
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1000 : Cert := .tail
theorem ok1000 : check row1000 [43, 61, 127, 223] 961133150208 531961924263 224 = true := by
  decide +kernel

def row999 : Cert := (.advance 223 [3] (.choose row1000 (.advance 255 [3, 11] .tail)))
theorem ok999 : check row999 [7, 43, 61, 127] 4290772992 2385479481 128 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1000
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1001 : Cert := .tail
theorem ok1001 : check row1001 [43, 61, 223] 7508852736 4188676569 224 = true := by
  decide +kernel

def row998 : Cert := (.advance 127 [3, 5, 11] (.choose row999 (.advance 223 [3] (.choose row1001 (.advance 245 [3] .tail)))))
theorem ok998 : check row998 [7, 43, 61] 33521664 18783303 62 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok999
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1001
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1003 : Cert := .tail
theorem ok1003 : check row1003 [31, 43, 127, 223] 15502147584 8720687283 224 = true := by
  decide +kernel

def row1002 : Cert := (.advance 223 [3] (.choose row1003 (.advance 255 [11, 13] .tail)))
theorem ok1002 : check row1002 [7, 31, 43, 127] 69206016 39106221 128 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1003
  apply advance_checked (by decide +kernel)
  decide +kernel

def row997 : Cert := (.advance 61 [5] (.choose row998 (.advance 127 [3, 5] (.choose row1002 (.advance 173 [3] .tail)))))
theorem ok997 : check row997 [7, 31, 43] 540672 307923 44 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok998
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1002
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1006 : Cert := .tail
theorem ok1006 : check row1006 [11, 61, 127, 223] 21843935232 12371207541 224 = true := by
  decide +kernel

def row1005 : Cert := (.advance 223 [3, 5] (.choose row1006 (.advance 255 [3, 11] .tail)))
theorem ok1005 : check row1005 [7, 11, 61, 127] 97517568 55476267 128 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1006
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1007 : Cert := .tail
theorem ok1007 : check row1007 [11, 61, 223] 170655744 97411083 224 = true := by
  decide +kernel

def row1004 : Cert := (.advance 127 [3, 11] (.choose row1005 (.advance 223 [3, 5] (.choose row1007 (.advance 245 [3] .tail)))))
theorem ok1004 : check row1004 [7, 11, 61] 761856 436821 62 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1005
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1007
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1009 : Cert := .tail
theorem ok1009 : check row1009 [11, 31, 127, 223] 352321536 202806681 224 = true := by
  decide +kernel

def row1008 : Cert := (.advance 223 [3, 5] (.choose row1009 (.advance 255 [11, 13] .tail)))
theorem ok1008 : check row1008 [7, 11, 31, 127] 1572864 909447 128 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1009
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1010 : Cert := .tail
theorem ok1010 : check row1010 [11, 31, 223] 2752512 1596903 224 = true := by
  decide +kernel

def row996 : Cert := (.advance 43 [] (.choose row997 (.advance 61 [5] (.choose row1004 (.advance 127 [3] (.choose row1008 (.advance 223 [3, 5] (.choose row1010 (.advance 249 [13] .tail)))))))))
theorem ok996 : check row996 [7, 11, 31] 12288 7161 32 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok997
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1004
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1008
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1010
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1012 : Cert := .tail
theorem ok1012 : check row1012 [7, 43, 127] 2162688 1261491 128 = true := by
  decide +kernel

def row1011 : Cert := (.advance 127 [3, 5] (.choose row1012 (.advance 173 [3] .tail)))
theorem ok1011 : check row1011 [7, 43] 16896 9933 44 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1012
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1013 : Cert := .tail
theorem ok1013 : check row1013 [7, 11, 127] 49152 29337 128 = true := by
  decide +kernel

def row958 : Cert := (.advance 13 [] (.choose row959 (.advance 31 [3] (.choose row996 (.advance 43 [] (.choose row1011 (.advance 127 [3, 5] (.choose row1013 (.advance 177 [3, 5] .tail)))))))))
theorem ok958 : check row958 [7, 11] 384 231 12 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok959
  apply advance_checked (by decide +kernel)
  apply choose_checked ok996
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1011
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1013
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1019 : Cert := (.advance 255 [3, 5, 11] .tail)
theorem ok1019 : check row1019 [23, 61, 103, 127] 283971158016 155318417709 128 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1018 : Cert := (.advance 127 [11] (.choose row1019 (.advance 207 [3, 5] .tail)))
theorem ok1018 : check row1018 [23, 61, 103] 2218524672 1222979667 104 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1019
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1020 : Cert := (.advance 255 [3, 11] .tail)
theorem ok1020 : check row1020 [13, 23, 61, 127] 2730491904 1507945803 128 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1017 : Cert := (.advance 103 [3, 7] (.choose row1018 (.advance 127 [11] (.choose row1020 (.advance 245 [3] .tail)))))
theorem ok1017 : check row1017 [13, 23, 61] 21331968 11873589 62 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1018
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1020
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1022 : Cert := (.advance 255 [3, 5, 11, 13] .tail)
theorem ok1022 : check row1022 [23, 31, 103, 127] 4580179968 2546203569 128 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1021 : Cert := (.advance 127 [3] (.choose row1022 (.advance 207 [3, 5] .tail)))
theorem ok1021 : check row1021 [23, 31, 103] 35782656 20048847 104 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1022
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1023 : Cert := (.advance 255 [3, 11, 13] .tail)
theorem ok1023 : check row1023 [13, 23, 31, 127] 44040192 24720423 128 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1016 : Cert := (.advance 61 [3] (.choose row1017 (.advance 103 [3, 7] (.choose row1021 (.advance 127 [3] (.choose row1023 (.advance 249 [3, 13] .tail)))))))
theorem ok1016 : check row1016 [13, 23, 31] 344064 194649 32 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1017
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1021
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1023
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1025 : Cert := (.advance 255 [3, 5, 11] .tail)
theorem ok1025 : check row1025 [23, 103, 127] 143130624 82135599 128 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1024 : Cert := (.advance 127 [] (.choose row1025 (.advance 207 [3, 5] .tail)))
theorem ok1024 : check row1024 [23, 103] 1118208 646737 104 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1025
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1026 : Cert := (.advance 255 [3, 11] .tail)
theorem ok1026 : check row1026 [13, 23, 127] 1376256 797433 128 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1015 : Cert := (.advance 31 [5] (.choose row1016 (.advance 103 [3, 7] (.choose row1024 (.advance 127 [] (.choose row1026 (.advance 185 [3] .tail)))))))
theorem ok1015 : check row1015 [13, 23] 10752 6279 24 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1016
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1024
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1026
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1031 : Cert := (.advance 255 [3, 5, 11] .tail)
theorem ok1031 : check row1031 [47, 61, 103, 127] 567942316032 317389810101 128 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1030 : Cert := (.advance 127 [11] (.choose row1031 (.advance 207 [5, 11] .tail)))
theorem ok1030 : check row1030 [47, 61, 103] 4437049344 2499132363 104 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1031
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1032 : Cert := (.advance 255 [3, 11] .tail)
theorem ok1032 : check row1032 [13, 47, 61, 127] 5460983808 3081454467 128 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1029 : Cert := (.advance 103 [3] (.choose row1030 (.advance 127 [11] (.choose row1032 (.advance 245 [3, 11] .tail)))))
theorem ok1029 : check row1029 [13, 47, 61] 42663936 24263421 62 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1030
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1032
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1034 : Cert := (.advance 255 [5, 11, 13] .tail)
theorem ok1034 : check row1034 [31, 47, 103, 127] 9160359936 5203111641 128 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1033 : Cert := (.advance 127 [3] (.choose row1034 (.advance 207 [5, 11] .tail)))
theorem ok1033 : check row1033 [31, 47, 103] 71565312 40969383 104 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1034
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1035 : Cert := (.advance 255 [3, 11, 13] .tail)
theorem ok1035 : check row1035 [13, 31, 47, 127] 88080384 50515647 128 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1028 : Cert := (.advance 61 [3] (.choose row1029 (.advance 103 [3] (.choose row1033 (.advance 127 [3] (.choose row1035 (.advance 189 [11] .tail)))))))
theorem ok1028 : check row1028 [13, 31, 47] 688128 397761 48 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1029
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1033
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1035
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1039 : Cert := .tail
theorem ok1039 : check row1039 [61, 103, 127, 191] 2271769264128 1289818164453 192 = true := by
  decide +kernel

def row1038 : Cert := (.advance 191 [] (.choose row1039 (.advance 255 [3, 5, 11] .tail)))
theorem ok1038 : check row1038 [3, 61, 103, 127] 11832131584 6752974683 128 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1039
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1040 : Cert := .tail
theorem ok1040 : check row1040 [61, 103, 191] 17748197376 10156048539 192 = true := by
  decide +kernel

def row1037 : Cert := (.advance 127 [11] (.choose row1038 (.advance 191 [] (.choose row1040 (.advance 207 [5] .tail)))))
theorem ok1037 : check row1037 [3, 61, 103] 92438528 53173029 104 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1038
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1040
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1042 : Cert := .tail
theorem ok1042 : check row1042 [13, 61, 127, 191] 21843935232 12522506451 192 = true := by
  decide +kernel

def row1041 : Cert := (.advance 191 [5] (.choose row1042 (.advance 255 [3, 11] .tail)))
theorem ok1041 : check row1041 [3, 13, 61, 127] 113770496 65562861 128 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1042
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1043 : Cert := .tail
theorem ok1043 : check row1043 [13, 61, 191] 170655744 98602413 192 = true := by
  decide +kernel

def row1036 : Cert := (.advance 103 [3, 5, 7] (.choose row1037 (.advance 127 [11] (.choose row1041 (.advance 191 [5] (.choose row1043 (.advance 245 [3] .tail)))))))
theorem ok1036 : check row1036 [3, 13, 61] 888832 516243 62 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1037
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1041
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1043
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1046 : Cert := .tail
theorem ok1046 : check row1046 [31, 103, 127, 191] 36641439744 21144560073 192 = true := by
  decide +kernel

def row1045 : Cert := (.advance 191 [5] (.choose row1046 (.advance 255 [5, 11, 13] .tail)))
theorem ok1045 : check row1045 [3, 31, 103, 127] 190840832 110704503 128 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1046
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1047 : Cert := .tail
theorem ok1047 : check row1047 [31, 103, 191] 286261248 166492599 192 = true := by
  decide +kernel

def row1044 : Cert := (.advance 127 [3] (.choose row1045 (.advance 191 [5] (.choose row1047 (.advance 207 [5] .tail)))))
theorem ok1044 : check row1044 [3, 31, 103] 1490944 871689 104 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1045
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1047
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1027 : Cert := (.advance 47 [] (.choose row1028 (.advance 61 [3] (.choose row1036 (.advance 103 [3, 5, 7] (.choose row1044 (.advance 125 [3] .tail)))))))
theorem ok1027 : check row1027 [3, 13, 31] 14336 8463 32 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1028
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1036
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1044
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1050 : Cert := .tail
theorem ok1050 : check row1050 [47, 103, 127] 286261248 167842311 128 = true := by
  decide +kernel

def row1049 : Cert := (.advance 127 [] (.choose row1050 (.advance 207 [5, 11] .tail)))
theorem ok1049 : check row1049 [47, 103] 2236416 1321593 104 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1050
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1051 : Cert := .tail
theorem ok1051 : check row1051 [13, 47, 127] 2752512 1629537 128 = true := by
  decide +kernel

def row1048 : Cert := (.advance 103 [3] (.choose row1049 (.advance 127 [] (.choose row1051 (.advance 189 [11] .tail)))))
theorem ok1048 : check row1048 [13, 47] 21504 12831 48 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1049
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1051
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1052 : Cert := .tail
theorem ok1052 : check row1052 [3, 103] 46592 28119 104 = true := by
  decide +kernel

def row1014 : Cert := (.advance 23 [3] (.choose row1015 (.advance 31 [5] (.choose row1027 (.advance 47 [] (.choose row1048 (.advance 103 [3, 5, 7] (.choose row1052 (.advance 105 [] .tail)))))))))
theorem ok1014 : check row1014 [3, 13] 448 273 14 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1015
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1027
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1048
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1052
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1055 : Cert := (.advance 123 [3, 7, 11] .tail)
theorem ok1055 : check row1055 [7, 23, 61] 1523712 913353 62 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1054 : Cert := (.advance 61 [3, 5] (.choose row1055 (.advance 125 [3, 7] .tail)))
theorem ok1054 : check row1054 [7, 23, 31] 24576 14973 32 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1055
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1053 : Cert := (.advance 31 [3] (.choose row1054 (.advance 93 [3, 5, 7] .tail)))
theorem ok1053 : check row1053 [7, 23] 768 483 24 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1054
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1058 : Cert := (.advance 123 [3, 11] .tail)
theorem ok1058 : check row1058 [41, 61] 2666496 1628151 62 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1059 : Cert := .tail
theorem ok1059 : check row1059 [31, 41, 127] 5505024 3389757 128 = true := by
  decide +kernel

def row1060 : Cert := .tail
theorem ok1060 : check row1060 [31, 163] 7053312 4350633 164 = true := by
  decide +kernel

def row1057 : Cert := (.advance 61 [] (.choose row1058 (.advance 127 [3] (.choose row1059 (.advance 163 [] (.choose row1060 (.advance 165 [] .tail)))))))
theorem ok1057 : check row1057 [31, 41] 43008 26691 42 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1058
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1059
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1060
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1062 : Cert := (.advance 123 [3, 11] .tail)
theorem ok1062 : check row1062 [7, 47, 61] 3047424 1866417 62 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1061 : Cert := (.advance 61 [5] (.choose row1062 (.advance 95 [3] .tail)))
theorem ok1061 : check row1061 [7, 31, 47] 49152 30597 48 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1062
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1065 : Cert := .tail
theorem ok1065 : check row1065 [61, 83, 127] 682622976 418593651 128 = true := by
  decide +kernel

def row1064 : Cert := (.advance 127 [11] (.choose row1065 (.advance 167 [3] .tail)))
theorem ok1064 : check row1064 [61, 83] 5332992 3296013 84 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1065
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1063 : Cert := (.advance 83 [3] (.choose row1064 (.advance 123 [3, 5, 11] .tail)))
theorem ok1063 : check row1063 [3, 7, 61] 63488 39711 62 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1064
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1066 : Cert := .tail
theorem ok1066 : check row1066 [31, 83] 86016 54033 84 = true := by
  decide +kernel

def row1056 : Cert := (.advance 41 [] (.choose row1057 (.advance 47 [] (.choose row1061 (.advance 61 [5] (.choose row1063 (.advance 83 [3] (.choose row1066 (.advance 125 [3, 5] .tail)))))))))
theorem ok1056 : check row1056 [3, 7, 31] 1024 651 32 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1057
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1061
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1063
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1066
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1067 : Cert := (.advance 83 [3] .tail)
theorem ok1067 : check row1067 [41] 1344 861 42 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1068 : Cert := (.advance 95 [3, 5] .tail)
theorem ok1068 : check row1068 [7, 47] 1536 987 48 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1069 : Cert := .tail
theorem ok1069 : check row1069 [83] 2688 1743 84 = true := by
  decide +kernel

def row957 : Cert := (.advance 11 [] (.choose row958 (.advance 13 [] (.choose row1014 (.advance 23 [3] (.choose row1053 (.advance 31 [3] (.choose row1056 (.advance 41 [] (.choose row1067 (.advance 47 [] (.choose row1068 (.advance 83 [3, 5] (.choose row1069 (.advance 113 [3, 5] .tail)))))))))))))))
theorem ok957 : check row957 [3, 7] 32 21 8 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok958
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1014
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1053
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1056
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1067
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1068
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1069
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1073 : Cert := (.advance 123 [3, 5, 11] .tail)
theorem ok1073 : check row1073 [43, 61] 4190208 2683329 62 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1072 : Cert := (.advance 61 [] (.choose row1073 (.advance 87 [3, 5] .tail)))
theorem ok1072 : check row1072 [31, 43] 67584 43989 44 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1073
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1074 : Cert := (.advance 123 [3, 11] .tail)
theorem ok1074 : check row1074 [11, 61] 95232 62403 62 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1071 : Cert := (.advance 43 [] (.choose row1072 (.advance 61 [] (.choose row1074 (.advance 125 [3] .tail)))))
theorem ok1071 : check row1071 [11, 31] 1536 1023 32 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1072
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1074
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1075 : Cert := (.advance 87 [3, 5] .tail)
theorem ok1075 : check row1075 [43] 2112 1419 44 = true := by
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1070 : Cert := (.advance 31 [3] (.choose row1071 (.advance 43 [] (.choose row1075 (.advance 89 [3] .tail)))))
theorem ok1070 : check row1070 [11] 48 33 12 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1071
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1075
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1078 : Cert := .tail
theorem ok1078 : check row1078 [23, 61] 190464 130479 62 = true := by
  decide +kernel

def row1077 : Cert := (.advance 61 [3] (.choose row1078 (.advance 63 [] .tail)))
theorem ok1077 : check row1077 [23, 31] 3072 2139 32 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1078
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1076 : Cert := (.advance 31 [] (.choose row1077 (.advance 93 [3, 7] .tail)))
theorem ok1076 : check row1076 [23] 96 69 24 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1077
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1081 : Cert := .tail
theorem ok1081 : check row1081 [47, 61] 380928 266631 62 = true := by
  decide +kernel

def row1080 : Cert := (.advance 61 [] (.choose row1081 (.advance 95 [3] .tail)))
theorem ok1080 : check row1080 [31, 47] 6144 4371 48 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1081
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1082 : Cert := .tail
theorem ok1082 : check row1082 [3, 61] 7936 5673 62 = true := by
  decide +kernel

def row1079 : Cert := (.advance 47 [] (.choose row1080 (.advance 61 [] (.choose row1082 (.advance 63 [] .tail)))))
theorem ok1079 : check row1079 [3, 31] 128 93 32 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1080
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1082
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1083 : Cert := .tail
theorem ok1083 : check row1083 [47] 192 141 48 = true := by
  decide +kernel

def row1 : Cert := (.advance 5 [] (.choose row2 (.advance 7 [] (.choose row957 (.advance 11 [] (.choose row1070 (.advance 23 [3] (.choose row1076 (.advance 31 [] (.choose row1079 (.advance 47 [] (.choose row1083 (.advance 65 [3] .tail)))))))))))))
theorem ok1 : check row1 [3] 4 3 4 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok2
  apply advance_checked (by decide +kernel)
  apply choose_checked ok957
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1070
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1076
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1079
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1083
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1087 : Cert := .tail
theorem ok1087 : check row1087 [13, 61] 222208 172081 62 = true := by
  decide +kernel

def row1086 : Cert := (.advance 61 [3] (.choose row1087 (.advance 63 [] .tail)))
theorem ok1086 : check row1086 [13, 31] 3584 2821 32 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1087
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1085 : Cert := (.advance 31 [3, 5] (.choose row1086 (.advance 53 [3] .tail)))
theorem ok1085 : check row1085 [13] 112 91 14 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1086
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1089 : Cert := .tail
theorem ok1089 : check row1089 [7, 61] 15872 13237 62 = true := by
  decide +kernel

def row1088 : Cert := (.advance 61 [5] (.choose row1089 (.advance 63 [] .tail)))
theorem ok1088 : check row1088 [7, 31] 256 217 32 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1089
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1084 : Cert := (.advance 13 [] (.choose row1085 (.advance 31 [3] (.choose row1088 (.advance 57 [5] .tail)))))
theorem ok1084 : check row1084 [7] 8 7 8 = true := by
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1085
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1088
  apply advance_checked (by decide +kernel)
  decide +kernel

def row1090 : Cert := .tail
theorem ok1090 : check row1090 [31] 32 31 32 = true := by
  decide +kernel

def row0 : Cert := (.choose row1 (.advance 7 [] (.choose row1084 (.advance 31 [3] (.choose row1090 (.advance 33 [] .tail))))))
theorem ok0 : check row0 [] 1 1 3 = true := by
  apply choose_checked ok1
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1084
  apply advance_checked (by decide +kernel)
  apply choose_checked ok1090
  apply advance_checked (by decide +kernel)
  decide +kernel

theorem verified : check row0 [] 1 1 3 = true := ok0
end Phantom167

-- The finite checker and the tail estimate specialize to this exact reduction hypothesis.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R49_H2_R1.H3 :=
  OMA.W95.SimplePart.no_exceptional167
    (fun C => OMA.W95.SimplePart.remainder_bound C)
    Phantom167.row0 Phantom167.ok0
