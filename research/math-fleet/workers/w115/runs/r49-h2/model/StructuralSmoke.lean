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
The exceptional prime 65537 in Erdős Problem 1052. This file formalizes a case
of Mason Hargrave's Theorem 5.7 (Zenodo 24713536). The prime-prefix search uses
his successor factorization. A geometric bound for all unvisited primes,
explicit proper divisors, and the Lean kernel certify the finite exclusions.
-/

-- Product formula and simple-prime closure lemmas adapted from @adammcarter,
-- in canonical reductions Erdos1052.erdos_1052.R1.H2.R1.H1.R1 and
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1 (Apache-2.0).
namespace OMA.W115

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

/-- Algebraic input for the finite search in the exceptional v₂(a) = 4 case. -/
structure SimplePart (z : ℕ) where
  a : ℕ
  e : ℕ
  primes : Finset ℕ
  exceptional_prime : z.Prime
  exponent_ge : 2 ≤ e
  valuation : padicValNat 2 a = 4
  a_ge : 2 ^ 4 ≤ a
  elementary : ∀ p ∈ primes, p.Prime ∧ p ≠ 2
  disjoint : z ∉ primes
  balance :
    (2 ^ a + 1) * (1 + z ^ e) * ∏ p ∈ primes, (p + 1) =
      2 ^ (a + 1) * z ^ e * ∏ p ∈ primes, p

theorem exists_simplePart {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (ht : padicValNat 2 (padicValNat 2 n) = 4) :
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
  have ha : 2 ^ 4 ∣ padicValNat 2 n := by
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

end OMA.W115
namespace OMA.W115.SimplePart

/-- Unconsumed ordinary prime divisors available after the prefix. -/
def roots (P : Finset ℕ) : Finset ℕ := P.filter fun q => ∀ s ∈ P, ¬ q ∣ s+1

/-- Odd prime factors of a successor, after removing the exceptional prime. -/
def children (z p : ℕ) : Finset ℕ := ((p+1).primeFactors.erase 2).erase z

theorem child_spec {z p q : ℕ} (C : OMA.W115.SimplePart z) (hp : p ∈ C.primes)
    (hq : q ∈ children z p) :
    q ∈ C.primes ∧ q < p ∧ q ∣ p+1 ∧ (p+1).factorization q = 1 ∧
      ∀ s ∈ C.primes, s < p → ¬q ∣ s+1 := by
  obtain ⟨hqz, hq0⟩ := Finset.mem_erase.mp hq
  obtain ⟨hq2,hq'⟩ := Finset.mem_erase.mp hq0
  have prime := Nat.prime_of_mem_primeFactors hq'
  have dvd := Nat.dvd_of_mem_primeFactors hq'
  have hs := C.close_next prime hq2 hqz hp dvd
  have hpp := C.elementary p hp
  have h1 := OMA.W115.two_mul_le prime hq2 hpp.1 hpp.2 dvd
  have h2 := prime.two_le
  refine ⟨hs, by omega, dvd, ?_, ?_⟩
  · have hpos := prime.factorization_pos_of_dvd (by omega : p+1 ≠ 0) dvd
    have hn : ¬ 2 ≤ (p+1).factorization q := by
      intro h
      have sq := (prime.pow_dvd_iff_le_factorization (by omega : p+1 ≠ 0)).mpr h
      have rules := OMA.W115.facts C.elementary C.prime_in_kernel C.balance
      exact rules.2.2.2.2.2.1 q prime hq2 (by simpa using hqz) p hp (by simpa [pow_two] using sq)
    omega
  · intro s hs' hsp hd
    exact (ne_of_lt hsp) (C.unique_parent prime hq2 hqz hs' hp hd dvd)

theorem children_eq_roots {z p : ℕ} (C : OMA.W115.SimplePart z) (hp : p ∈ C.primes)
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

theorem factor_children {z p : ℕ} (C : OMA.W115.SimplePart z) (hz2 : z ≠ 2) (hp : p ∈ C.primes) :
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
      n = ∏ q ∈ n.primeFactors, f q := (OMA.W115.prod_primeFactors_pow_self hn).symm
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

end OMA.W115.SimplePart
namespace OMA.W115.SimplePart

theorem roots_insert {z p : ℕ} (C : OMA.W115.SimplePart z) (hp : p ∈ C.primes)
    (P : Finset ℕ) (hP : ∀ q, q ∈ P ↔ q ∈ C.primes ∧ q < p) :
    roots (insert p P) = insert p (roots P \ children z p) := by
  have hp_prime := C.elementary p hp
  have hpnew : p ∈ roots (insert p P) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_insert_self p P, ?_⟩
    intro s hs hd
    rcases Finset.mem_insert.mp hs with rfl | hs
    · have := OMA.W115.two_mul_le hp_prime.1 hp_prime.2 hp_prime.1 hp_prime.2 hd
      have := hp_prime.1.two_le
      omega
    · obtain ⟨hs', hsp⟩ := (hP s).mp hs
      have hps := C.elementary s hs'
      have := OMA.W115.two_mul_le hp_prime.1 hp_prime.2 hps.1 hps.2 hd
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

end OMA.W115.SimplePart

open Finset


namespace Phantom65537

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

end Phantom65537

open Finset

namespace Phantom65537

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

end Phantom65537

open Finset

namespace Phantom65537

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
  calc
    _ = (1/z^2) * (∑ x ∈ s, R^(B x)*T^(J x)) := by rw [mul_sum]; exact sum_congr rfl heq
    _ ≤ (1/z^2)*(2*(z/(z-1))) := mul_le_mul_of_nonneg_left hbound (one_div_nonneg.mpr (sq_nonneg _))
    _ = _ := by field_simp [hzpos.ne', (show 0 < z-1 by linarith).ne']

theorem phantom_high_weights_at_cutoff {z M : ℚ} (hz : 2 ≤ z)
    (hm : 0 < M) (hmz : 2*M ≤ z^2) :
    2/(z*(z-1)) ≤ 4/M := by
  have ha : 0 < z*(z-1) := by apply mul_pos <;> linarith
  apply (div_le_div_iff₀ ha hm).mpr
  nlinarith [sq_nonneg (z-1)]

end Phantom65537

namespace Phantom65537

/-- Bound the first J possible powers of z, using one dyadic row per exponent. -/
theorem low_rows (b j : ℕ → ℕ) {M z : ℚ} (hM : 0 < M) (hz : 0 < z)
    (J : ℕ) (F : Finset ℕ)
    (above : ∀ x ∈ F, M ≤ (x : ℚ) + 1)
    (shape : ∀ x ∈ F, (x : ℚ) + 1 = (2 : ℚ) ^ (b x) * z ^ (j x))
    (low : ∀ x ∈ F, j x < J) :
    ∑ x ∈ F, 2 / ((x : ℚ) + 1) ≤ (J : ℚ) * (4 / M) := by
  classical
  induction J generalizing F with
  | zero =>
    have ee : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => by
      have := low x hx
      omega)
    simp [ee]
  | succ J ih =>
    let A := F.filter (fun x => j x = J)
    let B := F.filter (fun x => j x ≠ J)
    have fa (x : ℕ) (hx : x ∈ A) := (mem_filter.mp hx).1
    have fb (x : ℕ) (hx : x ∈ B) := (mem_filter.mp hx).1
    have hA : ∑ x ∈ A, 2 / ((x : ℚ) + 1) ≤ 4 / M := by
      apply dyadic_row A b hM (c := z ^ J) (pow_pos hz J)
      · exact fun x hx => above x (fa x hx)
      · intro x hx
        rw [shape x (fa x hx), (show j x = J from (mem_filter.mp hx).2), mul_comm]
    have hB : ∑ x ∈ B, 2 / ((x : ℚ) + 1) ≤ (J : ℚ) * (4 / M) := by
      apply ih B (fun x hx => above x (fb x hx)) (fun x hx => shape x (fb x hx))
      intro x hx
      have hs := low x (fb x hx)
      have hd : j x ≠ J := (mem_filter.mp hx).2
      omega
    have part : (∑ x ∈ A, 2 / ((x : ℚ) + 1)) +
        ∑ x ∈ B, 2 / ((x : ℚ) + 1) = ∑ x ∈ F, 2 / ((x : ℚ) + 1) :=
      sum_filter_add_sum_filter_not ..
    rw [←part, Nat.cast_succ]
    linarith only [hA,hB]

/-- Shift the geometric rectangle for high z-adic exponents to any threshold. -/
theorem high_rows (b j : ℕ → ℕ) {M z : ℚ} (hm : 0 < M) (hz : 2 ≤ z)
    (t : ℕ) (F : Finset ℕ) (hmz : 2 * M ≤ z ^ (t + 2))
    (shape : ∀ x ∈ F, (x : ℚ) + 1 = (2 : ℚ) ^ (b x) * z ^ (j x))
    (hb : ∀ x ∈ F, 1 ≤ b x) (hj : ∀ x ∈ F, t + 2 ≤ j x) :
    ∑ x ∈ F, 2 / ((x : ℚ) + 1) ≤ 4 / M := by
  classical
  have hz0 : 0 < z := by linarith
  have hp : 0 < z ^ t := pow_pos hz0 _
  have hpos : 0 < z * (z - 1) := mul_pos hz0 (by linarith)
  let k := fun x => j x - t
  have hk : ∀ x ∈ F, 2 ≤ k x := by
    intro x hx
    dsimp only [k]
    have := hj x hx
    omega
  have addk (x : ℕ) (hx : x ∈ F) : k x + t = j x := by
    dsimp only [k]
    have := hj x hx
    omega
  have inj : Set.InjOn (fun x => (b x, k x)) (F : Set ℕ) := by
    intro x hx y hy hxy
    have eb : b x = b y := congrArg Prod.fst hxy
    have ek : k x = k y := congrArg Prod.snd hxy
    have ej : j x = j y := by rw [←addk x hx, ←addk y hy, ek]
    have heq : (x : ℚ) + 1 = (y : ℚ) + 1 := by
      rw [shape x hx, shape y hy, eb, ej]
    exact_mod_cast (add_right_cancel heq : (x : ℚ) = y)
  have scale (x : ℕ) (hx : x ∈ F) :
      (2 / ((x : ℚ) + 1)) * z ^ t = 2 / ((2 : ℚ) ^ (b x) * z ^ (k x)) := by
    rw [shape x hx, ←addk x hx, pow_add]
    have h2 : (2 : ℚ) ^ (b x) ≠ 0 := by positivity
    have hk0 : z ^ (k x) ≠ 0 := (pow_pos hz0 _).ne'
    field_simp [h2,hk0,hp.ne']
  have hsum : (∑ x ∈ F, 2 / ((x : ℚ) + 1)) * z ^ t ≤ 2 / (z * (z - 1)) := by
    rw [sum_mul]
    calc
      _ = ∑ x ∈ F, 2 / ((2 : ℚ) ^ (b x) * z ^ (k x)) := sum_congr rfl scale
      _ ≤ _ := phantom_high_weights F b k inj hb hk z hz
  calc
    _ ≤ (2 / (z * (z - 1))) / z ^ t := (le_div_iff₀ hp).2 hsum
    _ ≤ 4 / M := by
      rw [div_div]
      apply (div_le_div_iff₀ (mul_pos hpos hp) hm).mpr
      have base : z ^ 2 ≤ 4 * (z * (z - 1)) := by nlinarith [sq_nonneg (z - 2)]
      calc
        2 * M ≤ z ^ (t + 2) := hmz
        _ = z ^ 2 * z ^ t := by rw [pow_add]; ring
        _ ≤ (4 * (z * (z - 1))) * z ^ t := mul_le_mul_of_nonneg_right base hp.le
        _ = _ := by ring

/-- Any cutoff up to z^(t+2)/2 is available to the prefix verifier. -/
theorem phantom_rows (F : Finset ℕ) (b j : ℕ → ℕ) {M z : ℚ}
    (hm : 0 < M) (hz : 2 ≤ z) (t : ℕ) (hmz : 2 * M ≤ z ^ (t + 2))
    (above : ∀ x ∈ F, M ≤ (x : ℚ) + 1)
    (shape : ∀ x ∈ F, (x : ℚ) + 1 = (2 : ℚ) ^ (b x) * z ^ (j x))
    (hb : ∀ x ∈ F, 1 ≤ b x) :
    ∑ x ∈ F, 2 / ((x : ℚ) + 1) ≤ (4 * (t : ℚ) + 12) / M := by
  classical
  let A := F.filter (fun x => j x < t + 2)
  let B := F.filter (fun x => ¬j x < t + 2)
  have fa (x : ℕ) (hx : x ∈ A) := (mem_filter.mp hx).1
  have fb (x : ℕ) (hx : x ∈ B) := (mem_filter.mp hx).1
  have a := low_rows b j hm (by linarith : 0 < z) (t + 2) A
    (fun x hx => above x (fa x hx)) (fun x hx => shape x (fa x hx))
    (fun _ hx => (mem_filter.mp hx).2)
  have bnd := high_rows b j hm hz t B hmz (fun x hx => shape x (fb x hx))
    (fun x hx => hb x (fb x hx)) (fun _ hx => le_of_not_gt (mem_filter.mp hx).2)
  have part : (∑ x ∈ A, 2 / ((x : ℚ) + 1)) +
        ∑ x ∈ B, 2 / ((x : ℚ) + 1) = ∑ x ∈ F, 2 / ((x : ℚ) + 1) :=
    sum_filter_add_sum_filter_not ..
  rw [←part]
  calc
    _ ≤ ((t + 2 : ℕ) : ℚ) * (4 / M) + 4 / M := add_le_add a bnd
    _ = _ := by push_cast; ring

end Phantom65537

namespace W115Phantom

def z : Nat := 65537
structure Window where
  loN : Nat
  loD : Nat
  hiN : Nat
  hiD : Nat
  capTwo : Nat := 0

def badPrefix (w : Window) (n d : Nat) : Bool :=
  decide (2*d ≤ n ∨ w.hiN*d < w.hiD*n ∨ (0 < w.capTwo ∧ 2^(w.capTwo+1) ∣ n))

def rowCount (h : Nat) : Nat := if h ≤ z^2 then 2 else if h ≤ z^3 then 3 else 8

inductive Cert where
  | abundantPrefix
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

/-- A prime of the form 2^b*d−1 below h has 2*d≤h.
Discard larger subset products before doing any interval arithmetic. -/
def boundedProducts (h : Nat) : List Nat → List Nat
  | [] => [1]
  | r :: rs =>
    let ds := boundedProducts h rs
    ds ++ (ds.filter (fun d => decide (2*r*d ≤ h))).map (r * ·)

def valueGap (v l h : Nat) (ws : List Nat) : Bool :=
  decide (h < 2*v) || candLoop v l h ws (Nat.log2 (h/v)+1)

def gap (roots : List Nat) (l h : Nat) (ws : List Nat) : Bool :=
  decide (l ≤ h ∧ h ≤ z ^ (rowCount h)) &&
    (boundedProducts h roots).all fun d =>
      (List.range (rowCount h)).all fun j =>
        valueGap (z^j*d) l h ws

def tailOK (w : Window) (roots : List Nat) (num den l : Nat) : Bool :=
  let M := l-1
  (List.range 7).any fun t =>
    let k := 2 * roots.length + (4*t+12)
    decide (k < M ∧ 2*M ≤ z^(t+2) ∧ num*M*w.loD < den*(M-k)*w.loN)

def takeRoots (roots : List Nat) (x : Nat) : List Nat :=
  roots.filter (fun r => decide ((x+1) % r ≠ 0)) ++ [x]

end W115Phantom

namespace W115Phantom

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

theorem boundedProducts_complete {h d : Nat} (rs : List Nat)
    (hd : d ∈ subproducts rs) (bound : 2*d ≤ h) (dp : 0 < d) : d ∈ boundedProducts h rs := by
  induction rs generalizing d with
  | nil => simpa only [subproducts, boundedProducts] using hd
  | cons r rs ih =>
    simp only [subproducts, List.mem_append, List.mem_map] at hd
    simp only [boundedProducts, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
    rcases hd with a | ⟨s,hs,rfl⟩
    · exact Or.inl (ih a bound dp)
    · have rp : 0 < r := Nat.pos_of_mul_pos_right dp
      have sp : 0 < s := Nat.pos_of_mul_pos_left dp
      have sb : 2*s ≤ h := le_trans (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left s rp)) bound
      exact Or.inr ⟨s,⟨ih hs sb sp, by simpa only [Nat.mul_assoc] using bound⟩,rfl⟩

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
  have hj : j < rowCount h := by
    by_contra! tooLarge
    have hz2 : z^(rowCount h) ≤ z^j := Nat.pow_le_pow_right (by decide : 0 < z) tooLarge
    have hright : 2^b*z^j ≤ 2^b*z^j*d := Nat.le_mul_of_pos_right _ hdpos
    have htwo : 2*z^j ≤ 2^b*z^j := Nat.mul_le_mul_right _ hb2
    have hzpos : 0 < z^j := Nat.pow_pos (by decide : 0 < z)
    omega
  have hvpos : 0 < z^j*d := Nat.mul_pos (Nat.pow_pos (by decide : 0 < z)) hdpos
  have hyEq : 2^b * (z^j*d) = y+1 := by simpa [Nat.mul_assoc] using eqn.symm
  have hbd : 2^b ≤ h / (z^j*d) := (Nat.le_div_iff_mul_le hvpos).mpr (by omega)
  have hlog : b ≤ (h / (z^j*d)).log2 := by
    have hpos : 0 < h / (z^j*d) := lt_of_lt_of_le (Nat.two_pow_pos _) hbd
    exact (Nat.le_log2 hpos.ne').mpr hbd
  have limv : 2*(z^j*d) ≤ h := by
    calc
      _ ≤ 2^b*(z^j*d) := Nat.mul_le_mul_right _ hb2
      _ ≤ h := by omega
  have limd : 2*d ≤ h := le_trans
    (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left d (Nat.pow_pos (by decide : 0 < z)))) limv
  have vok := ok.2 d (boundedProducts_complete roots hd limd hdpos) j (List.mem_range.mpr hj)
  have hloop : candLoop (z^j*d) l h ws (Nat.log2 (h/(z^j*d))+1) = true := by
    simpa [valueGap, Nat.not_lt.mpr limv] using vok
  have htest := candLoop_sound hvpos _ hloop b hb
    (Nat.le_succ_of_le hlog) (show l ≤ 2^b*(z^j*d)-1 by omega)
  rw [hyEq, Nat.add_sub_cancel] at htest
  rw [candTest_no_prime hp hl hh hy] at htest
  contradiction

/-- The four interfaces link the verified decision tree to a mathematical
model of one possible solution. The gap branch only requires the usual
next-prime factorization, without any primality oracle. -/
structure Model (w : Window) (Inv : List Nat → Nat → Nat → Nat → Prop) : Prop where
  abundantPrefix : ∀ {rs n d l}, Inv rs n d l → badPrefix w n d = true → False
  tail : ∀ {rs n d l}, Inv rs n d l → tailOK w rs n d l = true → False
  step : ∀ {rs n d l}, Inv rs n d l →
    Inv (takeRoots rs l) (n*(l+1)) (d*l) (l+1) ∨ Inv rs n d (l+1)
  next : ∀ {rs n d l h}, Inv rs n d l → l ≤ h →
    Inv rs n d h ∨ ∃ y b j d0, y.Prime ∧ y ≠ z ∧ l ≤ y ∧ y < h ∧
      d0 ∈ subproducts rs ∧ 0 < d0 ∧ 0 < b ∧ y+1 = 2^b*z^j*d0 ∧
        Inv (takeRoots rs y) (n*(y+1)) (d*y) (y+1)
  advance : ∀ {rs n d l h}, Inv rs n d l → l ≤ h →
    Inv rs n d h ∨ ∃ y b j d0, y.Prime ∧ y ≠ z ∧ l ≤ y ∧ y < h ∧
      d0 ∈ subproducts rs ∧ 0 < d0 ∧ 0 < b ∧ y+1 = 2^b*z^j*d0

end W115Phantom

open Finset
namespace OMA.W115.SimplePart

def primesBelow (C : OMA.W115.SimplePart 65537) (l : ℕ) : Finset ℕ :=
  C.primes.filter (· < l)

structure State (C : OMA.W115.SimplePart 65537) (rs : List ℕ) (n d l : ℕ) : Prop where
  nodup : rs.Nodup
  rootset : rs.toFinset = roots (primesBelow C l)
  num : n = ∏ p ∈ primesBelow C l, (p+1)
  den : d = ∏ p ∈ primesBelow C l, p
end OMA.W115.SimplePart

namespace OMA.W115.SimplePart

theorem state_start (C : OMA.W115.SimplePart 65537) : State C [] 1 1 3 := by
  have he : primesBelow C 3 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hs, hl⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpp,hne⟩ := C.elementary p hs
    have := hpp.two_le
    omega
  constructor <;> simp [he,roots]

structure Fits (C : OMA.W115.SimplePart 65537) (w : W115Phantom.Window) : Prop where
  lower : w.loN * (∏ p ∈ C.primes, p) ≤ w.loD * (∏ p ∈ C.primes, (p+1))
  upper : w.hiD * (∏ p ∈ C.primes, (p+1)) ≤ w.hiN * (∏ p ∈ C.primes, p)
  belowTwo : (∏ p ∈ C.primes, (p+1)) < 2 * (∏ p ∈ C.primes, p)
  cap : ∀ P : Finset ℕ, P ⊆ C.primes → 0 < w.capTwo →
    ¬ 2^(w.capTwo+1) ∣ ∏ p ∈ P, (p+1)

theorem state_over {C : OMA.W115.SimplePart 65537} {rs : List ℕ} {n d l : ℕ}
    {w : W115Phantom.Window} (fit : Fits C w)
    (s : State C rs n d l) (bad : W115Phantom.badPrefix w n d = true) : False := by
  have hw := fit.belowTwo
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
  have casesBad : 2*d ≤ n ∨ w.hiN*d < w.hiD*n ∨
      (0 < w.capTwo ∧ 2^(w.capTwo+1) ∣ n) := of_decide_eq_true bad
  rcases casesBad with h | h | ⟨cap,hdvd⟩
  · apply (Nat.not_le_of_lt hw)
    rw [← hd, ← hn]
    calc
      2 * ((∏ q ∈ T, q) * d) = (∏ q ∈ T, q) * (2*d) := by ring
      _ ≤ _ := Nat.mul_le_mul hT h
  · apply (Nat.not_lt_of_ge fit.upper)
    have pos : 0 < ∏ q ∈ T, q :=
      Finset.prod_pos (fun q hq => (C.elementary q (Finset.mem_sdiff.mp hq).1).1.pos)
    rw [← hd, ← hn]
    calc
      w.hiN * ((∏ q ∈ T, q) * d) = (∏ q ∈ T, q) * (w.hiN*d) := by ring
      _ < (∏ q ∈ T, q) * (w.hiD*n) := Nat.mul_lt_mul_of_pos_left h pos
      _ ≤ (∏ q ∈ T, (q+1)) * (w.hiD*n) := Nat.mul_le_mul_right _ hT
      _ = _ := by ring
  · exact fit.cap P hP cap (s.num ▸ hdvd)

theorem prefix_stable {C : OMA.W115.SimplePart 65537} {l h : ℕ}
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

theorem state_stable {C : OMA.W115.SimplePart 65537} {rs n d l h}
    (s : State C rs n d l) (heq : primesBelow C l = primesBelow C h) : State C rs n d h :=
  ⟨s.nodup, heq ▸ s.rootset, heq ▸ s.num, heq ▸ s.den⟩

theorem state_take {C : OMA.W115.SimplePart 65537} {rs n d l}
    (s : State C rs n d l) (hl : l ∈ C.primes) :
    State C (W115Phantom.takeRoots rs l) (n*(l+1)) (d*l) (l+1) := by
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
    simp only [W115Phantom.takeRoots, List.mem_toFinset, List.mem_append, List.mem_filter,
      decide_eq_true_eq, List.mem_singleton, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_filter]
    have hm : q ∈ rs ↔ q ∈ roots (primesBelow C l) := by
      rw [← s.rootset, List.mem_toFinset]
    rw [hm]
    have hdv : (l+1) % q ≠ 0 ↔ ¬q ∣ l+1 := not_congr Nat.dvd_iff_mod_eq_zero.symm
    rw [hdv]
    tauto
  · rw [next, Finset.prod_insert fresh, s.num, Nat.mul_comm]
  · rw [next, Finset.prod_insert fresh, s.den, Nat.mul_comm]

theorem state_step {C : OMA.W115.SimplePart 65537} {rs n d l}
    (s : State C rs n d l) :
    State C (W115Phantom.takeRoots rs l) (n*(l+1)) (d*l) (l+1) ∨ State C rs n d (l+1) := by
  by_cases hl : l ∈ C.primes
  · exact Or.inl (state_take s hl)
  · right
    apply state_stable s
    apply prefix_stable (by omega)
    intro q hq hlo hhi
    exact hl ((show q = l by omega) ▸ hq)

theorem prod_mem_subproducts (rs : List ℕ) (D : Finset ℕ) (hD : D ⊆ rs.toFinset) :
    (∏ q ∈ D, q) ∈ W115Phantom.subproducts rs := by
  induction rs generalizing D with
  | nil =>
    have : D = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun q h => by simpa using hD h)
    simp [this,W115Phantom.subproducts]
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

theorem state_next {C : OMA.W115.SimplePart 65537} {rs n d l h}
    (s : State C rs n d l) (hlh : l ≤ h) :
    State C rs n d h ∨ ∃ y b j d0, y.Prime ∧ y ≠ W115Phantom.z ∧ l ≤ y ∧ y < h ∧
      d0 ∈ W115Phantom.subproducts rs ∧ 0 < d0 ∧ 0 < b ∧ y+1 = 2^b*W115Phantom.z^j*d0 ∧
      State C (W115Phantom.takeRoots rs y) (n*(y+1)) (d*y) (y+1) := by
  classical
  by_cases hp : ∃ y, y ∈ C.primes ∧ l ≤ y ∧ y < h
  · right
    let y := Nat.find hp
    obtain ⟨hy, hlo, hhi⟩ := Nat.find_spec hp
    have same : primesBelow C l = primesBelow C y := by
      apply prefix_stable hlo
      intro q hq lo hi
      exact (Nat.find_min hp hi) ⟨hq,lo,hi.trans hhi⟩
    have children_sub : children 65537 y ⊆ rs.toFinset := by
      rw [s.rootset, same, C.children_eq_roots hy (primesBelow C y) (fun _ => Finset.mem_filter)]
      exact Finset.filter_subset _ _
    obtain ⟨bpos, eqn⟩ := C.factor_children (by decide) hy
    refine ⟨y,_,_,_,(C.elementary y hy).1,fun eq => C.disjoint (Eq.mp (congrArg (fun t : ℕ => t ∈ C.primes) eq) hy),hlo,hhi,
      prod_mem_subproducts rs _ children_sub,?_,bpos,eqn,state_take (state_stable s same) hy⟩
    exact Nat.pos_of_ne_zero <| Finset.prod_ne_zero_iff.mpr fun q hq =>
      (C.elementary q (C.child_spec hy hq).1).1.ne_zero
  · left
    exact state_stable s (prefix_stable hlh (fun q hq lo hi => hp ⟨q,hq,lo,hi⟩))


theorem state_advance {C : OMA.W115.SimplePart 65537} {rs n d l h}
    (s : State C rs n d l) (hlh : l ≤ h) :
    State C rs n d h ∨ ∃ y b j d0, y.Prime ∧ y ≠ W115Phantom.z ∧ l ≤ y ∧ y < h ∧
      d0 ∈ W115Phantom.subproducts rs ∧ 0 < d0 ∧ 0 < b ∧ y+1 = 2^b*W115Phantom.z^j*d0 := by
  rcases state_next s hlh with stop | ⟨y,b,j,d0,hp,hz,lo,hi,mem,pos,bp,shape,_⟩
  · exact Or.inl stop
  · exact Or.inr ⟨y,b,j,d0,hp,hz,lo,hi,mem,pos,bp,shape⟩

end OMA.W115.SimplePart
namespace Phantom65537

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

end Phantom65537

open scoped BigOperators

namespace Phantom65537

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

end Phantom65537
namespace OMA.W115.SimplePart

def internals (z : ℕ) (X : Finset ℕ) : Finset ℕ :=
  X.filter fun x => ((children z x) ∩ X).Nonempty

def bottoms (z : ℕ) (X : Finset ℕ) : Finset ℕ := X \ internals z X

def charged (z : ℕ) (X : Finset ℕ) : Finset ℕ :=
  (bottoms z X).filter fun x => (children z x).Nonempty

private def pick (s : Finset ℕ) : ℕ := if h : s.Nonempty then s.min' h else 0

private theorem pick_mem {s : Finset ℕ} (hs : s.Nonempty) : pick s ∈ s := by
  simpa only [pick, dif_pos hs] using s.min'_mem hs

private theorem child_inj {z : ℕ} (C : OMA.W115.SimplePart z) {S : Finset ℕ}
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

theorem remainder_product {z : ℕ} (C : OMA.W115.SimplePart z) (X : Finset ℕ)
    (sub : X ⊆ C.primes) :
    ∏ x ∈ X, (1+1/(x:ℚ)) ≤ ∏ x ∈ bottoms z X, ((x+1:ℚ)/(x-1:ℚ)) := by
  let f := fun x => pick ((children z x) ∩ X)
  have hi : internals z X ⊆ X := filter_subset _ _
  have choice (x : ℕ) (hx : x ∈ internals z X) : f x ∈ children z x ∩ X :=
    pick_mem (mem_filter.mp hx).2
  apply Phantom65537.forest_ratio_bound X (internals z X) hi f
  · exact fun x hx => (mem_inter.mp (choice x hx)).2
  · exact C.child_inj (hi.trans sub) f (fun x hx => (mem_inter.mp (choice x hx)).1)
  · exact fun x hx => (C.elementary _ (sub hx)).1.one_lt
  · intro x hx
    have a := C.child_spec (sub (hi hx)) (mem_inter.mp (choice x hx)).1
    have q := C.elementary (f x) a.1
    have p := C.elementary x (sub (hi hx))
    exact OMA.W115.two_mul_le q.1 q.2 p.1 p.2 a.2.2.1

/-- Each bottom with a simple child occupies a different root of the prefix. -/
theorem charged_card {z : ℕ} (C : OMA.W115.SimplePart z) (P : Finset ℕ)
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

theorem phantom_shape {z : ℕ} (C : OMA.W115.SimplePart z) (hz : z ≠ 2)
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

end OMA.W115.SimplePart

open Finset

namespace OMA.W115.SimplePart

theorem remainder_of_phantom_bound (C : OMA.W115.SimplePart 65537) (t : ℕ) (P : Finset ℕ)
    (hp : P ⊆ C.primes) (M : ℚ) (hm : 0 < M)
    (above : ∀x ∈ C.primes \ P, M < (x:ℚ))
    (hk : 2*((roots P).card:ℚ)+(4*(t:ℚ)+12) < M)
    (hphantom : ∑ x ∈ bottoms 65537 (C.primes \ P) \ charged 65537 (C.primes \ P),
      2/((x:ℚ)+1) ≤ (4*(t:ℚ)+12)/M) :
    ∏ x ∈ C.primes \ P, (1+1/(x:ℚ)) ≤ M/(M-(2*((roots P).card:ℚ)+(4*(t:ℚ)+12))) := by
  let X := C.primes \ P
  let B := bottoms 65537 X
  let A := charged 65537 X
  let K : ℚ := 2*((roots P).card:ℚ)+(4*(t:ℚ)+12)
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
        Phantom65537.ordinary_loss hm (above x (bx (ab hx)))
      _ = (A.card:ℚ)*(2/M) := by simp
      _ ≤ (roots P).card*(2/M) := mul_le_mul_of_nonneg_right hcard (div_nonneg (by decide) hm.le)
      _ = _ := by ring
  have bound : ∑ x ∈ B, loss x ≤ K/M := by
    have hsplit := sum_sdiff (f := loss) ab
    change ∑ x ∈ B \ A, loss x ≤ (4*(t:ℚ)+12)/M at hphantom
    rw [←hsplit]
    calc
      _ ≤ (4*(t:ℚ)+12)/M + 2*((roots P).card:ℚ)/M := add_le_add hphantom a_sum
      _ = _ := by dsimp [K]; ring
  have hu (x : ℕ) (hx : x ∈ B) : 0 ≤ loss x ∧ loss x ≤ 1 := by
    have hx' := xgt x hx
    have hpos : 0 < (x:ℚ)+1 := by linarith
    exact ⟨div_nonneg (by decide) hpos.le, (div_le_iff₀ hpos).mpr (by linarith)⟩
  have lower : 1-K/M ≤ ∏ x ∈ B, (1-loss x) :=
    (sub_le_sub_left bound 1).trans (Phantom65537.product_losses B loss hu)
  have hsafe : 0 < 1-K/M := sub_pos.mpr ((div_lt_iff₀ hm).mpr (by simpa using hk))
  have convert (x : ℕ) (hx : x ∈ B) : ((x+1:ℚ)/(x-1:ℚ)) = (1-loss x)⁻¹ := by
    have hx' := xgt x hx
    have h1 : (x:ℚ)-1 ≠ 0 := by linarith
    have h2 : (x:ℚ)+1 ≠ 0 := by linarith
    dsimp only [loss]
    have eqn : 1-(2:ℚ)/((x:ℚ)+1) = ((x:ℚ)-1)/((x:ℚ)+1) := by
      field_simp
      ring
    rw [eqn, inv_div]
  calc
    _ ≤ ∏ x ∈ B, ((x+1:ℚ)/(x-1:ℚ)) := C.remainder_product X xs
    _ = (∏ x ∈ B, (1-loss x))⁻¹ := by rw [prod_congr rfl convert, prod_inv_distrib]
    _ ≤ (1-K/M)⁻¹ := inv_anti₀ hsafe lower
    _ = M/(M-K) := by
      have eqn : 1-K/M = (M-K)/M := by rw [sub_div,div_self hm.ne']
      rw [eqn,inv_div]

/-- Uniform bound for every continuation of the current prime prefix. -/
theorem remainder_bound (C : OMA.W115.SimplePart 65537) (t : ℕ) (P : Finset ℕ)
    (hp : P ⊆ C.primes) (M : ℚ) (hm : 0 < M) (hz : 2*M ≤ (65537:ℚ)^(t+2))
    (above : ∀x ∈ C.primes \ P, M < (x:ℚ)) (hk : 2*((roots P).card:ℚ)+(4*(t:ℚ)+12) < M) :
    ∏ x ∈ C.primes \ P, (1+1/(x:ℚ)) ≤ M/(M-(2*((roots P).card:ℚ)+(4*(t:ℚ)+12))) := by
  apply C.remainder_of_phantom_bound t P hp M hm above hk
  let X := C.primes \ P
  let F := bottoms 65537 X \ charged 65537 X
  have fx : F ⊆ X := fun x h => (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have shape (x : ℕ) (hx : x ∈ F) := C.phantom_shape (by decide) (X := X)
    (show X ⊆ C.primes from sdiff_subset) hx
  apply Phantom65537.phantom_rows F
    (fun x => (x+1).factorization 2) (fun x => (x+1).factorization 65537)
    hm (by norm_num : (2:ℚ) ≤ 65537) t hz
  · intro x hx
    have := above x (fx hx)
    linarith
  · intro x hx
    exact_mod_cast (shape x hx).2
  · exact fun x hx => (shape x hx).1

end OMA.W115.SimplePart
namespace OMA.W115.SimplePart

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
theorem state_tail {C : OMA.W115.SimplePart 65537}
    {w : W115Phantom.Window} (fit : Fits C w)
    {rs : List ℕ} {n d l : ℕ} (s : State C rs n d l)
    (ok : W115Phantom.tailOK w rs n d l = true) : False := by
  let P := primesBelow C l
  let X := C.primes \ P
  let M := l - 1
  obtain ⟨t, _, ht⟩ := List.any_eq_true.mp ok
  let k := 2 * rs.length + (4*t+12)
  have ok' : k < M ∧ 2*M ≤ 65537^(t+2) ∧ n*M*w.loD < d*(M-k)*w.loN :=
    of_decide_eq_true ht
  have hroots : (roots P).card = rs.length := by
    rw [← s.rootset]
    exact List.toFinset_card_of_nodup s.nodup
  have kq : 2 * ((roots P).card : ℚ)+(4*(t:ℚ)+12) = (k:ℚ) := by rw [hroots]; norm_cast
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
  have hR := C.remainder_bound t P hP (M:ℚ) (by exact_mod_cast hm)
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
  have hw := fit.lower
  rw [← hden, ← hnum] at hw
  have a := Nat.mul_le_mul_right (M-k) hw
  have b := Nat.mul_le_mul_right (w.loD*n) hdiffNat
  have c := Nat.mul_lt_mul_of_pos_right ok'.2.2 hD
  nlinarith only [a,b,c]

end OMA.W115.SimplePart

namespace OMA.W115.SimplePart

theorem complete_model (C : OMA.W115.SimplePart 65537) {w : W115Phantom.Window}
    (fit : Fits C w) : W115Phantom.Model w (State C) where
  abundantPrefix := state_over fit
  tail := state_tail fit
  step := state_step
  advance := state_advance
  next := state_next

end OMA.W115.SimplePart

set_option maxRecDepth 8000

namespace OMA.W115.Windows

/-- A lower rational cut transfers along the exact unitary-divisor balance. -/
theorem lower_cut {A Z N D l s : ℕ}
    (balance : (A+1)*(Z+1)*N = 2*A*Z*D)
    (h : l*((A+1)*(Z+1)) ≤ s*(2*A*Z)) :
    l*D ≤ s*N := by
  by_contra! bad
  have hp : 0 < (A+1)*(Z+1) := by positivity
  have hmul : l*D*((A+1)*(Z+1)) ≤ s*N*((A+1)*(Z+1)) := calc
    _ = (l*((A+1)*(Z+1)))*D := by ring
    _ ≤ (s*(2*A*Z))*D := Nat.mul_le_mul_right D h
    _ = s*((A+1)*(Z+1)*N) := by rw [balance]; ring
    _ = _ := by ring
  exact (not_lt_of_ge hmul) (Nat.mul_lt_mul_of_pos_right bad hp)

/-- The cut is inclusive, so it also covers two fixed powers without losing equality. -/
theorem upper_cut {A Z N D u s : ℕ}
    (balance : (A+1)*(Z+1)*N = 2*A*Z*D)
    (h : s*(2*A*Z) ≤ u*((A+1)*(Z+1))) :
    s*N ≤ u*D := by
  by_contra! bad
  have hp : 0 < (A+1)*(Z+1) := by positivity
  have hmul : s*N*((A+1)*(Z+1)) ≤ u*D*((A+1)*(Z+1)) := calc
    _ = s*((A+1)*(Z+1)*N) := by ring
    _ = (s*(2*A*Z))*D := by rw [balance]; ring
    _ ≤ (u*((A+1)*(Z+1)))*D := Nat.mul_le_mul_right D h
    _ = _ := by ring
  exact (not_lt_of_ge hmul) (Nat.mul_lt_mul_of_pos_right bad hp)

theorem strict_upper_cut {A Z N D u s : ℕ} (hD : 0 < D)
    (balance : (A+1)*(Z+1)*N = 2*A*Z*D)
    (h : s*(2*A*Z) < u*((A+1)*(Z+1))) :
    s*N < u*D := by
  apply Nat.lt_of_mul_lt_mul_right (a := (A+1)*(Z+1))
  calc
    s*N*((A+1)*(Z+1)) = s*((A+1)*(Z+1)*N) := by ring
    _ = (s*(2*A*Z))*D := by rw [balance]; ring
    _ < (u*((A+1)*(Z+1)))*D := Nat.mul_lt_mul_of_pos_right h hD
    _ = _ := by ring

/-- A finite cap bounds a power, and an absent cap uses the limiting factor one. -/
def below (x : ℕ) : Option ℕ → Prop
  | none => True
  | some b => x ≤ b

def capNum : Option ℕ → ℕ
  | none => 1
  | some b => b

def capDen : Option ℕ → ℕ
  | none => 1
  | some b => b+1

private theorem axis_upper {x : ℕ} {b : Option ℕ} (hb : below x b) :
    x * capDen b ≤ capNum b * (x+1) := by
  cases b with
  | none => simp [capDen, capNum]
  | some b =>
    change x ≤ b at hb
    change x*(b+1) ≤ b*(x+1)
    nlinarith only [hb]

private theorem capDen_pos (b : Option ℕ) : 0 < capDen b := by
  cases b <;> simp [capDen]

/-- Natural cross-multiplication of the interval for the two powers A and Z.
Use a finite upper cap equal to the lower endpoint to fix either power. -/
theorem window {A Z N D a z : ℕ} {aCap zCap : Option ℕ}
    (balance : (A+1)*(Z+1)*N = 2*A*Z*D)
    (ha : a ≤ A) (hz : z ≤ Z) (hA : below A aCap) (hZ : below Z zCap) :
    (2*a*z)*D ≤ ((a+1)*(z+1))*N ∧
    (capDen aCap * capDen zCap)*N ≤ (2*capNum aCap*capNum zCap)*D := by
  constructor
  · apply lower_cut balance
    have h1 : a*(A+1) ≤ (a+1)*A := by nlinarith only [ha]
    have h2 : z*(Z+1) ≤ (z+1)*Z := by nlinarith only [hz]
    calc
      _ = 2*((a*(A+1))*(z*(Z+1))) := by ring
      _ ≤ 2*(((a+1)*A)*((z+1)*Z)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul h1 h2)
      _ = _ := by ring
  · apply upper_cut balance
    calc
      _ = 2*((A*capDen aCap)*(Z*capDen zCap)) := by ring
      _ ≤ 2*((capNum aCap*(A+1))*(capNum zCap*(Z+1))) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul (axis_upper hA) (axis_upper hZ))
      _ = _ := by ring

theorem strict_top {A Z N D : ℕ} {aCap zCap : Option ℕ}
    (balance : (A+1)*(Z+1)*N = 2*A*Z*D) (hD : 0 < D) (ha : 0 < A) (hz : 0 < Z)
    (hA : below A aCap) (hZ : below Z zCap) (openCap : aCap = none ∨ zCap = none) :
    (capDen aCap * capDen zCap)*N < (2*capNum aCap*capNum zCap)*D := by
  apply strict_upper_cut hD balance
  have h : (A*capDen aCap)*(Z*capDen zCap) <
      (capNum aCap*(A+1))*(capNum zCap*(Z+1)) := by
    rcases openCap with rfl | rfl
    · have hs : A * capDen none < capNum none * (A+1) := by simp [capDen, capNum]
      exact lt_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_right hs (Nat.mul_pos hz (capDen_pos zCap)))
        (Nat.mul_le_mul_left _ (axis_upper hZ))
    · have hs : Z * capDen none < capNum none * (Z+1) := by simp [capDen, capNum]
      exact lt_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_left hs (Nat.mul_pos ha (capDen_pos aCap)))
        (Nat.mul_le_mul_right _ (axis_upper hA))
  calc
    _ = 2*((A*capDen aCap)*(Z*capDen zCap)) := by ring
    _ < 2*((capNum aCap*(A+1))*(capNum zCap*(Z+1))) :=
      Nat.mul_lt_mul_of_pos_left h (by decide)
    _ = _ := by ring

theorem exact_at_fixed {A Z N D : ℕ}
    (balance : (A+1)*(Z+1)*N = 2*A*Z*D) :
    ((A+1)*(Z+1))*N = (2*A*Z)*D := balance

/-- v₂(a)=4 means a is exactly 16 modulo 32. -/
theorem residue_of_valuation {a : ℕ} (ht : padicValNat 2 a = 4) : a % 32 = 16 := by
  have ha0 : a ≠ 0 := by
    intro he
    rw [he, padicValNat_zero_right] at ht
    contradiction
  have hd : (2:ℕ)^4 ∣ a := by
    rw [← ht]
    exact pow_padicValNat_dvd
  have hnd : ¬ (2:ℕ)^5 ∣ a := by
    intro hh
    have hh' := (Nat.prime_two.pow_dvd_iff_le_factorization ha0).mp hh
    rw [Nat.factorization_def a Nat.prime_two, ht] at hh'
    omega
  change 16 ∣ a at hd
  change ¬ 32 ∣ a at hnd
  omega

theorem exponent_split {a : ℕ} (ht : padicValNat 2 a = 4) : a = 16 ∨ 48 ≤ a := by
  have := residue_of_valuation ht
  omega

/-- Recover both exponent constraints directly from the canonical H2 hypotheses. -/
theorem canonical_exponents {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 65537)
    (ht : padicValNat 2 (padicValNat 2 n) = 4) :
    (padicValNat 2 n = 16 ∨ 48 ≤ padicValNat 2 n) ∧ 2 ≤ n.factorization 65537 := by
  obtain ⟨hp, -, hs⟩ := (unique 65537).mpr rfl
  exact ⟨exponent_split ht, (hp.pow_dvd_iff_le_factorization h.2.ne').mp hs⟩

/-- 9 divides the exceptional kernel factor at every odd exponent. -/
theorem nine_dvd_odd (k : ℕ) : 9 ∣ 65537^(2*k+1)+1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h : 65537^(2*(k+1)+1)+1 = (65537^(2*k+1)+1) +
        9*(477233152*65537^(2*k+1)) := by
      rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, pow_add]
      ring
    rw [h]
    exact dvd_add ih (dvd_mul_right _ _)

/-- The squarefreeness conclusion for ordinary prime 3 rules out every odd e.
Instantiate the hypothesis with the product form of the bridge's no_square at 3. -/
theorem exceptional_even {e : ℕ} (no9 : ¬ 9 ∣ 65537^e+1) : e % 2 = 0 := by
  by_contra bad
  have he : e = 2*(e/2)+1 := by omega
  exact no9 (he ▸ nine_dvd_odd (e/2))

theorem exceptional_split {e : ℕ} (he : 2 ≤ e) (no9 : ¬ 9 ∣ 65537^e+1) :
    e = 2 ∨ 4 ≤ e := by
  have := exceptional_even no9
  omega

theorem square_factors : 65537^2+1 = 2*5*8681*49477 := by decide

/-- An odd multiple of an exponent retains the whole plus-one factor. -/
theorem odd_power_factor (base b j : ℕ) :
    base^b+1 ∣ base^(b*(2*j+1))+1 := by
  have hodd : Odd (2*j+1) := ⟨j, rfl⟩
  simpa only [pow_mul, one_pow] using hodd.nat_add_dvd_pow_add_pow (base^b) 1

theorem exceptional_fermat_dvd {a : ℕ} (h : a % 32 = 16) : 65537 ∣ 2^a+1 := by
  have e : a = 16*(2*(a/32)+1) := by omega
  rw [e]
  exact odd_power_factor 2 16 (a/32)

/-- The exceptional exponent has at least four factors of two. The hypotheses are
the simple-prime closure, the no-square statement at 3, and unique parenthood at 3. -/
theorem exponent_multiple_sixteen (P : Finset ℕ) (e : ℕ)
    (force : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 65537 → p ∣ 65537^e+1 → p ∈ P)
    (no9 : ¬ 9 ∣ (65537^e+1) * ∏ p ∈ P, (p+1))
    (unique3 : ∀ p ∈ P, ∀ q ∈ P, 3 ∣ p+1 → 3 ∣ q+1 → p=q) :
    16 ∣ e := by
  have propagate (b j p : ℕ) (he : e = b*(2*j+1)) (hd : p ∣ 65537^b+1) :
      p ∣ 65537^e+1 := by
    rw [he]
    exact hd.trans (odd_power_factor 65537 b j)
  have cases : e%2=1 ∨ e%4=2 ∨ e%8=4 ∨ e%16=8 ∨ 16 ∣ e := by omega
  rcases cases with h | h | h | h | h
  · have d := propagate 1 (e/2) 9 (by omega) (by decide)
    exact (no9 (d.mul_right _)).elim
  · have he : e = 2*(2*(e/4)+1) := by omega
    have h5 := force 5 (by decide) (by decide) (by decide)
      (propagate 2 (e/4) 5 he (by decide))
    have h8681 := force 8681 (by norm_num) (by decide) (by decide)
      (propagate 2 (e/4) 8681 he (by decide))
    have hn := unique3 5 h5 8681 h8681 (by decide) (by decide)
    omega
  · have h17 := force 17 (by decide) (by decide) (by decide)
      (propagate 4 (e/8) 17 (by omega) (by decide))
    have hd : 9 ∣ 17+1 := by decide
    have dp : 17+1 ∣ ∏ p ∈ P, (p+1) := Finset.dvd_prod_of_mem _ h17
    exact (no9 ((hd.trans dp).mul_left _)).elim
  · have he : e = 8*(2*(e/16)+1) := by omega
    have h257 := force 257 (by norm_num) (by decide) (by decide)
      (propagate 8 (e/16) 257 he (by decide))
    have h311537 := force 311537 (by norm_num) (by decide) (by decide)
      (propagate 8 (e/16) 311537 he (by decide))
    have hn := unique3 257 h257 311537 h311537 (by decide) (by decide)
    omega
  · exact h

/-- One factor p beyond the prefix charges an additional unit to its valuation. -/
theorem prime_budget {p n m D : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hD : D ≠ 0) (hnD : ¬ p ∣ D) (hd : p*n ∣ p^m*D) :
    padicValNat p n + 1 ≤ m := by
  have h := (Nat.factorization_le_iff_dvd
    (mul_ne_zero hp.ne_zero hn) (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hD)).mpr hd
  have hp' := h p
  rw [Nat.factorization_mul hp.ne_zero hn,
    Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hD] at hp'
  simp only [Finsupp.add_apply, hp.factorization_self, Nat.factorization_pow_self hp,
    Nat.factorization_eq_zero_of_not_dvd hnD, add_zero,
    Nat.factorization_def n hp] at hp'
  omega

/-- A prefix of the ordinary numerator consumes at most a two-adic factors, and
at most e-1 exceptional factors. The first factor of 65537 comes from 2^a+1. -/
theorem prefix_exponents {a e n F D : ℕ} (ht : a % 32 = 16)
    (balance : (2^a+1)*(1+65537^e)*F = 2^(a+1)*65537^e*D)
    (hn : n ≠ 0) (hD : D ≠ 0) (h2 : ¬ 2 ∣ D) (hz : ¬ 65537 ∣ D)
    (hprefix : n ∣ F) :
    padicValNat 2 n ≤ a ∧ padicValNat 65537 n+1 ≤ e := by
  have prime : Nat.Prime 65537 := by norm_num
  have hz2 : ¬ 2 ∣ 65537^e := by
    intro dvd
    exact (by decide : ¬ 2 ∣ 65537) (Nat.prime_two.dvd_of_dvd_pow dvd)
  have h2z : ¬ 65537 ∣ 2^(a+1) := by
    intro dvd
    exact (by decide : ¬ 65537 ∣ 2) (prime.dvd_of_dvd_pow dvd)
  have heven : 2 ∣ 1+65537^e := by
    have ho : Odd ((65537:ℕ)^e) := (show Odd (65537:ℕ) from ⟨32768, rfl⟩).pow
    obtain ⟨k,hk⟩ := ho
    exact ⟨k+1, by omega⟩
  have d2 : 2*n ∣ 2^(a+1)*(65537^e*D) := by
    rw [← mul_assoc, ← balance, mul_assoc]
    exact (mul_dvd_mul heven hprefix).mul_left _
  have dz : 65537*n ∣ 65537^e*(2^(a+1)*D) := by
    have hm := (mul_dvd_mul (exceptional_fermat_dvd ht) hprefix).mul_left (1+65537^e)
    calc
      _ ∣ (1+65537^e)*((2^a+1)*F) := hm
      _ = (2^a+1)*(1+65537^e)*F := by ring
      _ = 2^(a+1)*65537^e*D := balance
      _ = _ := by ring
  have nd2 : ¬ 2 ∣ 65537^e*D := fun hd => (Nat.prime_two.dvd_mul.mp hd).elim hz2 h2
  have ndz : ¬ 65537 ∣ 2^(a+1)*D := fun hd => (prime.dvd_mul.mp hd).elim h2z hz
  have ia := prime_budget Nat.prime_two hn (mul_ne_zero (by positivity) hD) nd2 d2
  have ie := prime_budget prime hn (mul_ne_zero (by positivity) hD) ndz dz
  exact ⟨by omega, ie⟩

/-- Least permitted a at or above x. -/
def roundA (x : ℕ) : ℕ := 16 + 32*((x+15)/32)

/-- Least multiple of sixteen at or above x. -/
def roundE16 (x : ℕ) : ℕ := 16*((x+15)/16)

theorem rounded_lower {x y a e : ℕ} (hx : x ≤ a) (hy : y ≤ e)
    (ha : a % 32 = 16) (he : 16 ∣ e) : roundA x ≤ a ∧ roundE16 y ≤ e := by
  unfold roundA roundE16
  constructor <;> omega

end OMA.W115.Windows

namespace OMA.W115.Windows

abbrev ordinaryNum (C : OMA.W115.SimplePart 65537) : ℕ := ∏ p ∈ C.primes, (p+1)
abbrev ordinaryDen (C : OMA.W115.SimplePart 65537) : ℕ := ∏ p ∈ C.primes, p

theorem balance65537 (C : OMA.W115.SimplePart 65537) :
    (2^C.a+1)*(65537^C.e+1)*ordinaryNum C = 2*2^C.a*65537^C.e*ordinaryDen C := by
  simpa only [ordinaryNum, ordinaryDen, pow_succ, Nat.add_comm 1 (65537^C.e),
    mul_comm (2^C.a) 2] using C.balance

theorem ordinaryDen_pos (C : OMA.W115.SimplePart 65537) : 0 < ordinaryDen C :=
  Nat.pos_of_ne_zero <| Finset.prod_ne_zero_iff.mpr fun p hp => (C.elementary p hp).1.ne_zero

theorem exceptional_constraint (C : OMA.W115.SimplePart 65537) : 16 ∣ C.e := by
  apply exponent_multiple_sixteen C.primes C.e
  · exact fun p hp hp2 hpz hd => C.close_kernel hp hp2 hpz hd
  · exact C.no_square (q := 3) (by decide) (by decide) (by decide)
  · exact fun p hp q hq hd hd' =>
      C.unique_parent (q := 3) (by decide) (by decide) (by decide) hp hq hd hd'

theorem exceptional_lower (C : OMA.W115.SimplePart 65537) : 16 ≤ C.e := by
  have x := exceptional_constraint C
  have y := C.exponent_ge
  omega

/-- At a=48 the 193,97 chain forces 7² into an ordinary successor. -/
theorem not_48 (C : OMA.W115.SimplePart 65537) : C.a ≠ 48 := by
  intro ha
  have h193 : 193 ∈ C.primes := by
    apply OMA.W115.S_mem (N := {65537}) C.elementary _ C.balance
      (by decide : Nat.Prime 193) (by decide) (by decide)
    · have h : 193 ∣ 2^C.a+1 := by rw [ha]; decide
      exact (h.mul_right _).mul_right _
    · intro q hq hd
      exact Finset.mem_singleton.mpr <|
        (Nat.prime_dvd_prime_iff_eq hq C.exceptional_prime).mp (hq.dvd_of_dvd_pow hd)
  have h97 := C.close_next (q := 97) (by decide) (by decide) (by decide) h193 (by decide)
  apply C.no_square (q := 7) (by decide) (by decide) (by decide)
  have hd : 7^2 ∣ 97+1 := by decide
  exact ((hd.trans (Finset.dvd_prod_of_mem (fun p => p+1) h97)).mul_left _)

theorem two_cases (C : OMA.W115.SimplePart 65537) : C.a = 16 ∨ 80 ≤ C.a := by
  have h := residue_of_valuation C.valuation
  have h' := not_48 C
  omega

theorem window_small (C : OMA.W115.SimplePart 65537) (ha : C.a=16) :
    (2*2^16*65537^16)*ordinaryDen C ≤ ((2^16+1)*(65537^16+1))*ordinaryNum C ∧
    (2^16+1)*ordinaryNum C < (2*2^16)*ordinaryDen C := by
  have hZ : 65537^16 ≤ (65537:ℕ)^C.e :=
    Nat.pow_le_pow_right (by decide) (exceptional_lower C)
  have hA : (2:ℕ)^16 ≤ 2^C.a := by rw [ha]
  have cap : below (2^C.a) (some (2^16)) := by change (2:ℕ)^C.a ≤ 2^16; rw [ha]
  have low := (window (balance65537 C) hA hZ cap (show below (65537^C.e) none from trivial)).1
  have hi := strict_top (balance65537 C) (ordinaryDen_pos C) (by positivity) (by positivity)
    cap (show below (65537^C.e) none from trivial) (Or.inr rfl)
  exact ⟨low, by simpa only [capNum, capDen, mul_one] using hi⟩

theorem window_large (C : OMA.W115.SimplePart 65537) (ha : 80 ≤ C.a) :
    (2*2^80*65537^16)*ordinaryDen C ≤ ((2^80+1)*(65537^16+1))*ordinaryNum C ∧
    ordinaryNum C < 2*ordinaryDen C := by
  have hA : (2:ℕ)^80 ≤ 2^C.a := Nat.pow_le_pow_right (by decide) ha
  have hZ : 65537^16 ≤ (65537:ℕ)^C.e :=
    Nat.pow_le_pow_right (by decide) (exceptional_lower C)
  have capA : below (2^C.a) none := trivial
  have capZ : below (65537^C.e) none := trivial
  have low := (window (balance65537 C) hA hZ capA capZ).1
  have hi := strict_top (balance65537 C) (ordinaryDen_pos C) (by positivity) (by positivity)
    capA capZ (Or.inl rfl)
  exact ⟨low, by simpa only [capNum, capDen, mul_one, one_mul] using hi⟩

end OMA.W115.Windows

namespace W115Phantom

def smallWindow : Window where
  loN := 2*2^16*65537^16
  loD := (2^16+1)*(65537^16+1)
  hiN := 131072
  hiD := 65537
  capTwo := 16

def largeWindow : Window where
  loN := 2*2^80*65537^16
  loD := (2^80+1)*(65537^16+1)
  hiN := 2
  hiD := 1
  capTwo := 0

end W115Phantom

namespace OMA.W115.Windows

private theorem below_two (C : OMA.W115.SimplePart 65537) : ordinaryNum C < 2*ordinaryDen C := by
  have hi := strict_top (balance65537 C) (ordinaryDen_pos C) (by positivity) (by positivity)
    (show below (2^C.a) none from trivial) (show below (65537^C.e) none from trivial) (Or.inl rfl)
  simpa only [capNum, capDen, mul_one, one_mul] using hi

private theorem prime_not_dvd_den (C : OMA.W115.SimplePart 65537) {q : ℕ}
    (hp : q.Prime) (h : q ∉ C.primes) : ¬ q ∣ ordinaryDen C := by
  intro hd
  obtain ⟨p, hP, hdp⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (C.elementary p hP).1).mp hdp
  exact h hP

theorem prefix_limits (C : OMA.W115.SimplePart 65537) (P : Finset ℕ) (hP : P ⊆ C.primes) :
    padicValNat 2 (∏ p ∈ P, (p+1)) ≤ C.a ∧
    padicValNat 65537 (∏ p ∈ P, (p+1)) + 1 ≤ C.e := by
  have hn : (∏ p ∈ P, (p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  have ht : 2 ∉ C.primes := fun h => (C.elementary 2 h).2 rfl
  apply prefix_exponents (residue_of_valuation C.valuation) C.balance hn (ordinaryDen_pos C).ne'
    (prime_not_dvd_den C Nat.prime_two ht) (prime_not_dvd_den C C.exceptional_prime C.disjoint)
  exact Finset.prod_dvd_prod_of_subset _ _ (fun p => p+1) hP

theorem smallFits (C : OMA.W115.SimplePart 65537) (ha : C.a = 16) :
    OMA.W115.SimplePart.Fits C W115Phantom.smallWindow := by
  obtain ⟨lo,hi⟩ := window_small C ha
  refine ⟨lo, hi.le, below_two C, ?_⟩
  intro P hP _ hd
  have hn : (∏ p ∈ P, (p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  change (2:ℕ)^17 ∣ ∏ p ∈ P, (p+1) at hd
  have hb := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp hd
  rw [Nat.factorization_def _ Nat.prime_two] at hb
  have hbound := (prefix_limits C P hP).1
  rw [ha] at hbound
  omega

theorem largeFits (C : OMA.W115.SimplePart 65537) (ha : 80 ≤ C.a) :
    OMA.W115.SimplePart.Fits C W115Phantom.largeWindow := by
  obtain ⟨lo,hi⟩ := window_large C ha
  refine ⟨lo, ?_, hi, ?_⟩
  · change 1*ordinaryNum C ≤ 2*ordinaryDen C
    simpa only [one_mul] using hi.le
  · intro _ _ h
    exact (Nat.lt_irrefl 0 h).elim

end OMA.W115.Windows

namespace OMA.W115

theorem h2_of_root_exclusions
    (small : ∀ (I : List ℕ → ℕ → ℕ → ℕ → Prop),
      W115Phantom.Model W115Phantom.smallWindow I → ¬ I [] 1 1 3)
    (large : ∀ (I : List ℕ → ℕ → ℕ → ℕ → Prop),
      W115Phantom.Model W115Phantom.largeWindow I → ¬ I [] 1 1 3) :
    OMA.R_Erdos1052_erdos_1052_R49_H2_R1.H2 := by
  intro n hn huniq hv
  obtain ⟨C, _, _⟩ := exists_simplePart hn huniq hv
  rcases Windows.two_cases C with ha | ha
  · exact small (SimplePart.State C) (C.complete_model (Windows.smallFits C ha)) C.state_start
  · exact large (SimplePart.State C) (C.complete_model (Windows.largeFits C ha)) C.state_start

end OMA.W115

#print axioms OMA.W115.h2_of_root_exclusions
