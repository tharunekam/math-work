import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Factorization.Divisors
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Erdos1052

/-- A proper unitary divisor of $n$ is a divisor $d$ of $n$
such that $d$ is coprime to $n/d$, and $d < n$. -/
def properUnitaryDivisors (n : ℕ) : Finset ℕ :=
  {d ∈ Finset.Ico 1 n | d ∣ n ∧ d.Coprime (n / d)}

/-- A number $n > 0$ is a unitary perfect number if it is the sum of its proper unitary divisors. -/
def IsUnitaryPerfect (n : ℕ) : Prop :=
  ∑ i ∈ properUnitaryDivisors n, i = n ∧ 0 < n


end Erdos1052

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

#print axioms OMA.W95.exists_simplePart
#print axioms OMA.W95.SimplePart.close_next
#print axioms OMA.W95.SimplePart.close_kernel
#print axioms OMA.W95.SimplePart.no_square
#print axioms OMA.W95.SimplePart.unique_parent

#print axioms OMA.W95.SimplePart.window
#print axioms OMA.W95.SimplePart.child_spec
#print axioms OMA.W95.SimplePart.factor_children
#print axioms OMA.W95.SimplePart.children_eq_roots
#print axioms OMA.W95.SimplePart.roots_insert
