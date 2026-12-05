import Mathlib

/-! Independent replay with canonical unitary-perfect definitions and helper proofs.
Sources: formal-conjectures 9097e2f9, OMA 1c0dc481. @OjusSinghal (PR 81300) first proved both restrictions.
@lettucrisp supplied the direct parent witness lemmas. -/

namespace Erdos1052

def properUnitaryDivisors (n : ℕ) : Finset ℕ :=
  {d ∈ Finset.Ico 1 n | d ∣ n ∧ d.Coprime (n / d)}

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

theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs

end OMA.R_Erdos1052_erdos_1052_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1

theorem mem_pf {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (h : p ∣ n) : p ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hp, h, hn⟩

theorem single_dvd {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hq : q ∈ n.primeFactors) :
    1 + q ^ n.factorization q ∣ 2 * n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h]
  exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hq

theorem fac_one {n p : ℕ} (hn : n ≠ 0) (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (hp : p ∈ n.primeFactors) (h2 : p ≠ 2) (hz : p ≠ 53) : n.factorization p = 1 := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have h1 : 1 ≤ n.factorization p :=
    (hpr.dvd_iff_one_le_factorization hn).mp (Nat.dvd_of_mem_primeFactors hp)
  by_contra hne
  have h2le : 2 ≤ n.factorization p := by omega
  have hsq : p ^ 2 ∣ n := (hpr.pow_dvd_iff_le_factorization hn).mpr h2le
  exact hz ((hS p).mp ⟨hpr, h2, hsq⟩)

theorem odd_dvd {n x : ℕ} (hx : Nat.Coprime x 2) (h : x ∣ 2 * n) : x ∣ n :=
  hx.dvd_of_dvd_mul_left h

theorem seed_dvd {a d : ℕ} (h : a % 4 = 2) (hd : d % 2 = 1) (hda : d ∣ a) :
    2 ^ (2 * d) + 1 ∣ 1 + 2 ^ a := by
  have hc : Nat.Coprime d 2 := by
    exact Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hd)
  have ha2 : a = 2 * (a / 2) := by omega
  have hdh : d ∣ a / 2 := hc.dvd_of_dvd_mul_left (ha2 ▸ hda)
  obtain ⟨m, hm⟩ := hdh
  have hmodd : Odd m := by
    have hodd : Odd (a / 2) := Nat.odd_iff.mpr (by omega)
    rw [hm] at hodd
    exact (Nat.odd_mul.mp hodd).2
  have key := Odd.nat_add_dvd_pow_add_pow (2 ^ (2 * d)) 1 hmodd
  rw [one_pow, ← pow_mul, show 2 * d * m = a by rw [mul_assoc, ← hm, ← ha2]] at key
  rwa [add_comm 1]

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H1_R1

theorem two_pow_add_one_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) : 2 ^ padicValNat 2 n + 1 ∣ n := by
  have hv : padicValNat 2 n = multiplicity 2 n := Nat.padicValNat_def
  have hn0 : n ≠ 0 := h.2.ne'
  have h2dvd : 2 ∣ n := by
    by_contra hnd
    have hz : padicValNat 2 n = 0 := hv.trans (multiplicity_eq_zero_of_not_dvd hnd)
    omega
  have h2m : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hd : 1 + 2 ^ n.factorization 2 ∣ 2 * n :=
    (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2m).trans
      (Dvd.intro 1 (by rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h, mul_one]))
  rw [Nat.factorization_def n Nat.prime_two, ← hv, add_comm 1] at hd
  have ho : Odd (2 ^ padicValNat 2 n + 1) :=
    ((by decide : Even (2 : ℕ)).pow_of_ne_zero (by omega)).add_one
  have hc : Nat.Coprime (2 ^ padicValNat 2 n + 1) 2 :=
    ((Nat.prime_two.coprime_iff_not_dvd).mpr
      (fun he => Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr he))).symm
  exact hc.dvd_of_dvd_mul_left hd

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H1_R1_H1_R1

theorem wit {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hres : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 → p % 3 = 1 ∧ p % 5 ≠ 4)
    (e q : ℕ) (he0 : 0 < e) (hea : e ∣ padicValNat 2 n) (hodd : padicValNat 2 n / e % 2 = 1)
    (hq : q.Prime) (hq53 : 53 < q) (hqe : (2 ^ e + 1) % q = 0) (hbad : q % 3 ≠ 1 ∨ q % 5 = 4) : False := by
  obtain ⟨k, hk⟩ := hea
  have hkk : padicValNat 2 n / e = k := by rw [hk]; exact Nat.mul_div_cancel_left k he0
  have hko : Odd k := Nat.odd_iff.mpr (by omega)
  have hA : 2 ^ e + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
    have hs := Odd.nat_add_dvd_pow_add_pow (2 ^ e) 1 hko
    rwa [one_pow, ← pow_mul, ← hk] at hs
  have ha0 : 0 < padicValNat 2 n := by rw [hk]; exact Nat.mul_pos he0 hko.pos
  have hqn : q ∣ n := (Nat.dvd_of_mod_eq_zero hqe).trans (hA.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H1_R1.two_pow_add_one_dvd h ha0))
  have hmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, h.2.ne'⟩
  have := hres q hmem (by omega) (by omega) (by omega) (by omega)
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    4096 ∣ n.factorization 53 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    3 ∣ n → 5 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 → p % 3 = 1 ∧ p % 5 ≠ 4) →
    (∀ d ∈ ([5, 7, 9, 13, 17, 19, 23, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 89, 97, 101, 103, 107, 109, 113, 127, 139, 149, 163, 179, 181, 191, 193, 197, 199, 223, 227, 229, 233, 241, 251, 257, 263, 269, 277, 293, 307, 311, 313, 331, 337, 347, 349, 359, 373, 379, 383, 389, 397] : List ℕ), ¬ d ∣ padicValNat 2 n) →
    3 ∣ padicValNat 2 n → 7 ∣ n → 13 ∣ n →
    (∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n) → 8191 ∣ n →
    padicValNat 2 n % 16 = 2 →
    (∀ l : ℕ, l.Prime → l ∣ padicValNat 2 n → l = 2 ∨ l % 8 = 1 ∨ l % 8 = 3) →
    (∀ d ∈ ([11, 131, 137, 283, 401, 409, 419, 433, 449, 467, 491, 499, 521, 523, 563, 569, 571, 577, 593, 601, 617, 619, 659, 673, 683, 691, 739, 761, 769, 787, 809, 811, 827, 859, 881, 883, 929, 937, 947, 971, 1009, 1019, 1033, 1049, 1051, 1097, 1123, 1129, 1163, 1171, 1187, 1201, 1217, 1249, 1259, 1289, 1297, 1307, 1321, 1361, 1409, 1427, 1451, 1459, 1481, 1489, 1499, 1571, 1579, 1601, 1609, 1619, 1627, 1657, 1667, 1697, 1699, 1721, 1747, 1753, 1777, 1787, 1801, 1811, 1867, 1889, 1907, 1931, 1987, 1993] : List ℕ), ¬ d ∣ padicValNat 2 n) →
    83 ∣ padicValNat 2 n → padicValNat 2 n ≤ A

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H1_R1_H1_R1

section


/-!
@OjusSinghal previously excluded 83 in `odd_sieve_extra` using 997 and 499
(upstream PR #81300). This specialization uses a different prime certificate.

The parent reduction excludes prime factors in residue class four modulo five.
For `83 ∣ a`, `3 ∣ a` and `a ≡ 2 (mod 4)`, the odd multiple of 498 in the
exponent forces the forbidden prime 218166829 to divide `2 ^ a + 1`.
We apply the parent reduction's `wit` lemma and its unitary-perfect divisibility
argument, credited there to @lettucrisp.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H1_R1_H1_R1

set_option maxHeartbeats 4000000 in
theorem OMA.check_w143 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn _ _ _ _ ha4 _ _ hres _ ha3 _ _ _ _ _ _ _ ha83
  exact (wit hn hres 498 218166829 (by norm_num) (by omega) (by omega)
    (by norm_num) (by norm_num) (by decide +kernel) (Or.inr (by decide))).elim

end

#print axioms OMA.check_w143

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1

theorem wit {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hres : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 → p % 3 = 1 ∧ p % 5 ≠ 4)
    (e q : ℕ) (he0 : 0 < e) (hea : e ∣ padicValNat 2 n) (hodd : padicValNat 2 n / e % 2 = 1)
    (hq : q.Prime) (hq53 : 53 < q) (hqe : (2 ^ e + 1) % q = 0) (hbad : q % 3 ≠ 1 ∨ q % 5 = 4) : False := by
  obtain ⟨k, hk⟩ := hea
  have hkk : padicValNat 2 n / e = k := by rw [hk]; exact Nat.mul_div_cancel_left k he0
  have hko : Odd k := Nat.odd_iff.mpr (by omega)
  have hA : 2 ^ e + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
    have hs := Odd.nat_add_dvd_pow_add_pow (2 ^ e) 1 hko
    rwa [one_pow, ← pow_mul, ← hk] at hs
  have ha0 : 0 < padicValNat 2 n := by rw [hk]; exact Nat.mul_pos he0 hko.pos
  have hqn : q ∣ n := (Nat.dvd_of_mod_eq_zero hqe).trans (hA.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H1_R1.two_pow_add_one_dvd h ha0))
  have hmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, h.2.ne'⟩
  have := hres q hmem (by omega) (by omega) (by omega) (by omega)
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    4096 ∣ n.factorization 53 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    3 ∣ n → 5 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 → p % 3 = 1 ∧ p % 5 ≠ 4) →
    (∀ d ∈ ([5, 7, 9, 13, 17, 19, 23, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 89, 97, 101, 103, 107, 109, 113, 127, 139, 149, 163, 179, 181, 191, 193, 197, 199, 223, 227, 229, 233, 241, 251, 257, 263, 269, 277, 293, 307, 311, 313, 331, 337, 347, 349, 359, 373, 379, 383, 389, 397] : List ℕ), ¬ d ∣ padicValNat 2 n) →
    3 ∣ padicValNat 2 n → 7 ∣ n → 13 ∣ n →
    (∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n) → 8191 ∣ n →
    padicValNat 2 n % 16 = 6 →
    (∀ l : ℕ, l.Prime → l ∣ padicValNat 2 n → l = 2 ∨ l % 8 = 1 ∨ l % 8 = 3) →
    (∀ d ∈ ([11, 131, 137, 283, 401, 409, 419, 433, 449, 467, 491, 499, 521, 523, 563, 569, 571, 577, 593, 601, 617, 619, 659, 673, 683, 691, 739, 761, 769, 787, 809, 811, 827, 859, 881, 883, 929, 937, 947, 971, 1009, 1019, 1033, 1049, 1051, 1097, 1123, 1129, 1163, 1171, 1187, 1201, 1217, 1249, 1259, 1289, 1297, 1307, 1321, 1361, 1409, 1427, 1451, 1459, 1481, 1489, 1499, 1571, 1579, 1601, 1609, 1619, 1627, 1657, 1667, 1697, 1699, 1721, 1747, 1753, 1777, 1787, 1801, 1811, 1867, 1889, 1907, 1931, 1987, 1993] : List ℕ), ¬ d ∣ padicValNat 2 n) →
    83 ∣ padicValNat 2 n → padicValNat 2 n ≤ A

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1

section


-- The parent reduction supplies wit. Its divisibility argument is credited to
-- @lettucrisp. This sibling uses the same prime witness as fleet worker w143.
-- @OjusSinghal previously proved the 83-divisibility exclusion via primes 997
-- and 499 in upstream PR #81300. Here 218166829 gives an alternative certificate
-- for this registered residue case. https://github.com/lefttosolve2/open-math-agents/pull/81300
-- Since the exponent is two modulo four, its multiple of 498 has odd quotient.

set_option maxHeartbeats 4000000 in
theorem OMA.check_w144 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn _ _ _ _ h4 _ _ hres _ h3 _ _ _ _ _ _ _ h83
  have h6 : 6 ∣ padicValNat 2 n :=
    (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd (by omega) h3
  have h498 : 498 ∣ padicValNat 2 n :=
    (show Nat.Coprime 6 83 by decide).mul_dvd_of_dvd_of_dvd h6 h83
  have hodd : padicValNat 2 n / 498 % 2 = 1 := by
    obtain ⟨k, hk⟩ := h498
    rw [hk, Nat.mul_div_cancel_left k (by decide : 0 < 498)]
    omega
  exact (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1.wit hn hres
    498 218166829 (by decide) h498 hodd (by norm_num) (by decide)
    (by decide +kernel) (Or.inr (by decide))).elim

end

#print axioms OMA.check_w144

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H2_R1

theorem two_pow_add_one_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) : 2 ^ padicValNat 2 n + 1 ∣ n := by
  have hv : padicValNat 2 n = multiplicity 2 n := Nat.padicValNat_def
  have hn0 : n ≠ 0 := h.2.ne'
  have h2dvd : 2 ∣ n := by
    by_contra hnd
    have hz : padicValNat 2 n = 0 := hv.trans (multiplicity_eq_zero_of_not_dvd hnd)
    omega
  have h2m : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hd : 1 + 2 ^ n.factorization 2 ∣ 2 * n :=
    (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2m).trans
      (Dvd.intro 1 (by rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h, mul_one]))
  rw [Nat.factorization_def n Nat.prime_two, ← hv, add_comm 1] at hd
  have ho : Odd (2 ^ padicValNat 2 n + 1) :=
    ((by decide : Even (2 : ℕ)).pow_of_ne_zero (by omega)).add_one
  have hc : Nat.Coprime (2 ^ padicValNat 2 n + 1) 2 :=
    ((Nat.prime_two.coprime_iff_not_dvd).mpr
      (fun he => Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr he))).symm
  exact hc.dvd_of_dvd_mul_left hd

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H2_R1_H1_R1

theorem wit {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hres : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 → p % 3 = 1 ∧ p % 5 ≠ 4)
    (e q : ℕ) (he0 : 0 < e) (hea : e ∣ padicValNat 2 n) (hodd : padicValNat 2 n / e % 2 = 1)
    (hq : q.Prime) (hq53 : 53 < q) (hqe : (2 ^ e + 1) % q = 0) (hbad : q % 3 ≠ 1 ∨ q % 5 = 4) : False := by
  obtain ⟨k, hk⟩ := hea
  have hkk : padicValNat 2 n / e = k := by rw [hk]; exact Nat.mul_div_cancel_left k he0
  have hko : Odd k := Nat.odd_iff.mpr (by omega)
  have hA : 2 ^ e + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
    have hs := Odd.nat_add_dvd_pow_add_pow (2 ^ e) 1 hko
    rwa [one_pow, ← pow_mul, ← hk] at hs
  have ha0 : 0 < padicValNat 2 n := by rw [hk]; exact Nat.mul_pos he0 hko.pos
  have hqn : q ∣ n := (Nat.dvd_of_mod_eq_zero hqe).trans (hA.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H2_R1.two_pow_add_one_dvd h ha0))
  have hmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, h.2.ne'⟩
  have := hres q hmem (by omega) (by omega) (by omega) (by omega)
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    4096 ∣ n.factorization 53 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    3 ∣ n → 5 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 → p % 3 = 1 ∧ p % 5 ≠ 4) →
    (∀ d ∈ ([5, 7, 9, 13, 17, 19, 23, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 89, 97, 101, 103, 107, 109, 113, 127, 139, 149, 163, 179, 181, 191, 193, 197, 199, 223, 227, 229, 233, 241, 251, 257, 263, 269, 277, 293, 307, 311, 313, 331, 337, 347, 349, 359, 373, 379, 383, 389, 397] : List ℕ), ¬ d ∣ padicValNat 2 n) →
    3 ∣ padicValNat 2 n → 7 ∣ n → 13 ∣ n →
    (∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n) → ¬ 8191 ∣ n →
    padicValNat 2 n % 16 = 2 →
    (∀ l : ℕ, l.Prime → l ∣ padicValNat 2 n → l = 2 ∨ l % 8 = 1 ∨ l % 8 = 3) →
    (∀ d ∈ ([11, 131, 137, 283, 401, 409, 419, 433, 449, 467, 491, 499, 521, 523, 563, 569, 571, 577, 593, 601, 617, 619, 659, 673, 683, 691, 739, 761, 769, 787, 809, 811, 827, 859, 881, 883, 929, 937, 947, 971, 1009, 1019, 1033, 1049, 1051, 1097, 1123, 1129, 1163, 1171, 1187, 1201, 1217, 1249, 1259, 1289, 1297, 1307, 1321, 1361, 1409, 1427, 1451, 1459, 1481, 1489, 1499, 1571, 1579, 1601, 1609, 1619, 1627, 1657, 1667, 1697, 1699, 1721, 1747, 1753, 1777, 1787, 1801, 1811, 1867, 1889, 1907, 1931, 1987, 1993] : List ℕ), ¬ d ∣ padicValNat 2 n) →
    83 ∣ padicValNat 2 n → padicValNat 2 n ≤ A

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H2_R1_H1_R1

section


/-!
@OjusSinghal previously excluded 83 in `odd_sieve_extra` using 997 and 499
(upstream PR #81300). This specialization uses a different prime certificate.

The parent reduction excludes prime factors in residue class four modulo five.
For `83 ∣ a`, `3 ∣ a` and `a ≡ 2 (mod 4)`, the odd multiple of 498 in the
exponent forces the forbidden prime 218166829 to divide `2 ^ a + 1`.
We apply the parent reduction's `wit` lemma and its unitary-perfect divisibility
argument, credited there to @lettucrisp.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H2_R1_H1_R1

set_option maxHeartbeats 4000000 in
theorem OMA.check_w148 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn _ _ _ _ ha4 _ _ hres _ ha3 _ _ _ _ _ _ _ ha83
  exact (wit hn hres 498 218166829 (by norm_num) (by omega) (by omega)
    (by norm_num) (by norm_num) (by decide +kernel) (Or.inr (by decide))).elim

end

#print axioms OMA.check_w148

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H2_R1_H2_R1

theorem wit {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hres : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 → p % 3 = 1 ∧ p % 5 ≠ 4)
    (e q : ℕ) (he0 : 0 < e) (hea : e ∣ padicValNat 2 n) (hodd : padicValNat 2 n / e % 2 = 1)
    (hq : q.Prime) (hq53 : 53 < q) (hqe : (2 ^ e + 1) % q = 0) (hbad : q % 3 ≠ 1 ∨ q % 5 = 4) : False := by
  obtain ⟨k, hk⟩ := hea
  have hkk : padicValNat 2 n / e = k := by rw [hk]; exact Nat.mul_div_cancel_left k he0
  have hko : Odd k := Nat.odd_iff.mpr (by omega)
  have hA : 2 ^ e + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
    have hs := Odd.nat_add_dvd_pow_add_pow (2 ^ e) 1 hko
    rwa [one_pow, ← pow_mul, ← hk] at hs
  have ha0 : 0 < padicValNat 2 n := by rw [hk]; exact Nat.mul_pos he0 hko.pos
  have hqn : q ∣ n := (Nat.dvd_of_mod_eq_zero hqe).trans (hA.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H2_R1.two_pow_add_one_dvd h ha0))
  have hmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, h.2.ne'⟩
  have := hres q hmem (by omega) (by omega) (by omega) (by omega)
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    4096 ∣ n.factorization 53 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    3 ∣ n → 5 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 → p % 3 = 1 ∧ p % 5 ≠ 4) →
    (∀ d ∈ ([5, 7, 9, 13, 17, 19, 23, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 89, 97, 101, 103, 107, 109, 113, 127, 139, 149, 163, 179, 181, 191, 193, 197, 199, 223, 227, 229, 233, 241, 251, 257, 263, 269, 277, 293, 307, 311, 313, 331, 337, 347, 349, 359, 373, 379, 383, 389, 397] : List ℕ), ¬ d ∣ padicValNat 2 n) →
    3 ∣ padicValNat 2 n → 7 ∣ n → 13 ∣ n →
    (∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n) → ¬ 8191 ∣ n →
    padicValNat 2 n % 16 = 6 →
    (∀ l : ℕ, l.Prime → l ∣ padicValNat 2 n → l = 2 ∨ l % 8 = 1 ∨ l % 8 = 3) →
    (∀ d ∈ ([11, 131, 137, 283, 401, 409, 419, 433, 449, 467, 491, 499, 521, 523, 563, 569, 571, 577, 593, 601, 617, 619, 659, 673, 683, 691, 739, 761, 769, 787, 809, 811, 827, 859, 881, 883, 929, 937, 947, 971, 1009, 1019, 1033, 1049, 1051, 1097, 1123, 1129, 1163, 1171, 1187, 1201, 1217, 1249, 1259, 1289, 1297, 1307, 1321, 1361, 1409, 1427, 1451, 1459, 1481, 1489, 1499, 1571, 1579, 1601, 1609, 1619, 1627, 1657, 1667, 1697, 1699, 1721, 1747, 1753, 1777, 1787, 1801, 1811, 1867, 1889, 1907, 1931, 1987, 1993] : List ℕ), ¬ d ∣ padicValNat 2 n) →
    83 ∣ padicValNat 2 n → padicValNat 2 n ≤ A

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H2_R1_H2_R1

section


/-!
@OjusSinghal previously excluded 83 in `odd_sieve_extra` using 997 and 499
(upstream PR #81300). This specialization uses a different prime certificate.

The parent reduction excludes prime factors in residue class four modulo five.
For `83 ∣ a`, `3 ∣ a` and `a ≡ 2 (mod 4)`, the odd multiple of 498 in the
exponent forces the forbidden prime 218166829 to divide `2 ^ a + 1`.
We apply the parent reduction's `wit` lemma and its unitary-perfect divisibility
argument, credited there to @lettucrisp.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H2_R1_H2_R1

set_option maxHeartbeats 4000000 in
theorem OMA.check_w149 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn _ _ _ _ ha4 _ _ hres _ ha3 _ _ _ _ _ _ _ ha83
  exact (wit hn hres 498 218166829 (by norm_num) (by omega) (by omega)
    (by norm_num) (by norm_num) (by decide +kernel) (Or.inr (by decide))).elim

end

#print axioms OMA.check_w149

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H2_R1_H1_R1

theorem two_pow_add_one_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) : 2 ^ padicValNat 2 n + 1 ∣ n := by
  have hv : padicValNat 2 n = multiplicity 2 n := Nat.padicValNat_def
  have hn0 : n ≠ 0 := h.2.ne'
  have h2dvd : 2 ∣ n := by
    by_contra hnd
    have hz : padicValNat 2 n = 0 := hv.trans (multiplicity_eq_zero_of_not_dvd hnd)
    omega
  have h2m : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hd : 1 + 2 ^ n.factorization 2 ∣ 2 * n :=
    (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2m).trans
      (Dvd.intro 1 (by rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h, mul_one]))
  rw [Nat.factorization_def n Nat.prime_two, ← hv, add_comm 1] at hd
  have ho : Odd (2 ^ padicValNat 2 n + 1) :=
    ((by decide : Even (2 : ℕ)).pow_of_ne_zero (by omega)).add_one
  have hc : Nat.Coprime (2 ^ padicValNat 2 n + 1) 2 :=
    ((Nat.prime_two.coprime_iff_not_dvd).mpr
      (fun he => Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr he))).symm
  exact hc.dvd_of_dvd_mul_left hd

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    4096 ∣ n.factorization 53 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    3 ∣ n → 5 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 → p % 3 = 1 ∧ p % 5 ≠ 4) →
    (∀ d ∈ ([5, 7, 9, 13, 17, 19, 23, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 89, 97, 101, 103, 107, 109, 113, 127, 139, 149, 163, 179, 181, 191, 193, 197, 199, 223, 227, 229, 233, 241, 251, 257, 263, 269, 277, 293, 307, 311, 313, 331, 337, 347, 349, 359, 373, 379, 383, 389, 397] : List ℕ), ¬ d ∣ padicValNat 2 n) →
    ¬ 3 ∣ padicValNat 2 n →
    (∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n) → 8191 ∣ n →
    padicValNat 2 n % 16 = 2 →
    (∀ l : ℕ, l.Prime → l ∣ padicValNat 2 n → l = 2 ∨ l % 8 = 1 ∨ l % 8 = 3) →
    (∀ d ∈ ([401, 409, 419, 433, 449, 467, 491, 499, 521, 523, 563, 569, 577, 617, 619, 659, 673, 691, 739, 761, 787, 809, 811, 827, 859, 881, 883, 929, 937, 947, 971, 1009, 1033, 1049, 1051, 1097, 1123, 1129, 1163, 1187, 1201, 1217, 1249, 1259, 1289, 1297, 1307, 1361, 1409, 1427, 1451, 1481, 1489, 1571, 1579, 1601, 1609, 1619, 1627, 1657, 1667, 1697, 1699, 1721, 1747, 1753, 1777, 1787, 1811, 1867, 1889, 1931, 1987, 1993] : List ℕ), ¬ d ∣ padicValNat 2 n) →
    11 ∣ padicValNat 2 n → padicValNat 2 n ≤ A

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H2_R1_H1_R1_H1_R1

section


/-!
A factor 11 in the two-adic valuation gives the prime divisor 397 of `2^22+1`.
Only 53 may occur twice among the odd prime divisors. Thus 397 occurs once,
and its unitary divisor factor 398 forces 199 to divide the perfect number.
This contradicts the restriction on prime divisors congruent to four modulo five.
The `d = 11` case of @OjusSinghal’s `odd_sieve_extra` in upstream PR #81300
already proves this exclusion with the same 397 to 199 chain.
The proof uses `seed_dvd`, `fac_one`, `single_dvd` and `odd_dvd` from the
ancestor reduction and the two-power divisibility lemma credited to @lettucrisp.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1

set_option maxHeartbeats 1000000 in
theorem OMA.check_w145 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hS _ _ _ ha4 _ _ hres _ _ _ _ _ _ _ h11
  have ha : 0 < padicValNat 2 n := by omega
  have hpower : 1 + 2 ^ padicValNat 2 n ∣ n := by
    simpa only [Nat.add_comm] using OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H2_R1_H1_R1.two_pow_add_one_dvd hn ha
  have h397 : 397 ∈ n.primeFactors := by
    apply mem_pf (p := 397) hn.2.ne' (by norm_num)
    exact (show (397 : ℕ) ∣ 2 ^ (2 * 11) + 1 by decide).trans
      ((seed_dvd ha4 (by decide : 11 % 2 = 1) h11).trans hpower)
  have hfactor := single_dvd hn h397
  rw [fac_one hn.2.ne' hS h397 (by decide) (by decide), pow_one] at hfactor
  have h199 : 199 ∣ n := odd_dvd (by decide)
    ((show (199 : ℕ) ∣ 1 + 397 by decide).trans hfactor)
  have hexcluded := (hres 199 (mem_pf hn.2.ne' (by norm_num) h199)
    (by decide) (by decide) (by decide) (by decide)).2
  exact (hexcluded (by decide)).elim

end

#print axioms OMA.check_w145

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    4096 ∣ n.factorization 53 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    3 ∣ n → 5 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 → p % 3 = 1 ∧ p % 5 ≠ 4) →
    (∀ d ∈ ([5, 7, 9, 13, 17, 19, 23, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 89, 97, 101, 103, 107, 109, 113, 127, 139, 149, 163, 179, 181, 191, 193, 197, 199, 223, 227, 229, 233, 241, 251, 257, 263, 269, 277, 293, 307, 311, 313, 331, 337, 347, 349, 359, 373, 379, 383, 389, 397] : List ℕ), ¬ d ∣ padicValNat 2 n) →
    ¬ 3 ∣ padicValNat 2 n →
    (∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n) → 8191 ∣ n →
    padicValNat 2 n % 16 = 6 →
    (∀ l : ℕ, l.Prime → l ∣ padicValNat 2 n → l = 2 ∨ l % 8 = 1 ∨ l % 8 = 3) →
    (∀ d ∈ ([401, 409, 419, 433, 449, 467, 491, 499, 521, 523, 563, 569, 577, 617, 619, 659, 673, 691, 739, 761, 787, 809, 811, 827, 859, 881, 883, 929, 937, 947, 971, 1009, 1033, 1049, 1051, 1097, 1123, 1129, 1163, 1187, 1201, 1217, 1249, 1259, 1289, 1297, 1307, 1361, 1409, 1427, 1451, 1481, 1489, 1571, 1579, 1601, 1609, 1619, 1627, 1657, 1667, 1697, 1699, 1721, 1747, 1753, 1777, 1787, 1811, 1867, 1889, 1931, 1987, 1993] : List ℕ), ¬ d ∣ padicValNat 2 n) →
    11 ∣ padicValNat 2 n → padicValNat 2 n ≤ A

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H2_R1_H1_R1_H2_R1

section


/-!
@OjusSinghal proved the 397-to-199 exclusion for 11 in `odd_sieve_extra`
(upstream PR #81300). This specializes that argument using the registered parent.

A factor 11 in the two-adic valuation gives the prime divisor 397 of `2^22+1`.
Only 53 may occur twice among the odd prime divisors. Thus 397 occurs once,
and its unitary divisor factor 398 forces 199 to divide the perfect number.
This contradicts the restriction on prime divisors congruent to four modulo five.
The proof uses `seed_dvd`, `fac_one`, `single_dvd` and `odd_dvd` from the
ancestor reduction and the two-power divisibility lemma credited to @lettucrisp.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1

set_option maxHeartbeats 1000000 in
theorem OMA.check_w150 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hS _ _ _ ha4 _ _ hres _ _ _ _ _ _ _ h11
  have ha : 0 < padicValNat 2 n := by omega
  have hpower : 1 + 2 ^ padicValNat 2 n ∣ n := by
    simpa only [Nat.add_comm] using OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H2_R1_H1_R1.two_pow_add_one_dvd hn ha
  have h397 : 397 ∈ n.primeFactors := by
    apply mem_pf hn.2.ne' (by norm_num)
    exact (show (397 : ℕ) ∣ 2 ^ (2 * 11) + 1 by decide).trans
      ((seed_dvd ha4 (by decide : 11 % 2 = 1) h11).trans hpower)
  have hfactor := single_dvd hn h397
  rw [fac_one hn.2.ne' hS h397 (by decide) (by decide), pow_one] at hfactor
  have h199 : 199 ∣ n := odd_dvd (by decide)
    ((show (199 : ℕ) ∣ 1 + 397 by decide).trans hfactor)
  have hexcluded := (hres 199 (mem_pf hn.2.ne' (by norm_num) h199)
    (by decide) (by decide) (by decide) (by decide)).2
  exact (hexcluded (by decide)).elim

end

#print axioms OMA.check_w150

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H2_R1_H2_R1

theorem two_pow_add_one_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) : 2 ^ padicValNat 2 n + 1 ∣ n := by
  have hv : padicValNat 2 n = multiplicity 2 n := Nat.padicValNat_def
  have hn0 : n ≠ 0 := h.2.ne'
  have h2dvd : 2 ∣ n := by
    by_contra hnd
    have hz : padicValNat 2 n = 0 := hv.trans (multiplicity_eq_zero_of_not_dvd hnd)
    omega
  have h2m : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hd : 1 + 2 ^ n.factorization 2 ∣ 2 * n :=
    (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2m).trans
      (Dvd.intro 1 (by rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h, mul_one]))
  rw [Nat.factorization_def n Nat.prime_two, ← hv, add_comm 1] at hd
  have ho : Odd (2 ^ padicValNat 2 n + 1) :=
    ((by decide : Even (2 : ℕ)).pow_of_ne_zero (by omega)).add_one
  have hc : Nat.Coprime (2 ^ padicValNat 2 n + 1) 2 :=
    ((Nat.prime_two.coprime_iff_not_dvd).mpr
      (fun he => Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr he))).symm
  exact hc.dvd_of_dvd_mul_left hd

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    4096 ∣ n.factorization 53 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    3 ∣ n → 5 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 → p % 3 = 1 ∧ p % 5 ≠ 4) →
    (∀ d ∈ ([5, 7, 9, 13, 17, 19, 23, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 89, 97, 101, 103, 107, 109, 113, 127, 139, 149, 163, 179, 181, 191, 193, 197, 199, 223, 227, 229, 233, 241, 251, 257, 263, 269, 277, 293, 307, 311, 313, 331, 337, 347, 349, 359, 373, 379, 383, 389, 397] : List ℕ), ¬ d ∣ padicValNat 2 n) →
    ¬ 3 ∣ padicValNat 2 n →
    (∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n) → ¬ 8191 ∣ n →
    padicValNat 2 n % 16 = 2 →
    (∀ l : ℕ, l.Prime → l ∣ padicValNat 2 n → l = 2 ∨ l % 8 = 1 ∨ l % 8 = 3) →
    (∀ d ∈ ([401, 409, 419, 433, 449, 467, 491, 499, 521, 523, 563, 569, 577, 617, 619, 659, 673, 691, 739, 761, 787, 809, 811, 827, 859, 881, 883, 929, 937, 947, 971, 1009, 1033, 1049, 1051, 1097, 1123, 1129, 1163, 1187, 1201, 1217, 1249, 1259, 1289, 1297, 1307, 1361, 1409, 1427, 1451, 1481, 1489, 1571, 1579, 1601, 1609, 1619, 1627, 1657, 1667, 1697, 1699, 1721, 1747, 1753, 1777, 1787, 1811, 1867, 1889, 1931, 1987, 1993] : List ℕ), ¬ d ∣ padicValNat 2 n) →
    11 ∣ padicValNat 2 n → padicValNat 2 n ≤ A

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H2_R1_H2_R1_H1_R1

section


/-!
@OjusSinghal proved the 397-to-199 exclusion for 11 in `odd_sieve_extra`
(upstream PR #81300). This specializes that argument using the registered parent.

A factor 11 in the two-adic valuation gives the prime divisor 397 of `2^22+1`.
Only 53 may occur twice among the odd prime divisors. Thus 397 occurs once,
and its unitary divisor factor 398 forces 199 to divide the perfect number.
This contradicts the restriction on prime divisors congruent to four modulo five.
The proof uses `seed_dvd`, `fac_one`, `single_dvd` and `odd_dvd` from the
ancestor reduction and the two-power divisibility lemma credited to @lettucrisp.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1

set_option maxHeartbeats 1000000 in
theorem OMA.check_w151 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hS _ _ _ ha4 _ _ hres _ _ _ _ _ _ _ h11
  have ha : 0 < padicValNat 2 n := by omega
  have hpower : 1 + 2 ^ padicValNat 2 n ∣ n := by
    simpa only [Nat.add_comm] using OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H2_R1_H2_R1.two_pow_add_one_dvd hn ha
  have h397 : 397 ∈ n.primeFactors := by
    apply mem_pf hn.2.ne' (by norm_num)
    exact (show (397 : ℕ) ∣ 2 ^ (2 * 11) + 1 by decide).trans
      ((seed_dvd ha4 (by decide : 11 % 2 = 1) h11).trans hpower)
  have hfactor := single_dvd hn h397
  rw [fac_one hn.2.ne' hS h397 (by decide) (by decide), pow_one] at hfactor
  have h199 : 199 ∣ n := odd_dvd (by decide)
    ((show (199 : ℕ) ∣ 1 + 397 by decide).trans hfactor)
  have hexcluded := (hres 199 (mem_pf hn.2.ne' (by norm_num) h199)
    (by decide) (by decide) (by decide) (by decide)).2
  exact (hexcluded (by decide)).elim

end

#print axioms OMA.check_w151

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    4096 ∣ n.factorization 53 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    3 ∣ n → 5 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 → p % 3 = 1 ∧ p % 5 ≠ 4) →
    (∀ d ∈ ([5, 7, 9, 13, 17, 19, 23, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 89, 97, 101, 103, 107, 109, 113, 127, 139, 149, 163, 179, 181, 191, 193, 197, 199, 223, 227, 229, 233, 241, 251, 257, 263, 269, 277, 293, 307, 311, 313, 331, 337, 347, 349, 359, 373, 379, 383, 389, 397] : List ℕ), ¬ d ∣ padicValNat 2 n) →
    ¬ 3 ∣ padicValNat 2 n →
    (∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n) → ¬ 8191 ∣ n →
    padicValNat 2 n % 16 = 6 →
    (∀ l : ℕ, l.Prime → l ∣ padicValNat 2 n → l = 2 ∨ l % 8 = 1 ∨ l % 8 = 3) →
    (∀ d ∈ ([401, 409, 419, 433, 449, 467, 491, 499, 521, 523, 563, 569, 577, 617, 619, 659, 673, 691, 739, 761, 787, 809, 811, 827, 859, 881, 883, 929, 937, 947, 971, 1009, 1033, 1049, 1051, 1097, 1123, 1129, 1163, 1187, 1201, 1217, 1249, 1259, 1289, 1297, 1307, 1361, 1409, 1427, 1451, 1481, 1489, 1571, 1579, 1601, 1609, 1619, 1627, 1657, 1667, 1697, 1699, 1721, 1747, 1753, 1777, 1787, 1811, 1867, 1889, 1931, 1987, 1993] : List ℕ), ¬ d ∣ padicValNat 2 n) →
    11 ∣ padicValNat 2 n → padicValNat 2 n ≤ A

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H2_R1_H2_R1_H2_R1

section


/-!
@OjusSinghal proved the 397-to-199 exclusion for 11 in `odd_sieve_extra`
(upstream PR #81300). This specializes that argument using the registered parent.

A factor 11 in the two-adic valuation gives the prime divisor 397 of `2^22+1`.
Only 53 may occur twice among the odd prime divisors. Thus 397 occurs once,
and its unitary divisor factor 398 forces 199 to divide the perfect number.
This contradicts the restriction on prime divisors congruent to four modulo five.
The proof uses `seed_dvd`, `fac_one`, `single_dvd` and `odd_dvd` from the
ancestor reduction and the two-power divisibility lemma credited to @lettucrisp.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1

set_option maxHeartbeats 1000000 in
theorem OMA.check_w152 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hS _ _ _ ha4 _ _ hres _ _ _ _ _ _ _ h11
  have ha : 0 < padicValNat 2 n := by omega
  have hpower : 1 + 2 ^ padicValNat 2 n ∣ n := by
    simpa only [Nat.add_comm] using OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H2_R1_H2_R1.two_pow_add_one_dvd hn ha
  have h397 : 397 ∈ n.primeFactors := by
    apply mem_pf hn.2.ne' (by norm_num)
    exact (show (397 : ℕ) ∣ 2 ^ (2 * 11) + 1 by decide).trans
      ((seed_dvd ha4 (by decide : 11 % 2 = 1) h11).trans hpower)
  have hfactor := single_dvd hn h397
  rw [fac_one hn.2.ne' hS h397 (by decide) (by decide), pow_one] at hfactor
  have h199 : 199 ∣ n := odd_dvd (by decide)
    ((show (199 : ℕ) ∣ 1 + 397 by decide).trans hfactor)
  have hexcluded := (hres 199 (mem_pf hn.2.ne' (by norm_num) h199)
    (by decide) (by decide) (by decide) (by decide)).2
  exact (hexcluded (by decide)).elim

end

#print axioms OMA.check_w152

