import Mathlib

/-!
The sorted-prime representation and its prefix lemmas below are adapted from
the merged parent reduction by zianyan233 and its credited contributors,
`Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R1.H3.R1`,
blob f4cf37f724d078b215294ab1ff27356ea9f2f6ab. The initialization for the
thirteen-excess case and prefix gcd condition are developed here.
-/

namespace W9061584.Sorted

open Finset ArithmeticFunction

def LIMIT : ℕ := 10 ^ 21

lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ (e + 1)) = sigma 1 (p ^ e) * p + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', pow_zero, Finset.sum_mul]
  simp_rw [pow_succ]

lemma sigma_prime_pow_mul_pred_add_one {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero =>
    simp only [pow_zero, zero_add, pow_one, sigma_one_apply, Nat.divisors_one, sum_singleton,
      one_mul]
    have := hp.two_le; omega
  | succ e ih =>
    rw [sigma_prime_pow_succ hp, add_mul, one_mul, mul_right_comm, pow_succ]
    have h1 : sigma 1 (p ^ e) * (p - 1) * p + p = p ^ (e + 1) * p := by
      have : (sigma 1 (p ^ e) * (p - 1) + 1) * p = p ^ (e + 1) * p := congrArg (· * p) ih
      linarith
    have := hp.two_le; omega

lemma sigma_prime_pow_mul_pred_lt {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) < p ^ e * p := by
  have h := sigma_prime_pow_mul_pred_add_one hp e
  rw [pow_succ] at h
  omega

lemma sigma_prod_coprime {s : Finset ℕ} {f : ℕ → ℕ}
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b)) :
    sigma 1 (∏ a ∈ s, f a) = ∏ a ∈ s, sigma 1 (f a) := by
  classical
  revert hcop
  induction s using Finset.induction_on with
  | empty => intro _; simp [isMultiplicative_sigma.map_one]
  | @insert a s ha ih =>
    intro hcop
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hc : Nat.Coprime (f a) (∏ b ∈ s, f b) := by
      apply Nat.Coprime.prod_right
      intro b hb
      exact hcop a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (fun h => ha (h ▸ hb))
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, ih]
    intro x hx y hy hxy
    exact hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy


def powSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powSum p e * p + 1

lemma powSum_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) : powSum p e = sigma 1 (p ^ e) := by
  induction e with
  | zero => simp [powSum]
  | succ e ih => rw [powSum, ih, sigma_prime_pow_succ hp]


lemma sigma_deficient {n d : ℕ} (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hd : d ∣ n) (hlt : d < n) : sigma 1 d < 2 * d := by
  have hdef := hprim d (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
  unfold Nat.Deficient at hdef
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega


structure Problem (n : ℕ) : Prop where
  size : n < LIMIT
  abundant : n.Abundant
  primitive : ∀ d ∈ n.properDivisors, d.Deficient

lemma Problem.abund {n : ℕ} (h : Problem n) : 2 * n < sigma 1 n := by
  rw [sigma_one_apply]
  exact Nat.abundant_iff_sum_divisors.mp h.abundant


lemma sigma_list_prod {ps : List ℕ} (hnd : ps.Nodup) (hpr : ∀ p ∈ ps, Nat.Prime p) (f : ℕ → ℕ) :
    sigma 1 ((ps.map fun p => p ^ f p).prod) = (ps.map fun p => sigma 1 (p ^ f p)).prod := by
  rw [← List.prod_toFinset _ hnd, ← List.prod_toFinset _ hnd]
  apply sigma_prod_coprime
  intro p hp q hq hne
  exact ((Nat.coprime_primes (hpr p (List.mem_toFinset.mp hp))
    (hpr q (List.mem_toFinset.mp hq))).mpr hne).pow _ _

lemma pow_eq_one_mul {p e : ℕ} (h : 1 ≤ e) : p ^ e = p * p ^ (e - 1) := by
  conv_lhs => rw [show e = (e - 1) + 1 by omega]
  rw [pow_succ']



abbrev numProd (n : ℕ) (ps : List ℕ) : ℕ := (ps.map fun p => p ^ n.factorization p).prod
abbrev sigProd (n : ℕ) (ps : List ℕ) : ℕ := (ps.map fun p => sigma 1 (p ^ n.factorization p)).prod

structure Rest (n m : ℕ) (ps : List ℕ) : Prop where
  sorted : ps.Pairwise (· < ·)
  prime : ∀ p ∈ ps, p.Prime
  odd : ∀ p ∈ ps, Odd p
  exp : ∀ p ∈ ps, 1 ≤ n.factorization p
  free : ∀ p ∈ ps, ¬ p ∣ m
  eq_mul : n = m * numProd n ps

lemma numProd_pos {n : ℕ} {ps : List ℕ} (hprime : ∀ p ∈ ps, Nat.Prime p) :
    0 < numProd n ps := by
  induction ps with
  | nil => simp [numProd]
  | cons p ps ih =>
    simp only [numProd, List.map_cons, List.prod_cons]
    exact Nat.mul_pos (pow_pos (hprime p (by simp)).pos _)
      (ih fun q hq => hprime q (by simp [hq]))

lemma Rest.m_pos {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) (P : Problem n) : 0 < m := by
  have hh := P.abundant.pos
  rw [h.eq_mul] at hh
  exact Nat.pos_of_mul_pos_right hh

lemma Rest.m_dvd {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) : m ∣ n :=
  h.eq_mul ▸ dvd_mul_right m (numProd n ps)

lemma Rest.m_lt {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) (P : Problem n)
    (hne : ps ≠ []) : m < n := by
  cases ps with
  | nil => exact (hne rfl).elim
  | cons p ps =>
    have hp := h.prime p (by simp)
    have he := h.exp p (by simp)
    have hpos : 0 < numProd n ps := numProd_pos (fun q hq => h.prime q (by simp [hq]))
    have htwo : 2 ≤ p ^ n.factorization p * numProd n ps :=
      (hp.two_le.trans (Nat.le_self_pow (by omega) p)).trans (Nat.le_mul_of_pos_right _ hpos)
    calc m < m * (p ^ n.factorization p * numProd n ps) := by
           simpa using Nat.mul_lt_mul_of_pos_left (show 1 < _ by omega) (h.m_pos P)
         _ = n := h.eq_mul.symm

lemma Rest.deficient {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) (P : Problem n)
    (hne : ps ≠ []) : sigma 1 m < 2 * m :=
  sigma_deficient P.primitive h.m_dvd (h.m_lt P hne)

lemma Rest.sigma_mul_head {n m p : ℕ} {ps : List ℕ} (h : Rest n m (p :: ps)) (e : ℕ) :
    sigma 1 (m * p ^ e) = sigma 1 m * powSum p e := by
  have hp := h.prime p (by simp)
  have hcop := (hp.coprime_iff_not_dvd.mpr (h.free p (by simp))).symm.pow_right e
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, powSum_eq_sigma hp]

lemma Rest.push {n m p : ℕ} {ps : List ℕ} (h : Rest n m (p :: ps)) :
    Rest n (m * p ^ n.factorization p) ps := by
  have hpair := List.pairwise_cons.mp h.sorted
  refine ⟨hpair.2, fun q hq => h.prime q (by simp [hq]), fun q hq => h.odd q (by simp [hq]),
    fun q hq => h.exp q (by simp [hq]), ?_, ?_⟩
  · intro q hq hd
    have hqP := h.prime q (by simp [hq])
    rcases hqP.dvd_mul.mp hd with hqm | hqp
    · exact h.free q (by simp [hq]) hqm
    · have he := (Nat.prime_dvd_prime_iff_eq hqP (h.prime p (by simp))).mp
        (hqP.dvd_of_dvd_pow hqp)
      exact (hpair.1 q hq).ne he.symm
  · simpa only [numProd, List.map_cons, List.prod_cons, mul_assoc] using h.eq_mul

lemma Rest.sigma_eq {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) :
    sigma 1 n = sigma 1 m * sigProd n ps := by
  have hnd := h.sorted.imp Nat.ne_of_lt
  have hc : m.Coprime (numProd n ps) := by
    change m.Coprime ((ps.map fun p => p ^ n.factorization p).prod)
    rw [← List.prod_toFinset _ hnd]
    apply Nat.Coprime.prod_right
    intro p hp
    have hmem := List.mem_toFinset.mp hp
    exact (((h.prime p hmem).coprime_iff_not_dvd.mpr (h.free p hmem)).symm).pow_right _
  conv_lhs => rw [h.eq_mul]
  rw [isMultiplicative_sigma.map_mul_of_coprime hc]
  exact congrArg (sigma 1 m * ·) (sigma_list_prod hnd h.prime _)

lemma oddGap {p q : ℕ} (hp : Odd p) (hq : Odd q) (hlt : p < q) : p + 2 ≤ q := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  omega

lemma Rest.lower_next {n m p lo : ℕ} {ps : List ℕ}
    (h : Rest n m (p :: ps)) (hlo : lo ≤ p) : ∀ q ∈ ps, lo + 2 ≤ q := by
  intro q hq
  have hpq := (List.pairwise_cons.mp h.sorted).1 q hq
  exact (Nat.add_le_add_right hlo _).trans (oddGap (h.odd p (by simp)) (h.odd q (by simp [hq])) hpq)

lemma initialRest {n : ℕ} {ps : List ℕ} (P : Problem n) (ho : Odd n)
    (hs : n.primeFactors.sort = 3 :: ps) :
    Rest n (3 ^ n.factorization 3) ps := by
  have hsort : (3 :: ps).Pairwise (· < ·) :=
    hs ▸ List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  have hpair := List.pairwise_cons.mp hsort
  have hmem (p : ℕ) (hp : p ∈ ps) : p ∈ n.primeFactors := by
    rw [← Finset.mem_sort (r := (· ≤ ·)), hs]
    exact List.mem_cons_of_mem _ hp
  refine ⟨hpair.2, fun p hp => Nat.prime_of_mem_primeFactors (hmem p hp),
    fun p hp => ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hmem p hp)), ?_, ?_, ?_⟩
  · intro p hp
    have hq := hmem p hp
    exact (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd
      P.abundant.pos.ne' (Nat.dvd_of_mem_primeFactors hq)
  · intro p hp hd
    have hpp := Nat.prime_of_mem_primeFactors (hmem p hp)
    have h' := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).mp (hpp.dvd_of_dvd_pow hd)
    exact (hpair.1 p hp).ne h'.symm
  · have he := Nat.prod_primeFactors_pow_factorization P.abundant.pos.ne'
    rw [← Finset.sort_toFinset n.primeFactors (· ≤ ·),
      List.prod_toFinset _ (Finset.sort_nodup n.primeFactors (· ≤ ·)), hs] at he
    exact he



lemma sorted_three {n : ℕ} (ho : Odd n) (hn : n ≠ 0) (h3 : 3 ∣ n) :
    ∃ ps, n.primeFactors.sort = 3 :: ps := by
  have hmem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn⟩
  have hmem' : 3 ∈ n.primeFactors.sort := (Finset.mem_sort (r := (· ≤ ·))).mpr hmem
  cases hs : n.primeFactors.sort with
  | nil => simp [hs] at hmem'
  | cons p ps =>
    refine ⟨ps, ?_⟩
    have hP : p ∈ n.primeFactors := (Finset.mem_sort (r := (· ≤ ·))).mp (by simp [hs])
    have hp := Nat.prime_of_mem_primeFactors hP
    have hpo := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hP)
    have hlt : (p :: ps).Pairwise (· < ·) :=
      hs ▸ List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
    have hle : p ≤ 3 := by
      rw [hs] at hmem'
      rcases List.mem_cons.mp hmem' with he | hm
      · omega
      · exact ((List.pairwise_cons.mp hlt).1 3 hm).le
    obtain ⟨a, ha⟩ := hpo
    have he : p = 3 := by have := hp.two_le; omega
    simp [he]


theorem initial_state {n : ℕ} (P : Problem n) (ho : Odd n)
    (hc : n.primeFactors.card = 10) (he : 3 ≤ n.factorization 3) (h5 : ¬5 ∣ n) :
    ∃ ps : List ℕ, Rest n (3 ^ n.factorization 3) ps ∧ ps.length = 9 ∧ ∀ p ∈ ps, 7 ≤ p := by
  have h3 : 3 ∣ n := by
    by_contra h
    have hz := Nat.factorization_eq_zero_of_not_dvd h
    omega
  obtain ⟨ps,hs⟩ := sorted_three ho P.abundant.pos.ne' h3
  have rest := initialRest P ho hs
  refine ⟨ps,rest,?_,?_⟩
  · have hh := congrArg List.length hs
    simp [hc] at hh
    omega
  · intro p hp
    have hpair : (3 :: ps).Pairwise (· < ·) :=
      hs ▸ List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
    have hh := (List.pairwise_cons.mp hpair).1 p hp
    have hmem : p ∈ n.primeFactors := (Finset.mem_sort (r := (· ≤ ·))).mp (hs ▸ List.mem_cons_of_mem 3 hp)
    have hn5 : p ≠ 5 := by intro h; apply h5; simpa [h] using Nat.dvd_of_mem_primeFactors hmem
    obtain ⟨k,hk⟩ := rest.odd p hp
    omega

theorem Rest.gcd_dvd {n m E : ℕ} {ps : List ℕ} (h : Rest n m ps)
    (hE : sigma 1 n = 2*n+E) : Nat.gcd (sigma 1 m) (2*m) ∣ E := by
  have hS : Nat.gcd (sigma 1 m) (2*m) ∣ sigma 1 n := by
    rw [h.sigma_eq]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  have hA : Nat.gcd (sigma 1 m) (2*m) ∣ 2*n := by
    rw [h.eq_mul, ← Nat.mul_assoc];exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  rw [hE] at hS
  exact (Nat.dvd_add_right hA).mp hS

end W9061584.Sorted
