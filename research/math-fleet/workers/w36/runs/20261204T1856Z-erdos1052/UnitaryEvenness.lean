import FormalConjectures.ErdosProblems.«1052»
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic


/-!
Elementary unitary divisor identities for Erdős 1052.
No conjecture or sorry-bearing theorem from the upstream problem is used.
-/

namespace Erdos1052.W36

/-- All unitary divisors, including the number itself when it is positive. -/
def unitaryDivisors (n : ℕ) : Finset ℕ :=
  n.divisors.filter fun d => d.Coprime (n / d)

@[simp] theorem mem_unitaryDivisors {n d : ℕ} :
    d ∈ unitaryDivisors n ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [unitaryDivisors, Nat.mem_divisors, and_assoc]

theorem self_mem_unitaryDivisors {n : ℕ} (hn : 0 < n) :
    n ∈ unitaryDivisors n := by
  simp [hn.ne', Nat.div_self hn]

theorem properUnitaryDivisors_eq_erase {n : ℕ} (hn : 0 < n) :
    properUnitaryDivisors n = (unitaryDivisors n).erase n := by
  ext d
  simp only [properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico,
    Finset.mem_erase, mem_unitaryDivisors]
  constructor
  · rintro ⟨⟨hdpos, hdlt⟩, hdvd, hcop⟩
    exact ⟨ne_of_lt hdlt, hdvd, hn.ne', hcop⟩
  · rintro ⟨hdne, hdvd, hn0, hcop⟩
    have hdpos := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hdvd, hn0⟩)
    have hdle := Nat.le_of_dvd hn hdvd
    exact ⟨⟨hdpos, lt_of_le_of_ne hdle hdne⟩, hdvd, hcop⟩

theorem sum_unitaryDivisors_eq_sum_proper_add_self {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ unitaryDivisors n, d = (∑ d ∈ properUnitaryDivisors n, d) + n := by
  rw [properUnitaryDivisors_eq_erase hn]
  exact (Finset.sum_erase_add _ _ (self_mem_unitaryDivisors hn)).symm

theorem isUnitaryPerfect_iff_sum_unitaryDivisors {n : ℕ} :
    IsUnitaryPerfect n ↔ 0 < n ∧ ∑ d ∈ unitaryDivisors n, d = 2 * n := by
  constructor
  · rintro ⟨hsum, hn⟩
    refine ⟨hn, ?_⟩
    rw [sum_unitaryDivisors_eq_sum_proper_add_self hn, hsum, two_mul]
  · rintro ⟨hn, hsum⟩
    refine ⟨?_, hn⟩
    rw [sum_unitaryDivisors_eq_sum_proper_add_self hn, two_mul] at hsum
    exact Nat.add_right_cancel hsum

end Erdos1052.W36

#print axioms Erdos1052.W36.sum_unitaryDivisors_eq_sum_proper_add_self
#print axioms Erdos1052.W36.isUnitaryPerfect_iff_sum_unitaryDivisors

namespace Erdos1052.W36

theorem div_div_of_mem_unitaryDivisors {n d : ℕ} (hd : d ∈ unitaryDivisors n) :
    n / (n / d) = d := by
  obtain ⟨hdvd, hn0, _⟩ := mem_unitaryDivisors.mp hd
  exact Nat.div_div_self hdvd hn0

theorem div_mem_unitaryDivisors {n d : ℕ} (hd : d ∈ unitaryDivisors n) :
    n / d ∈ unitaryDivisors n := by
  obtain ⟨hdvd, hn0, hcop⟩ := mem_unitaryDivisors.mp hd
  refine mem_unitaryDivisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hn0, ?_⟩
  simpa [Nat.div_div_self hdvd hn0] using hcop.symm

theorem image_div_unitaryDivisors (n : ℕ) :
    (unitaryDivisors n).image (fun d => n / d) = unitaryDivisors n := by
  ext d
  constructor
  · rintro hd
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
    exact div_mem_unitaryDivisors he
  · intro hd
    exact Finset.mem_image.mpr
      ⟨n / d, div_mem_unitaryDivisors hd, div_div_of_mem_unitaryDivisors hd⟩

theorem sum_div_unitaryDivisors (n : ℕ) :
    ∑ d ∈ unitaryDivisors n, n / d = ∑ d ∈ unitaryDivisors n, d := by
  have hinj : Set.InjOn (fun d => n / d) (unitaryDivisors n) := by
    intro d hd e he hde
    have h := congrArg (fun x => n / x) hde
    simpa [div_div_of_mem_unitaryDivisors hd, div_div_of_mem_unitaryDivisors he] using h
  have h := Finset.sum_image (f := fun d : ℕ => d) hinj
  rw [image_div_unitaryDivisors] at h
  exact h.symm

theorem coprime_mul_div_mul_iff {a b d e : ℕ} (hab : a.Coprime b)
    (hd : d ∣ a) (he : e ∣ b) :
    (d * e).Coprime ((a * b) / (d * e)) ↔
      d.Coprime (a / d) ∧ e.Coprime (b / e) := by
  have hcross₁ : d.Coprime (b / e) :=
    (hab.coprime_dvd_left hd).coprime_dvd_right (Nat.div_dvd_of_dvd he)
  have hcross₂ : e.Coprime (a / d) :=
    (hab.symm.coprime_dvd_left he).coprime_dvd_right (Nat.div_dvd_of_dvd hd)
  rw [← Nat.div_mul_div_comm hd he]
  rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
  constructor
  · intro h
    exact ⟨h.1.1, h.2.2⟩
  · intro h
    exact ⟨⟨h.1, hcross₁⟩, ⟨hcross₂, h.2⟩⟩

open scoped Pointwise in
theorem unitaryDivisors_mul {a b : ℕ} (hab : a.Coprime b) :
    unitaryDivisors (a * b) =
      (unitaryDivisors a ×ˢ unitaryDivisors b).image (fun p => p.1 * p.2) := by
  ext k
  constructor
  · intro hk
    have hkmem : k ∈ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
      rw [← Finset.mul_def, ← Nat.divisors_mul]
      exact (Finset.mem_filter.mp hk).1
    obtain ⟨⟨d, e⟩, hde, rfl⟩ := Finset.mem_image.mp hkmem
    obtain ⟨hd, he⟩ := Finset.mem_product.mp hde
    have hc := (coprime_mul_div_mul_iff hab (Nat.mem_divisors.mp hd).1
      (Nat.mem_divisors.mp he).1).mp (Finset.mem_filter.mp hk).2
    exact Finset.mem_image.mpr ⟨(d, e), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hd, hc.1⟩, Finset.mem_filter.mpr ⟨he, hc.2⟩⟩, rfl⟩
  · intro hk
    obtain ⟨⟨d, e⟩, hde, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hd, he⟩ := Finset.mem_product.mp hde
    obtain ⟨hdvd, ha0, hdcop⟩ := mem_unitaryDivisors.mp hd
    obtain ⟨hevd, hb0, hecop⟩ := mem_unitaryDivisors.mp he
    exact mem_unitaryDivisors.mpr ⟨Nat.mul_dvd_mul hdvd hevd,
      mul_ne_zero ha0 hb0, (coprime_mul_div_mul_iff hab hdvd hevd).mpr ⟨hdcop, hecop⟩⟩

theorem sum_unitaryDivisors_mul {a b : ℕ} (hab : a.Coprime b) :
    ∑ d ∈ unitaryDivisors (a * b), d =
      (∑ d ∈ unitaryDivisors a, d) * ∑ e ∈ unitaryDivisors b, e := by
  rw [unitaryDivisors_mul hab, Finset.sum_image]
  · simp only [Finset.sum_product, Finset.sum_mul_sum]
  · intro p hp q hq hpq
    apply hab.mul_injOn_divisors ?_ ?_ hpq
    · exact Finset.mem_product.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1,
         (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1⟩
    · exact Finset.mem_product.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_product.mp hq).1).1,
         (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).1⟩

end Erdos1052.W36

#print axioms Erdos1052.W36.sum_div_unitaryDivisors
#print axioms Erdos1052.W36.sum_unitaryDivisors_mul

namespace Erdos1052.W36

theorem mem_unitaryDivisors_prime_pow {p k d : ℕ} (hp : p.Prime) :
    d ∈ unitaryDivisors (p ^ k) ↔ d = 1 ∨ d = p ^ k := by
  constructor
  · intro hd
    obtain ⟨hdvd, _, hcop⟩ := mem_unitaryDivisors.mp hd
    obtain ⟨i, hik, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    by_cases hi0 : i = 0
    · left
      simp [hi0]
    · have hik' : i = k := by
        by_contra hikne
        have hilt : i < k := lt_of_le_of_ne hik hikne
        rw [Nat.pow_div hik hp.pos,
          Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero hi0),
          Nat.coprime_pow_right_iff (Nat.sub_pos_of_lt hilt)] at hcop
        exact hp.ne_one ((Nat.coprime_self p).mp hcop)
      right
      rw [hik']
  · rintro (rfl | rfl)
    · exact mem_unitaryDivisors.mpr
        ⟨one_dvd _, pow_ne_zero _ hp.ne_zero, Nat.coprime_one_left _⟩
    · exact self_mem_unitaryDivisors (pow_pos hp.pos k)

theorem unitaryDivisors_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    unitaryDivisors (p ^ k) = {1, p ^ k} := by
  ext d
  simp [mem_unitaryDivisors_prime_pow hp]

theorem sum_unitaryDivisors_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    ∑ d ∈ unitaryDivisors (p ^ k), d = p ^ k + 1 := by
  have hpw : (1 : ℕ) ≠ p ^ k := ne_of_lt (Nat.one_lt_pow hk.ne' hp.one_lt)
  simp [unitaryDivisors_prime_pow hp k, hpw, Nat.add_comm]

theorem sum_unitaryDivisors_eq_prod_primeFactors {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ unitaryDivisors n, d = ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) := by
  have hone : (∑ d ∈ unitaryDivisors 1, d) = 1 := by
    decide
  have h := Nat.multiplicative_factorization (fun m => ∑ d ∈ unitaryDivisors m, d)
    (fun a b hab => sum_unitaryDivisors_mul hab) hone hn.ne'
  rw [Nat.prod_factorization_eq_prod_primeFactors] at h
  rw [h]
  apply Finset.prod_congr rfl
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  exact sum_unitaryDivisors_prime_pow hprime
    (hprime.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp))

theorem isUnitaryPerfect_iff_prod_primeFactors {n : ℕ} :
    IsUnitaryPerfect n ↔
      0 < n ∧ ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n := by
  rw [isUnitaryPerfect_iff_sum_unitaryDivisors]
  constructor
  · rintro ⟨hn, hsum⟩
    exact ⟨hn, (sum_unitaryDivisors_eq_prod_primeFactors hn).symm.trans hsum⟩
  · rintro ⟨hn, hprod⟩
    exact ⟨hn, (sum_unitaryDivisors_eq_prod_primeFactors hn).trans hprod⟩

end Erdos1052.W36

#print axioms Erdos1052.W36.sum_unitaryDivisors_prime_pow
#print axioms Erdos1052.W36.sum_unitaryDivisors_eq_prod_primeFactors
#print axioms Erdos1052.W36.isUnitaryPerfect_iff_prod_primeFactors

namespace Erdos1052.W36

/-- The complete prime-power components, viewed as a finset of natural numbers. -/
def primePowerComponents (n : ℕ) : Finset ℕ :=
  n.primeFactors.image fun p => p ^ n.factorization p

theorem primePowerComponent_injOn (n : ℕ) :
    Set.InjOn (fun p => p ^ n.factorization p) (n.primeFactors : Set ℕ) := by
  intro p hp q hq hpq
  change p ^ n.factorization p = q ^ n.factorization q at hpq
  have hpprime := Nat.prime_of_mem_primeFactors hp
  have hqprime := Nat.prime_of_mem_primeFactors hq
  have hpexp := hpprime.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp).2.2
    (Nat.dvd_of_mem_primeFactors hp)
  have hpdiv : p ∣ q ^ n.factorization q := by
    rw [← hpq]
    exact dvd_pow_self p hpexp.ne'
  exact ((Nat.dvd_prime hqprime).mp (hpprime.dvd_of_dvd_pow hpdiv)).resolve_left hpprime.ne_one

theorem card_primePowerComponents (n : ℕ) :
    (primePowerComponents n).card = n.primeFactors.card := by
  exact Finset.card_image_of_injOn (primePowerComponent_injOn n)

theorem one_lt_of_mem_primePowerComponents {n q : ℕ} (hq : q ∈ primePowerComponents n) :
    1 < q := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  have hprime := Nat.prime_of_mem_primeFactors hp
  exact Nat.one_lt_pow
    (hprime.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp).2.2
      (Nat.dvd_of_mem_primeFactors hp)).ne' hprime.one_lt

theorem pos_of_mem_primePowerComponents {n q : ℕ} (hq : q ∈ primePowerComponents n) :
    0 < q := lt_trans Nat.zero_lt_one (one_lt_of_mem_primePowerComponents hq)

theorem prod_primePowerComponents {n : ℕ} (hn : 0 < n) :
    ∏ q ∈ primePowerComponents n, q = n := by
  rw [primePowerComponents, Finset.prod_image (primePowerComponent_injOn n)]
  exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm

theorem prod_succ_primePowerComponents (n : ℕ) :
    ∏ q ∈ primePowerComponents n, (q + 1) =
      ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) := by
  rw [primePowerComponents, Finset.prod_image (primePowerComponent_injOn n)]

theorem isUnitaryPerfect_iff_primePowerComponents {n : ℕ} :
    IsUnitaryPerfect n ↔ 0 < n ∧
      ∏ q ∈ primePowerComponents n, (q + 1) = 2 * ∏ q ∈ primePowerComponents n, q := by
  rw [isUnitaryPerfect_iff_prod_primeFactors]
  constructor
  · rintro ⟨hn, heq⟩
    refine ⟨hn, ?_⟩
    simpa only [prod_succ_primePowerComponents, prod_primePowerComponents hn] using heq
  · rintro ⟨hn, heq⟩
    refine ⟨hn, ?_⟩
    simpa only [prod_succ_primePowerComponents, prod_primePowerComponents hn] using heq

theorem primePowerComponents_injOn :
    Set.InjOn primePowerComponents {n : ℕ | 0 < n} := by
  intro m hm n hn hmn
  calc
    m = ∏ q ∈ primePowerComponents m, q := (prod_primePowerComponents hm).symm
    _ = ∏ q ∈ primePowerComponents n, q := by rw [hmn]
    _ = n := prod_primePowerComponents hn

end Erdos1052.W36

#print axioms Erdos1052.W36.primePowerComponent_injOn
#print axioms Erdos1052.W36.isUnitaryPerfect_iff_primePowerComponents
#print axioms Erdos1052.W36.primePowerComponents_injOn


/-
Binary budget for the full prime-power balance of a unitary perfect number.
This is a helper theorem; it does not bound the binary exponent.
-/

namespace UnitaryPerfectResearch

open Finset

theorem two_pow_card_dvd_successor_prod (s : Finset ℕ)
    (hodd : ∀ q ∈ s, Odd q) :
    2 ^ s.card ∣ ∏ q ∈ s, (q + 1) := by
  have h := Finset.prod_dvd_prod_of_dvd (s := s) (fun _ : ℕ => 2)
    (fun q => q + 1) (fun q hq => by
      obtain ⟨k, hk⟩ := hodd q hq
      exact ⟨k + 1, by omega⟩)
  simpa using h

theorem component_count_le_binary_budget (s : Finset ℕ) (a : ℕ)
    (hodd : ∀ q ∈ s, Odd q)
    (hbalance : (2 ^ a + 1) * (∏ q ∈ s, (q + 1)) =
      2 ^ (a + 1) * ∏ q ∈ s, q) :
    s.card ≤ a + 1 := by
  have hdiv : 2 ^ s.card ∣ 2 ^ (a + 1) * ∏ q ∈ s, q := by
    rw [← hbalance]
    exact dvd_mul_of_dvd_right (two_pow_card_dvd_successor_prod s hodd) _
  have hcop : (2 ^ s.card).Coprime (∏ q ∈ s, q) := by
    apply Nat.Coprime.pow_left
    exact Nat.coprime_prod_right_iff.mpr fun q hq => (hodd q hq).coprime_two_left
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2 : ℕ))).mp
    (hcop.dvd_mul_right.mp hdiv)

theorem binary_successor_dvd_odd_product (s : Finset ℕ) (a : ℕ)
    (ha : 0 < a)
    (hbalance : (2 ^ a + 1) * (∏ q ∈ s, (q + 1)) =
      2 ^ (a + 1) * ∏ q ∈ s, q) :
    2 ^ a + 1 ∣ ∏ q ∈ s, q := by
  have hdiv : 2 ^ a + 1 ∣ 2 ^ (a + 1) * ∏ q ∈ s, q := by
    rw [← hbalance]
    exact dvd_mul_right _ _
  have hodd : Odd (2 ^ a + 1) := by
    have heven : Even (2 ^ a) := by
      apply even_iff_two_dvd.mpr
      exact dvd_pow_self 2 (Nat.ne_of_gt ha)
    exact heven.add_odd (by decide : Odd (1 : ℕ))
  exact (hodd.coprime_two_right.pow_right (a + 1)).dvd_mul_left.mp hdiv

end UnitaryPerfectResearch

#print axioms UnitaryPerfectResearch.two_pow_card_dvd_successor_prod
#print axioms UnitaryPerfectResearch.component_count_le_binary_budget
#print axioms UnitaryPerfectResearch.binary_successor_dvd_odd_product

namespace Erdos1052.W36

theorem not_isUnitaryPerfect_one : ¬ IsUnitaryPerfect 1 := by
  simp [IsUnitaryPerfect, properUnitaryDivisors]

theorem two_le_card_primePowerComponents_of_isUnitaryPerfect {n : ℕ}
    (hn : IsUnitaryPerfect n) : 2 ≤ (primePowerComponents n).card := by
  have hbalance := (isUnitaryPerfect_iff_primePowerComponents.mp hn).2
  by_contra hcard
  have hle : (primePowerComponents n).card ≤ 1 := by omega
  by_cases hzero : (primePowerComponents n).card = 0
  · have hempty := Finset.card_eq_zero.mp hzero
    simp [hempty] at hbalance
  · have hone : (primePowerComponents n).card = 1 := by omega
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hone
    have hqmem : q ∈ primePowerComponents n := by simp [hq]
    have hq1 := one_lt_of_mem_primePowerComponents hqmem
    rw [hq] at hbalance
    simp only [Finset.prod_singleton] at hbalance
    omega

theorem even_of_isUnitaryPerfect_independent {n : ℕ} (hn : IsUnitaryPerfect n) :
    Even n := by
  by_contra hneven
  have hnodd : Odd n := Nat.not_even_iff_odd.mp hneven
  have hodd : ∀ q ∈ primePowerComponents n, Odd q := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hpne : p ≠ 2 := by
      intro hp2
      exact hnodd.not_two_dvd_nat (hp2 ▸ Nat.dvd_of_mem_primeFactors hp)
    exact (hpprime.odd_of_ne_two hpne).pow
  have hdiv : 2 ^ (primePowerComponents n).card ∣ 2 * n := by
    have h := UnitaryPerfectResearch.two_pow_card_dvd_successor_prod
      (primePowerComponents n) hodd
    rw [(isUnitaryPerfect_iff_primePowerComponents.mp hn).2,
      prod_primePowerComponents hn.2] at h
    exact h
  have hcop : (2 ^ (primePowerComponents n).card).Coprime n :=
    hnodd.coprime_two_left.pow_left _
  have hdiv2 : 2 ^ (primePowerComponents n).card ∣ 2 ^ 1 := by
    simpa using hcop.dvd_mul_right.mp hdiv
  have hle := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2 : ℕ))).mp hdiv2
  have htwo := two_le_card_primePowerComponents_of_isUnitaryPerfect hn
  omega

theorem two_mem_primeFactors_of_isUnitaryPerfect {n : ℕ} (hn : IsUnitaryPerfect n) :
    2 ∈ n.primeFactors := by
  exact Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, (even_of_isUnitaryPerfect_independent hn).two_dvd, hn.2.ne'⟩

theorem binary_exponent_pos_of_isUnitaryPerfect {n : ℕ} (hn : IsUnitaryPerfect n) :
    0 < n.factorization 2 :=
  Nat.prime_two.factorization_pos_of_dvd hn.2.ne'
    (even_of_isUnitaryPerfect_independent hn).two_dvd

end Erdos1052.W36

#print axioms Erdos1052.W36.not_isUnitaryPerfect_one
#print axioms Erdos1052.W36.two_le_card_primePowerComponents_of_isUnitaryPerfect
#print axioms Erdos1052.W36.even_of_isUnitaryPerfect_independent
#print axioms Erdos1052.W36.binary_exponent_pos_of_isUnitaryPerfect
