import FormalConjectures.ErdosProblems.«1052»
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push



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


open scoped BigOperators

namespace MathFleet.W36.Abundance

/-- One step of an elementary telescoping majorant for the odd-square factors. -/
theorem odd_square_step (x : ℚ) (hx : 0 < x) :
    (4 * x / (3 * x + 1)) * (1 + 1 / (2 * x + 1) ^ 2) ≤
      4 * (x + 1) / (3 * x + 4) := by
  have hd : 0 < (2 * x + 1) ^ 2 := by positivity
  have hleft : 0 < (3 * x + 1) * (2 * x + 1) ^ 2 := by positivity
  have hright : 0 < 3 * x + 4 := by positivity
  rw [one_add_div (ne_of_gt hd), div_mul_div_comm]
  apply (div_le_div_iff₀ hleft hright).2
  nlinarith [sq_nonneg x]

/-- The first `r` odd bases 3, 5, ..., 2r+1 have a rational majorant below 4/3. -/
theorem odd_square_prefix_bound (r : ℕ) :
    (∏ i ∈ Finset.range r, (1 + 1 / (2 * (i : ℚ) + 3) ^ 2)) ≤
      4 * ((r : ℚ) + 1) / (3 * (r : ℚ) + 4) := by
  induction r with
  | zero => norm_num
  | succ r ih =>
      rw [Finset.prod_range_succ]
      calc
        _ ≤ (4 * ((r : ℚ) + 1) / (3 * (r : ℚ) + 4)) *
            (1 + 1 / (2 * (r : ℚ) + 3) ^ 2) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
        _ ≤ 4 * ((r.succ : ℚ) + 1) / (3 * (r.succ : ℚ) + 4) := by
          convert odd_square_step ((r : ℚ) + 1) (by positivity) using 1 <;>
            push_cast <;> ring

/-- The majorant stays strictly below 4/3 for every finite prefix. -/
theorem odd_square_prefix_lt (r : ℕ) :
    (∏ i ∈ Finset.range r, (1 + 1 / (2 * (i : ℚ) + 3) ^ 2)) < 4 / 3 := by
  apply lt_of_le_of_lt (odd_square_prefix_bound r)
  apply (div_lt_div_iff₀ (by positivity : (0 : ℚ) < 3 * r + 4)
    (by norm_num : (0 : ℚ) < 3)).2
  nlinarith

/-- Any finite subproduct of the odd-square factors is below the same bound. -/
theorem odd_square_subproduct_lt (s : Finset ℕ) :
    (∏ i ∈ s, (1 + 1 / (2 * (i : ℚ) + 3) ^ 2)) < 4 / 3 := by
  have hs : s ⊆ Finset.range (s.sup id + 1) := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  apply lt_of_le_of_lt
    (Finset.prod_le_prod_of_subset_of_one_le hs (fun _ _ => by positivity) ?_)
    (odd_square_prefix_lt (s.sup id + 1))
  intro i _ _
  exact le_add_of_nonneg_right (by positivity)

/-- A finite set of distinct odd natural bases at least three has square-abundance below 4/3. -/
theorem odd_base_square_product_lt (s : Finset ℕ)
    (hodd : ∀ p ∈ s, Odd p) (hthree : ∀ p ∈ s, 3 ≤ p) :
    (∏ p ∈ s, (1 + 1 / (p : ℚ) ^ 2)) < 4 / 3 := by
  let g : ℕ → ℕ := fun p => (p - 3) / 2
  have hrepr (p : ℕ) (hp : p ∈ s) : 2 * g p + 3 = p := by
    have hp3 := hthree p hp
    obtain ⟨k, hk⟩ := hodd p hp
    dsimp [g]
    omega
  have hinj : Set.InjOn g s := by
    intro p hp q hq hpq
    have hp' := hrepr p hp
    have hq' := hrepr q hq
    omega
  have heq : (∏ i ∈ s.image g, (1 + 1 / (2 * (i : ℚ) + 3) ^ 2)) =
      ∏ p ∈ s, (1 + 1 / (p : ℚ) ^ 2) := by
    rw [Finset.prod_image hinj]
    apply Finset.prod_congr rfl
    intro p hp
    have hq : (2 : ℚ) * (g p : ℚ) + 3 = p := by exact_mod_cast hrepr p hp
    rw [hq]
  rw [← heq]
  exact odd_square_subproduct_lt (s.image g)

/-- Repeated odd prime-power components contribute strictly less than 4/3 in total.
The proof only needs distinct odd bases at least three; primality is not required. -/
theorem repeated_part_abundance_lt_four_thirds (s : Finset ℕ) (e : ℕ → ℕ)
    (hodd : ∀ p ∈ s, Odd p) (hthree : ∀ p ∈ s, 3 ≤ p)
    (hexp : ∀ p ∈ s, 2 ≤ e p) :
    (∏ p ∈ s, (1 + 1 / (p : ℚ) ^ e p)) < 4 / 3 := by
  apply lt_of_le_of_lt ?_ (odd_base_square_product_lt s hodd hthree)
  apply Finset.prod_le_prod (fun _ _ => by positivity)
  intro p hp
  have hp0 : (0 : ℚ) < p := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 3) (hthree p hp))
  have hp1 : (1 : ℚ) ≤ p := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 3) (hthree p hp))
  exact add_le_add (le_refl 1)
    (one_div_le_one_div_of_le (pow_pos hp0 2) (pow_le_pow_right₀ hp1 (hexp p hp)))

/-- Including a positive binary component still leaves the total abundance below two
if every odd component is repeated. This is a statement about the displayed product. -/
theorem binary_times_repeated_abundance_lt_two (s : Finset ℕ) (e : ℕ → ℕ) (a : ℕ)
    (ha : 0 < a) (hodd : ∀ p ∈ s, Odd p) (hthree : ∀ p ∈ s, 3 ≤ p)
    (hexp : ∀ p ∈ s, 2 ≤ e p) :
    (1 + 1 / (2 : ℚ) ^ a) * (∏ p ∈ s, (1 + 1 / (p : ℚ) ^ e p)) < 2 := by
  have habound : (2 : ℚ) ≤ 2 ^ a := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) ha
  have hb : (1 : ℚ) + 1 / 2 ^ a ≤ 3 / 2 := by
    have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) habound
    linarith
  calc
    _ < (1 + 1 / (2 : ℚ) ^ a) * (4 / 3) :=
      mul_lt_mul_of_pos_left (repeated_part_abundance_lt_four_thirds s e hodd hthree hexp)
        (by positivity)
    _ ≤ (3 / 2 : ℚ) * (4 / 3) := mul_le_mul_of_nonneg_right hb (by norm_num)
    _ = 2 := by norm_num

/-- A complete rational unitary-perfect balance requires an odd component of exponent one.
The connection from the upstream divisor definition to this balance is separate. -/
theorem exists_simple_component_of_rational_balance
    (s : Finset ℕ) (e : ℕ → ℕ) (a : ℕ) (ha : 0 < a)
    (hodd : ∀ p ∈ s, Odd p) (hthree : ∀ p ∈ s, 3 ≤ p)
    (hexp : ∀ p ∈ s, 1 ≤ e p)
    (hbalance : (1 + 1 / (2 : ℚ) ^ a) *
      (∏ p ∈ s, (1 + 1 / (p : ℚ) ^ e p)) = 2) :
    ∃ p ∈ s, e p = 1 := by
  by_contra h
  push Not at h
  have he2 : ∀ p ∈ s, 2 ≤ e p := by
    intro p hp
    have := hexp p hp
    have := h p hp
    omega
  have hlt := binary_times_repeated_abundance_lt_two s e a ha hodd hthree he2
  rw [hbalance] at hlt
  exact (lt_irrefl 2) hlt

end MathFleet.W36.Abundance

#print axioms MathFleet.W36.Abundance.odd_square_step
#print axioms MathFleet.W36.Abundance.odd_square_prefix_bound
#print axioms MathFleet.W36.Abundance.odd_square_prefix_lt
#print axioms MathFleet.W36.Abundance.odd_square_subproduct_lt
#print axioms MathFleet.W36.Abundance.odd_base_square_product_lt
#print axioms MathFleet.W36.Abundance.repeated_part_abundance_lt_four_thirds
#print axioms MathFleet.W36.Abundance.binary_times_repeated_abundance_lt_two
#print axioms MathFleet.W36.Abundance.exists_simple_component_of_rational_balance

namespace Erdos1052.W36

theorem odd_of_mem_primeFactors_erase_two {n p : ℕ}
    (hp : p ∈ n.primeFactors.erase 2) : Odd p :=
  (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).odd_of_ne_two
    (Finset.ne_of_mem_erase hp)

theorem three_le_of_mem_primeFactors_erase_two {n p : ℕ}
    (hp : p ∈ n.primeFactors.erase 2) : 3 ≤ p :=
  (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).odd_iff.mp
    (odd_of_mem_primeFactors_erase_two hp)

theorem binary_odd_decomposition_of_isUnitaryPerfect {n : ℕ} (hn : IsUnitaryPerfect n) :
    n = 2 ^ n.factorization 2 *
      ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by
  exact (Nat.prod_primeFactors_pow_factorization hn.2.ne').trans
    (Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p)
      (two_mem_primeFactors_of_isUnitaryPerfect hn)).symm

theorem div_binary_power_eq_odd_product {n : ℕ} (hn : IsUnitaryPerfect n) :
    n / 2 ^ n.factorization 2 = ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by
  exact (Nat.eq_div_of_mul_eq_right (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))
    (binary_odd_decomposition_of_isUnitaryPerfect hn).symm).symm

theorem odd_binary_quotient_of_isUnitaryPerfect {n : ℕ} (hn : IsUnitaryPerfect n) :
    Odd (n / 2 ^ n.factorization 2) := by
  rw [div_binary_power_eq_odd_product hn]
  apply Nat.Coprime.odd_of_left
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  exact (odd_of_mem_primeFactors_erase_two hp).pow.coprime_two_left

theorem pos_binary_quotient_of_isUnitaryPerfect {n : ℕ} (hn : IsUnitaryPerfect n) :
    0 < n / 2 ^ n.factorization 2 := by
  rw [div_binary_power_eq_odd_product hn]
  exact Finset.prod_pos fun p hp =>
    pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_of_mem_erase hp)) _

theorem rational_unitary_balance {n : ℕ} (hn : IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ n.factorization p)) = 2 := by
  have hnum : (∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p + 1)) = 2 * (n : ℚ) := by
    exact_mod_cast (isUnitaryPerfect_iff_prod_primeFactors.mp hn).2
  have hden : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = (n : ℚ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
  calc
    _ = ∏ p ∈ n.primeFactors,
        (((p : ℚ) ^ n.factorization p + 1) / (p : ℚ) ^ n.factorization p) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hp0 : (p : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      rw [one_add_div (pow_ne_zero _ hp0)]
    _ = (∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p + 1)) /
        (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) := by
      rw [Finset.prod_div_distrib]
    _ = 2 := by rw [hnum, hden, mul_div_cancel_right₀ _ hn0]

theorem rational_binary_odd_balance {n : ℕ} (hn : IsUnitaryPerfect n) :
    (1 + 1 / (2 : ℚ) ^ n.factorization 2) *
      (∏ p ∈ n.primeFactors.erase 2, (1 + 1 / (p : ℚ) ^ n.factorization p)) = 2 := by
  exact (Finset.mul_prod_erase n.primeFactors
    (fun p => 1 + 1 / (p : ℚ) ^ n.factorization p)
    (two_mem_primeFactors_of_isUnitaryPerfect hn)).trans (rational_unitary_balance hn)

/-- Every unitary perfect number has an odd prime divisor appearing to the first power. -/
theorem exists_odd_prime_factorization_eq_one {n : ℕ} (hn : IsUnitaryPerfect n) :
    ∃ p ∈ n.primeFactors, Odd p ∧ n.factorization p = 1 := by
  obtain ⟨p, hp, he⟩ := MathFleet.W36.Abundance.exists_simple_component_of_rational_balance
    (n.primeFactors.erase 2) n.factorization (n.factorization 2)
    (binary_exponent_pos_of_isUnitaryPerfect hn)
    (fun p hp => odd_of_mem_primeFactors_erase_two hp)
    (fun p hp => three_le_of_mem_primeFactors_erase_two hp)
    (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).factorization_pos_of_dvd
      hn.2.ne' (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hp)))
    (rational_binary_odd_balance hn)
  exact ⟨p, Finset.mem_of_mem_erase hp, odd_of_mem_primeFactors_erase_two hp, he⟩

end Erdos1052.W36

#print axioms Erdos1052.W36.binary_odd_decomposition_of_isUnitaryPerfect
#print axioms Erdos1052.W36.div_binary_power_eq_odd_product
#print axioms Erdos1052.W36.odd_binary_quotient_of_isUnitaryPerfect
#print axioms Erdos1052.W36.rational_binary_odd_balance
#print axioms Erdos1052.W36.exists_odd_prime_factorization_eq_one
