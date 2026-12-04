import FormalConjectures.ErdosProblems.«1052»
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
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


open scoped BigOperators

namespace MathFleet.W36

/-- The elementary product form of the union bound. -/
theorem one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf0 : ∀ q ∈ s, 0 ≤ f q) (hf1 : ∀ q ∈ s, f q ≤ 1) :
    1 - ∑ q ∈ s, (1 - f q) ≤ ∏ q ∈ s, f q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have ha0 := hf0 a (Finset.mem_insert_self a s)
      have ha1 := hf1 a (Finset.mem_insert_self a s)
      have h0 : ∀ q ∈ s, 0 ≤ f q := fun q hq => hf0 q (Finset.mem_insert_of_mem hq)
      have h1 : ∀ q ∈ s, f q ≤ 1 := fun q hq => hf1 q (Finset.mem_insert_of_mem hq)
      have hi := ih h0 h1
      have hsum : 0 ≤ ∑ q ∈ s, (1 - f q) :=
        Finset.sum_nonneg fun q hq => sub_nonneg.mpr (h1 q hq)
      have hmul := mul_le_mul_of_nonneg_left hi ha0
      have herr := mul_nonneg (sub_nonneg.mpr ha1) hsum
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      nlinarith

theorem prod_nat_lt_prod_succ {s : Finset ℕ} (hs : s.Nonempty)
    (hpos : ∀ q ∈ s, 0 < q) :
    ∏ q ∈ s, q < ∏ q ∈ s, (q + 1) := by
  exact Finset.prod_lt_prod_of_nonempty hpos (fun q _ => Nat.lt_succ_self q) hs

/-- A rational product with a fixed nontrivial ratio has a small denominator. -/
theorem exists_small_factor {A B k : ℕ} {s : Finset ℕ}
    (hAB : A < B) (hcard : s.card ≤ k)
    (heq : A * (∏ q ∈ s, (q + 1)) = B * (∏ q ∈ s, q)) :
    ∃ q ∈ s, q < B * k := by
  have hB : (0 : ℚ) < B := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le A) hAB)
  have hD : (0 : ℚ) < (B : ℚ) * k + 1 := by positivity
  have heqQ : (A : ℚ) * (∏ q ∈ s, ((q : ℚ) + 1)) =
      B * (∏ q ∈ s, (q : ℚ)) := by
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one] using
      congrArg (fun n : ℕ => (n : ℚ)) heq
  have hprod : (∏ q ∈ s, (q : ℚ) / (q + 1)) = (A : ℚ) / B := by
    rw [Finset.prod_div_distrib]
    apply (div_eq_div_iff (ne_of_gt (Finset.prod_pos (fun q _ => by positivity)))
      (ne_of_gt hB)).2
    nlinarith [heqQ]
  have hunion := one_sub_sum_le_prod s (fun q : ℕ => (q : ℚ) / (q + 1))
    (fun q _ => by positivity)
    (fun q _ => (div_le_one (by positivity)).2 (by linarith))
  rw [hprod] at hunion
  by_contra hnone
  push Not at hnone
  have hterm (q : ℕ) (hq : q ∈ s) :
      (1 : ℚ) - q / (q + 1) ≤ 1 / ((B : ℚ) * k + 1) := by
    have hq : (B : ℚ) * k ≤ q := by exact_mod_cast hnone q hq
    have hidentity : (1 : ℚ) - q / (q + 1) = 1 / (q + 1) := by
      field_simp; ring
    rw [hidentity]
    exact one_div_le_one_div_of_le hD (by linarith)
  have hsum : (∑ q ∈ s, ((1 : ℚ) - q / (q + 1))) ≤
      (k : ℚ) / ((B : ℚ) * k + 1) := by
    calc
      _ ≤ ∑ _q ∈ s, (1 : ℚ) / ((B : ℚ) * k + 1) := Finset.sum_le_sum hterm
      _ = (s.card : ℚ) * (1 / ((B : ℚ) * k + 1)) := by simp
      _ ≤ (k : ℚ) / ((B : ℚ) * k + 1) := by
        have hc : (s.card : ℚ) ≤ k := by exact_mod_cast hcard
        simpa [div_eq_mul_inv] using
          mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (1 : ℚ) / ((B : ℚ) * k + 1))
  have hstrict : (k : ℚ) / ((B : ℚ) * k + 1) < 1 / B := by
    apply (div_lt_div_iff₀ hD hB).2
    nlinarith
  have hgap : (A : ℚ) / B ≤ 1 - 1 / B := by
    apply (div_le_iff₀ hB).2
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hB)]
    have hab1 : A + 1 ≤ B := hAB
    have habQ : (A : ℚ) + 1 ≤ B := by exact_mod_cast hab1
    linarith
  linarith

#print axioms one_sub_sum_le_prod
#print axioms prod_nat_lt_prod_succ
#print axioms exists_small_factor

/-- If the numerator is at least the denominator, every positive-factor solution is empty. -/
theorem eq_empty_of_product_eq_of_le {A B : ℕ} {s : Finset ℕ}
    (hA : 0 < A) (hBA : B ≤ A) (hpos : ∀ q ∈ s, 0 < q)
    (heq : A * (∏ q ∈ s, (q + 1)) = B * (∏ q ∈ s, q)) : s = ∅ := by
  by_contra hs
  have hp := prod_nat_lt_prod_succ (Finset.nonempty_iff_ne_empty.mpr hs) hpos
  have hlt := Nat.mul_lt_mul_of_pos_left hp hA
  have hle := Nat.mul_le_mul_right (∏ q ∈ s, q) hBA
  nlinarith

/-- Finite sets of positive factors representing a fixed rational product, with a size bound. -/
def ProductSolutions (A B k : ℕ) : Set (Finset ℕ) :=
  {s | s.card ≤ k ∧ (∀ q ∈ s, 0 < q) ∧
    A * (∏ q ∈ s, (q + 1)) = B * (∏ q ∈ s, q)}

/-- A fixed rational product admits only finitely many positive-factor sets of bounded size. -/
theorem finite_product_solutions : ∀ k A B : ℕ, 0 < A → (ProductSolutions A B k).Finite := by
  classical
  intro k
  induction k with
  | zero =>
      intro A B hA
      refine (Set.finite_singleton (∅ : Finset ℕ)).subset ?_
      intro s hs
      have hc : s.card = 0 := Nat.eq_zero_of_le_zero hs.1
      simpa only [Set.mem_singleton_iff] using Finset.card_eq_zero.mp hc
  | succ k ih =>
      intro A B hA
      by_cases hAB : A < B
      · have hfinite :
            (⋃ q ∈ Set.Iio (B * (k + 1)),
              (fun t : Finset ℕ => insert q t) ''
                ProductSolutions (A * (q + 1)) (B * q) k).Finite := by
          apply (Set.finite_Iio (B * (k + 1))).biUnion
          intro q hq
          exact (ih (A * (q + 1)) (B * q) (by positivity)).image _
        refine hfinite.subset ?_
        intro s hs
        obtain ⟨q, hq, hsmall⟩ := exists_small_factor hAB hs.1 hs.2.2
        apply Set.mem_iUnion_of_mem q
        apply Set.mem_iUnion_of_mem hsmall
        refine ⟨s.erase q, ?_, Finset.insert_erase hq⟩
        refine ⟨?_, ?_, ?_⟩
        · exact Nat.le_of_lt_succ ((Finset.card_erase_lt_of_mem hq).trans_le hs.1)
        · exact fun r hr => hs.2.1 r (Finset.mem_of_mem_erase hr)
        · have heq := hs.2.2
          rw [← Finset.insert_erase hq] at heq
          simp only [Finset.prod_insert (Finset.notMem_erase q s)] at heq
          simpa only [Nat.mul_assoc] using heq
      · refine (Set.finite_singleton (∅ : Finset ℕ)).subset ?_
        intro s hs
        exact eq_empty_of_product_eq_of_le hA (Nat.le_of_not_gt hAB) hs.2.1 hs.2.2

#print axioms eq_empty_of_product_eq_of_le
#print axioms finite_product_solutions

/-- The products themselves form a finite set under the same cardinality restriction. -/
theorem finite_solution_products (k A B : ℕ) (hA : 0 < A) :
    ((fun s : Finset ℕ => ∏ q ∈ s, q) '' ProductSolutions A B k).Finite :=
  (finite_product_solutions k A B hA).image _

#print axioms finite_solution_products

end MathFleet.W36


namespace Erdos1052.W36

/-- With a fixed bound on the number of prime factors, only finitely many unitary
perfect numbers exist. This is not a uniform bound on that number. -/
theorem finite_unitaryPerfect_primeFactor_card_le (k : ℕ) :
    {n : ℕ | IsUnitaryPerfect n ∧ n.primeFactors.card ≤ k}.Finite := by
  refine (MathFleet.W36.finite_solution_products k 1 2 (by decide)).subset ?_
  intro n hn
  obtain ⟨hperfect, hcard⟩ := hn
  refine ⟨primePowerComponents n, ?_, prod_primePowerComponents hperfect.2⟩
  refine ⟨?_, ?_, ?_⟩
  · rwa [card_primePowerComponents]
  · exact fun q hq => pos_of_mem_primePowerComponents hq
  · simpa only [one_mul] using (isUnitaryPerfect_iff_primePowerComponents.mp hperfect).2

/-- A genuinely uniform prime-factor bound would settle the full finiteness target. -/
theorem finite_unitaryPerfect_of_uniform_primeFactor_bound (k : ℕ)
    (hbound : ∀ n : ℕ, IsUnitaryPerfect n → n.primeFactors.card ≤ k) :
    {n : ℕ | IsUnitaryPerfect n}.Finite := by
  refine (finite_unitaryPerfect_primeFactor_card_le k).subset ?_
  intro n hn
  exact ⟨hn, hbound n hn⟩

/-- The exact remaining obstruction: finiteness is equivalent to a uniform bound
on the number of distinct prime factors. Neither side is asserted unconditionally. -/
theorem finite_unitaryPerfect_iff_uniform_primeFactor_bound :
    {n : ℕ | IsUnitaryPerfect n}.Finite ↔
      ∃ k : ℕ, ∀ n : ℕ, IsUnitaryPerfect n → n.primeFactors.card ≤ k := by
  constructor
  · intro hf
    obtain ⟨k, hk⟩ := (hf.image (fun n : ℕ => n.primeFactors.card)).bddAbove
    exact ⟨k, fun n hn => hk ⟨n, hn, rfl⟩⟩
  · rintro ⟨k, hk⟩
    exact finite_unitaryPerfect_of_uniform_primeFactor_bound k hk

end Erdos1052.W36

#print axioms Erdos1052.W36.finite_unitaryPerfect_primeFactor_card_le
#print axioms Erdos1052.W36.finite_unitaryPerfect_of_uniform_primeFactor_bound
#print axioms Erdos1052.W36.finite_unitaryPerfect_iff_uniform_primeFactor_bound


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

end Erdos1052.W36

namespace UnitaryPerfectResearch

/-- Odd factor sets satisfying the complete balance equation at a fixed binary exponent. -/
def OddFactorSolutions (a : ℕ) : Set (Finset ℕ) :=
  {s | (∀ q ∈ s, Odd q) ∧
    (2 ^ a + 1) * (∏ q ∈ s, (q + 1)) =
      2 ^ (a + 1) * (∏ q ∈ s, q)}

/-- For each fixed binary exponent, only finitely many odd factor sets balance. -/
theorem finite_odd_factor_solutions (a : ℕ) : (OddFactorSolutions a).Finite := by
  refine (MathFleet.W36.finite_product_solutions (a + 1)
    (2 ^ a + 1) (2 ^ (a + 1)) (by positivity)).subset ?_
  intro s hs
  exact ⟨component_count_le_binary_budget s a hs.1 hs.2,
    fun q hq => (hs.1 q hq).pos, hs.2⟩

/-- The natural numbers represented by balanced odd factors at one fixed binary exponent. -/
def BinaryBalanceNumbers (a : ℕ) : Set ℕ :=
  (fun s : Finset ℕ => 2 ^ a * (∏ q ∈ s, q)) '' OddFactorSolutions a

theorem finite_binary_balance_numbers (a : ℕ) : (BinaryBalanceNumbers a).Finite :=
  (finite_odd_factor_solutions a).image _

/-- Explicit existential form of finiteness at one fixed binary exponent. -/
theorem finite_fixed_binary_exponent (a : ℕ) :
    {n : ℕ | ∃ s : Finset ℕ,
      (∀ q ∈ s, Odd q) ∧
      (2 ^ a + 1) * (∏ q ∈ s, (q + 1)) =
        2 ^ (a + 1) * (∏ q ∈ s, q) ∧
      n = 2 ^ a * (∏ q ∈ s, q)}.Finite := by
  refine (finite_binary_balance_numbers a).subset ?_
  rintro n ⟨s, hodd, hbalance, rfl⟩
  exact ⟨s, ⟨hodd, hbalance⟩, rfl⟩

/-- Uniform finiteness when the binary exponent ranges over a fixed bounded interval. -/
theorem finite_bounded_binary_exponent (A : ℕ) :
    {n : ℕ | ∃ a ≤ A, ∃ s : Finset ℕ,
      (∀ q ∈ s, Odd q) ∧
      (2 ^ a + 1) * (∏ q ∈ s, (q + 1)) =
        2 ^ (a + 1) * (∏ q ∈ s, q) ∧
      n = 2 ^ a * (∏ q ∈ s, q)}.Finite := by
  have hf : (⋃ a ∈ Set.Iic A, BinaryBalanceNumbers a).Finite :=
    (Set.finite_Iic A).biUnion fun a _ => finite_binary_balance_numbers a
  refine hf.subset ?_
  rintro n ⟨a, ha, s, hodd, hbalance, rfl⟩
  apply Set.mem_iUnion_of_mem a
  apply Set.mem_iUnion_of_mem ha
  exact ⟨s, ⟨hodd, hbalance⟩, rfl⟩

end UnitaryPerfectResearch

#print axioms UnitaryPerfectResearch.finite_odd_factor_solutions
#print axioms UnitaryPerfectResearch.finite_binary_balance_numbers
#print axioms UnitaryPerfectResearch.finite_fixed_binary_exponent
#print axioms UnitaryPerfectResearch.finite_bounded_binary_exponent

namespace Erdos1052.W36

/-- The complete prime-power components corresponding to the odd prime divisors. -/
def oddPrimePowerComponents (n : ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).image fun p => p ^ n.factorization p

theorem primePowerComponent_injOn_erase_two (n : ℕ) :
    Set.InjOn (fun p => p ^ n.factorization p) (n.primeFactors.erase 2 : Set ℕ) := by
  intro p hp q hq hpq
  exact primePowerComponent_injOn n (Finset.mem_of_mem_erase hp)
    (Finset.mem_of_mem_erase hq) hpq

theorem card_oddPrimePowerComponents (n : ℕ) :
    (oddPrimePowerComponents n).card = (n.primeFactors.erase 2).card :=
  Finset.card_image_of_injOn (primePowerComponent_injOn_erase_two n)

theorem odd_of_mem_oddPrimePowerComponents {n q : ℕ}
    (hq : q ∈ oddPrimePowerComponents n) : Odd q := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  exact (odd_of_mem_primeFactors_erase_two hp).pow

theorem prod_oddPrimePowerComponents (n : ℕ) :
    ∏ q ∈ oddPrimePowerComponents n, q =
      ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by
  rw [oddPrimePowerComponents, Finset.prod_image (primePowerComponent_injOn_erase_two n)]

theorem prod_succ_oddPrimePowerComponents (n : ℕ) :
    ∏ q ∈ oddPrimePowerComponents n, (q + 1) =
      ∏ p ∈ n.primeFactors.erase 2, (p ^ n.factorization p + 1) := by
  rw [oddPrimePowerComponents, Finset.prod_image (primePowerComponent_injOn_erase_two n)]

theorem card_primeFactors_eq_oddComponents_add_one {n : ℕ} (hn : IsUnitaryPerfect n) :
    n.primeFactors.card = (oddPrimePowerComponents n).card + 1 := by
  rw [card_oddPrimePowerComponents]
  exact (Finset.card_erase_add_one (two_mem_primeFactors_of_isUnitaryPerfect hn)).symm

theorem binary_odd_component_decomposition {n : ℕ} (hn : IsUnitaryPerfect n) :
    n = 2 ^ n.factorization 2 * ∏ q ∈ oddPrimePowerComponents n, q := by
  rw [prod_oddPrimePowerComponents]
  exact binary_odd_decomposition_of_isUnitaryPerfect hn

theorem oddPrimePowerComponents_balance {n : ℕ} (hn : IsUnitaryPerfect n) :
    (2 ^ n.factorization 2 + 1) * (∏ q ∈ oddPrimePowerComponents n, (q + 1)) =
      2 ^ (n.factorization 2 + 1) * ∏ q ∈ oddPrimePowerComponents n, q := by
  calc
    _ = ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) := by
      rw [prod_succ_oddPrimePowerComponents]
      exact Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p + 1)
        (two_mem_primeFactors_of_isUnitaryPerfect hn)
    _ = 2 * n := (isUnitaryPerfect_iff_prod_primeFactors.mp hn).2
    _ = 2 * (2 ^ n.factorization 2 * ∏ q ∈ oddPrimePowerComponents n, q) :=
      congrArg (fun x : ℕ => 2 * x) (binary_odd_component_decomposition hn)
    _ = _ := by rw [pow_succ]; ac_rfl

theorem oddComponents_mem_oddFactorSolutions {n : ℕ} (hn : IsUnitaryPerfect n) :
    oddPrimePowerComponents n ∈ UnitaryPerfectResearch.OddFactorSolutions (n.factorization 2) :=
  ⟨fun _q hq => odd_of_mem_oddPrimePowerComponents hq, oddPrimePowerComponents_balance hn⟩

theorem mem_binaryBalanceNumbers_of_isUnitaryPerfect {n : ℕ} (hn : IsUnitaryPerfect n) :
    n ∈ UnitaryPerfectResearch.BinaryBalanceNumbers (n.factorization 2) :=
  ⟨oddPrimePowerComponents n, oddComponents_mem_oddFactorSolutions hn,
    (binary_odd_component_decomposition hn).symm⟩

theorem card_oddComponents_le_binary_exponent_add_one {n : ℕ} (hn : IsUnitaryPerfect n) :
    (oddPrimePowerComponents n).card ≤ n.factorization 2 + 1 :=
  UnitaryPerfectResearch.component_count_le_binary_budget (oddPrimePowerComponents n)
    (n.factorization 2) (fun _q hq => odd_of_mem_oddPrimePowerComponents hq)
    (oddPrimePowerComponents_balance hn)

theorem primeFactor_card_le_binary_exponent_add_two {n : ℕ} (hn : IsUnitaryPerfect n) :
    n.primeFactors.card ≤ n.factorization 2 + 2 := by
  rw [card_primeFactors_eq_oddComponents_add_one hn]
  have h := card_oddComponents_le_binary_exponent_add_one hn
  omega

/-- Bounded binary exponent gives a finite set for the exact upstream definition. -/
theorem finite_unitaryPerfect_binary_exponent_le (A : ℕ) :
    {n : ℕ | IsUnitaryPerfect n ∧ n.factorization 2 ≤ A}.Finite := by
  refine (finite_unitaryPerfect_primeFactor_card_le (A + 2)).subset ?_
  rintro n ⟨hn, hA⟩
  exact ⟨hn, (primeFactor_card_le_binary_exponent_add_two hn).trans
    (Nat.add_le_add_right hA 2)⟩

theorem finite_unitaryPerfect_binary_exponent_eq (a : ℕ) :
    {n : ℕ | IsUnitaryPerfect n ∧ n.factorization 2 = a}.Finite := by
  refine (finite_unitaryPerfect_binary_exponent_le a).subset ?_
  rintro n ⟨hn, ha⟩
  exact ⟨hn, ha.le⟩

theorem finite_unitaryPerfect_of_uniform_binary_exponent_bound (A : ℕ)
    (hbound : ∀ n : ℕ, IsUnitaryPerfect n → n.factorization 2 ≤ A) :
    {n : ℕ | IsUnitaryPerfect n}.Finite := by
  refine (finite_unitaryPerfect_binary_exponent_le A).subset ?_
  intro n hn
  exact ⟨hn, hbound n hn⟩

/-- Exact equivalence, with no unconditional uniform bound asserted. -/
theorem finite_unitaryPerfect_iff_uniform_binary_exponent_bound :
    {n : ℕ | IsUnitaryPerfect n}.Finite ↔
      ∃ A : ℕ, ∀ n : ℕ, IsUnitaryPerfect n → n.factorization 2 ≤ A := by
  constructor
  · intro hf
    obtain ⟨A, hA⟩ := (hf.image (fun n : ℕ => n.factorization 2)).bddAbove
    exact ⟨A, fun n hn => hA ⟨n, hn, rfl⟩⟩
  · rintro ⟨A, hA⟩
    exact finite_unitaryPerfect_of_uniform_binary_exponent_bound A hA

end Erdos1052.W36

#print axioms Erdos1052.W36.oddPrimePowerComponents_balance
#print axioms Erdos1052.W36.mem_binaryBalanceNumbers_of_isUnitaryPerfect
#print axioms Erdos1052.W36.primeFactor_card_le_binary_exponent_add_two
#print axioms Erdos1052.W36.finite_unitaryPerfect_binary_exponent_le
#print axioms Erdos1052.W36.finite_unitaryPerfect_binary_exponent_eq
#print axioms Erdos1052.W36.finite_unitaryPerfect_of_uniform_binary_exponent_bound
#print axioms Erdos1052.W36.finite_unitaryPerfect_iff_uniform_binary_exponent_bound
