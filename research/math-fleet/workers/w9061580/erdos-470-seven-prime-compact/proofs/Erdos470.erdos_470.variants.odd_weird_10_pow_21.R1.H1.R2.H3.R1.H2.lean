import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Erdős 470: seven distinct prime factors below 10^21, with three dividing n.

The generic search, divisor coverage and soundness proofs below are by
@brandontomlin2, from the Apache-2.0 implementation in
lefttosolve2/open-math-agents PR #184095, fork commit
994f22da26ff8949fd8ab884a9defdceecd88a3e, blob
82f3bd65aa6459737434b84c2885c3a77323a05f. Copyright 2026 Guillaume Baud
and the Left to Solve contributors. The original formal statements are
copyright The Formal Conjectures Authors. See LICENSE and NOTICE.

Modification by @tharunekam: exact seven-prime root, all positive powers
of three, bounded numerical certificates and registered H2 adapter.
-/

namespace OddWeirdSubproblems

open Finset

abbrev Coordinates := List (ℕ × ℕ)

def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

def index (p e : ℕ) : ℚ := (powerSum p e : ℚ) / (p : ℚ) ^ e

def limitingIndex (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

structure Slot where
  prime : ℕ
  exponent : ℕ
  fixed : Bool

def Slot.Fits (s : Slot) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.prime = x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

def Slot.upper (s : Slot) : ℚ :=
  if s.fixed then index s.prime s.exponent else limitingIndex s.prime

def Slot.minimum (s : Slot) : ℕ × ℕ := (s.prime, s.exponent)

def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

def tailUpper : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r + 1 => limitingIndex p * tailUpper (p + 2) r

theorem index_le_limitingIndex {p e : ℕ} (hp : 1 < p) :
    index p e ≤ limitingIndex p := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  have hpow : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (by linarith) _
  unfold index limitingIndex
  rw [powerSum_eq_sum]
  push_cast
  rw [div_le_div_iff₀ hpow (sub_pos.mpr hpq), geom_sum_mul, pow_succ]
  linarith

theorem limitingIndex_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) :
    limitingIndex q ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold limitingIndex
  rw [div_le_div_iff₀ (sub_pos.mpr (hp'.trans_le hpq')) (sub_pos.mpr hp')]
  nlinarith

theorem slot_index_le {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) :
    index x.1 x.2 ≤ s.upper := by
  obtain ⟨hp, hs, _, he⟩ := h
  cases hf : s.fixed
  · simpa [Slot.upper, hf, hs] using (index_le_limitingIndex (e := x.2) hp.one_lt)
  · simp [Slot.upper, hf, hs, he hf]

theorem index_nonneg (p e : ℕ) : 0 ≤ index p e := by unfold index; positivity

theorem limitingIndex_nonneg {p : ℕ} (hp : 1 < p) : 0 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (sub_nonneg.mpr hp'.le)

theorem coordinate_index_eq (xs : Coordinates) :
    (xs.map fun x => index x.1 x.2).prod = (divisorSum xs : ℚ) / (number xs : ℚ) := by
  induction xs with
  | nil => simp [divisorSum, number]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [index, divisorSum, number, List.map_cons, List.prod_cons, Nat.cast_mul,
      Nat.cast_pow, div_mul_div_comm]

theorem coordinate_prod_nonneg (xs : Coordinates) :
    0 ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => norm_num
  | cons x xs ih => exact mul_nonneg (index_nonneg _ _) ih

theorem slot_prod_upper {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ss.map Slot.upper).prod := by
  induction h with
  | nil => simp
  | cons h₁ _ ih =>
    simp only [List.map_cons, List.prod_cons]
    refine mul_le_mul (slot_index_le h₁) ih ?_ ((index_nonneg _ _).trans (slot_index_le h₁))
    exact coordinate_prod_nonneg _

theorem tailUpper_nonneg {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 ≤ tailUpper p r := by
  induction r generalizing p with
  | zero => simp [tailUpper]
  | succ r ih => exact mul_nonneg (limitingIndex_nonneg hp) (ih (by omega))

theorem tailUpper_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) (r : ℕ) :
    tailUpper q r ≤ tailUpper p r := by
  induction r generalizing p q with
  | zero => simp [tailUpper]
  | succ r ih =>
    exact mul_le_mul (limitingIndex_antitone hp hpq) (ih (by omega) (by omega))
      (tailUpper_nonneg (show 1 < q + 2 by omega) r) (limitingIndex_nonneg hp)

theorem tail_prod_upper {p : ℕ} {xs : Coordinates} (hp : 1 < p) (h : TailFits p xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ tailUpper p xs.length := by
  induction xs generalizing p with
  | nil => simp [tailUpper]
  | cons x xs ih =>
    rcases x with ⟨q, e⟩
    obtain ⟨hpq, _, hq, _, _, ht⟩ := h
    simp only [List.map_cons, List.prod_cons, List.length_cons, tailUpper]
    exact mul_le_mul ((index_le_limitingIndex hq.one_lt).trans (limitingIndex_antitone hp hpq))
      ((ih (show 1 < q + 2 by omega) ht).trans
        (tailUpper_antitone (show 1 < p + 2 by omega) (by omega) xs.length))
      (coordinate_prod_nonneg xs) (limitingIndex_nonneg hp)

def PrimeCoordinates (xs : Coordinates) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

theorem number_cons (x : ℕ × ℕ) (xs : Coordinates) :
    number (x :: xs) = x.1 ^ x.2 * number xs := rfl

theorem number_append (xs ys : Coordinates) : number (xs ++ ys) = number xs * number ys := by
  simp [number, List.prod_append]

theorem divisorSum_append (xs ys : Coordinates) :
    divisorSum (xs ++ ys) = divisorSum xs * divisorSum ys := by
  simp [divisorSum, List.prod_append]

theorem number_pos {xs : Coordinates} (h : ∀ x ∈ xs, Nat.Prime x.1) : 0 < number xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [number_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)).pos _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
    divisorSum xs = ∑ d ∈ (number xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, hlt⟩ := hs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hlt
    have hp' : ∀ y ∈ xs, Nat.Prime y.1 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hcop : (x.1 ^ x.2).Coprime (number xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ (hp x (by simp)) (hp' y hy) (horder y hy).ne
    rw [number_cons, hcop.sum_divisors_mul, ← ih ⟨hp', htail⟩,
      ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow (hp x (by simp))]
    change powerSum x.1 x.2 * divisorSum xs = _
    rw [powerSum_eq_sum]

theorem deficient_iff_divisorSum_lt {xs : Coordinates} (hs : PrimeCoordinates xs) :
    (number xs).Deficient ↔ divisorSum xs < 2 * number xs := by
  rw [divisorSum_eq hs, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

theorem minimum_dvd {ss : List Slot} {xs : Coordinates} (h : List.Forall₂ Slot.Fits ss xs) :
    number (ss.map Slot.minimum) ∣ number xs := by
  induction h with
  | nil => exact dvd_rfl
  | @cons s x ss xs hfit _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum, hfit.2.1]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ hfit.2.2.1) ih

theorem exists_fit_of_mem {s : Slot} {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hm : s ∈ ss) : ∃ x ∈ xs, s.Fits x := by
  induction h with
  | nil => simp at hm
  | @cons t x ts xs hfit ht ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨x, by simp, hfit⟩
    · obtain ⟨y, hy, hsy⟩ := ih hm
      exact ⟨y, List.mem_cons_of_mem _ hy, hsy⟩

theorem minimum_valid {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hxs : PrimeCoordinates xs) :
    PrimeCoordinates (ss.map Slot.minimum) := by
  induction h with
  | nil => simp [PrimeCoordinates]
  | @cons s x ss xs hfit ht ih =>
    obtain ⟨hp, hpw⟩ := hxs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hpw
    obtain ⟨htp, htw⟩ := ih ⟨fun y hy => hp y (List.mem_cons_of_mem _ hy), htail⟩
    constructor
    · simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨by simpa only [Slot.minimum, hfit.2.1] using hfit.1, htp⟩
    · simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, htw⟩
      intro y hy
      obtain ⟨t, htmem, rfl⟩ := List.mem_map.mp hy
      obtain ⟨z, hzmem, hzfit⟩ := exists_fit_of_mem ht htmem
      simpa only [Slot.minimum, hfit.2.1, hzfit.2.1] using horder z hzmem

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

structure Box where
  slots : List Slot
  next : ℕ
  remaining : ℕ

def Box.Matches (b : Box) (xs ys : Coordinates) : Prop :=
  List.Forall₂ Slot.Fits b.slots xs ∧ TailFits b.next ys ∧ ys.length = b.remaining

def Box.Closed (b : Box) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

def Box.minimum (b : Box) : Coordinates := b.slots.map Slot.minimum

def Box.upper (b : Box) : ℚ := (b.slots.map Slot.upper).prod * tailUpper b.next b.remaining

def Slot.upperNum (s : Slot) : ℕ :=
  if s.fixed then powerSum s.prime s.exponent else s.prime

def Slot.upperDen (s : Slot) : ℕ :=
  if s.fixed then s.prime ^ s.exponent else s.prime - 1

def tailNum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => p * tailNum (p + 2) r

def tailDen : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => (p - 1) * tailDen (p + 2) r

def Box.upperNum (b : Box) : ℕ := (b.slots.map Slot.upperNum).prod * tailNum b.next b.remaining

def Box.upperDen (b : Box) : ℕ := (b.slots.map Slot.upperDen).prod * tailDen b.next b.remaining

theorem Slot.upper_eq (s : Slot) (hp : 1 < s.prime) :
    s.upper = (s.upperNum : ℚ) / (s.upperDen : ℚ) := by
  cases hs : s.fixed
  · have h : 1 ≤ s.prime := by omega
    simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, limitingIndex, Nat.cast_sub h]
  · simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, index]

theorem slot_upper_eq {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    (ss.map Slot.upper).prod = ((ss.map Slot.upperNum).prod : ℚ) /
      ((ss.map Slot.upperDen).prod : ℚ) := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [s.upper_eq (h s (by simp)), ih (fun t ht => h t (by simp [ht])), div_mul_div_comm]

theorem tailUpper_eq {p : ℕ} (hp : 1 < p) (r : ℕ) :
    tailUpper p r = (tailNum p r : ℚ) / (tailDen p r : ℚ) := by
  induction r generalizing p with
  | zero => simp [tailUpper, tailNum, tailDen]
  | succ r ih =>
    simp only [tailUpper, tailNum, tailDen, Nat.cast_mul, limitingIndex]
    rw [ih (by omega), div_mul_div_comm, Nat.cast_sub (show 1 ≤ p by omega)]
    simp

theorem Slot.upperDen_pos (s : Slot) (hp : 1 < s.prime) : 0 < s.upperDen := by
  unfold Slot.upperDen
  split
  · exact pow_pos (by omega) _
  · omega

theorem slot_den_pos {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    0 < (ss.map Slot.upperDen).prod := by
  induction ss with
  | nil => decide
  | cons s ss ih =>
    exact Nat.mul_pos (s.upperDen_pos (h s (by simp))) (ih (fun t ht => h t (by simp [ht])))

theorem tail_den_pos {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 < tailDen p r := by
  induction r generalizing p with
  | zero => simp [tailDen]
  | succ r ih => exact Nat.mul_pos (by omega) (ih (by omega))

theorem close_of_upper_le_two {b : Box} (hnext : 1 < b.next) (hbound : b.upper ≤ 2) :
    b.Closed := by
  intro xs ys ⟨hxs, hys, hylen⟩ hvalid hw _
  have hprod :
      ((xs ++ ys).map fun x => index x.1 x.2).prod ≤ b.upper := by
    rw [List.map_append, List.prod_append, Box.upper, ← hylen]
    have h := slot_prod_upper hxs
    exact mul_le_mul h (tail_prod_upper hnext hys) (coordinate_prod_nonneg _)
      ((coordinate_prod_nonneg _).trans h)
  rw [coordinate_index_eq, divisorSum_eq hvalid, ← Nat.abundancyIndex] at hprod
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (hprod.trans hbound)

theorem close_of_upperNum_le {b : Box} (hnext : 1 < b.next)
    (hbound : b.upperNum ≤ 2 * b.upperDen) : b.Closed := by
  intro xs ys hmatch hcoord hw hprim
  have hslot (s : Slot) (hs : s ∈ b.slots) : 1 < s.prime := by
    obtain ⟨x, _, hfit⟩ := exists_fit_of_mem hmatch.1 hs
    rw [hfit.2.1]
    exact hfit.1.one_lt
  have hden : 0 < b.upperDen := Nat.mul_pos (slot_den_pos hslot) (tail_den_pos hnext _)
  have h : b.upper ≤ 2 := by
    rw [Box.upper, slot_upper_eq hslot, tailUpper_eq hnext, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
    change (b.upperNum : ℚ) / (b.upperDen : ℚ) ≤ 2
    rw [div_le_iff₀ (by exact_mod_cast hden)]
    exact_mod_cast hbound
  exact close_of_upper_le_two hnext h xs ys hmatch hcoord hw hprim

theorem primeCoordinates_left {xs ys : Coordinates} (h : PrimeCoordinates (xs ++ ys)) :
    PrimeCoordinates xs :=
  ⟨fun x hx => h.1 x (List.mem_append_left _ hx), (List.pairwise_append.mp h.2).1⟩

theorem close_at_nondeficient_minimum {b : Box}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hpoint : ¬ (number b.minimum).Abundant ∨ (number b.minimum).Pseudoperfect ∨
      ∃ d ∈ (number b.minimum).properDivisors, ¬ d.Deficient) :
    b.Closed := by
  intro xs ys ⟨hfit, _, _⟩ hvalid hw hprimitive
  have hdvd : number b.minimum ∣ number (xs ++ ys) := by
    rw [number_append]
    exact dvd_mul_of_dvd_left (minimum_dvd hfit) _
  have hmin : PrimeCoordinates b.minimum := minimum_valid hfit (primeCoordinates_left hvalid)
  have hnd : ¬ (number b.minimum).Deficient :=
    fun h => (deficient_iff_divisorSum_lt hmin).mp h |>.not_ge hnondef
  obtain hlt | heq := lt_or_eq_of_le (Nat.le_of_dvd hw.1.pos hdvd)
  · exact hnd (hprimitive _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
  · rw [heq] at hpoint
    rcases hpoint with h | h | ⟨d, hd, h⟩
    · exact h hw.1
    · exact hw.2 h
    · exact h (hprimitive d hd)

def tightlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: as => decide (a < b) && tightlySorted (b :: as)

theorem tightlySorted_pairwise {ds : List ℕ} (h : tightlySorted ds = true) :
    ds.Pairwise (· < ·) := by
  induction ds with
  | nil => exact .nil
  | cons a ds ih =>
    cases ds with
    | nil => exact .cons (by simp) .nil
    | cons b ds =>
      simp only [tightlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      refine .cons ?_ hpw
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

theorem tightlySorted_nodup {ds : List ℕ} (h : tightlySorted ds = true) : ds.Nodup :=
  (tightlySorted_pairwise h).imp Nat.ne_of_lt

theorem pseudoperfect_of_excess_list {n : ℕ} {ds : List ℕ}
    (hn : 0 < n) (hnodup : ds.Nodup) (hdivs : ∀ d ∈ ds, d ∣ n ∧ d < n)
    (hsum : ∑ d ∈ n.divisors, d = 2 * n + ds.sum) : n.Pseudoperfect := by
  have hds : ∑ d ∈ ds.toFinset, d = ds.sum := by
    clear hsum hdivs
    induction ds with
    | nil => simp
    | cons d ds ih =>
      obtain ⟨hd, hnd⟩ := List.nodup_cons.mp hnodup
      have hd' : d ∉ ds.toFinset := by simpa using hd
      rw [List.toFinset_cons, sum_insert hd', List.sum_cons, ih hnd]
  have hsub : ds.toFinset ⊆ n.properDivisors := by
    intro d hd
    exact Nat.mem_properDivisors.mpr (hdivs d (List.mem_toFinset.mp hd))
  refine ⟨hn, n.properDivisors \ ds.toFinset, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun d : ℕ => d) hsub
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsum
  omega

theorem close_minimum_eq_two {b : Box}
    (h : divisorSum b.minimum = 2 * number b.minimum) : b.Closed := by
  intro xs ys hmatch hvalid hw hproper
  have hv : PrimeCoordinates b.minimum := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hp : ¬ (number b.minimum).Abundant := by
    rw [Nat.abundant_iff_sum_divisors, ← divisorSum_eq hv, h]
    exact lt_irrefl _
  exact close_at_nondeficient_minimum h.ge (Or.inl hp) xs ys hmatch hvalid hw hproper

theorem close_minimum_witness {b : Box} {ds : List ℕ}
    (hnodup : ds.Nodup) (hdivs : ∀ d ∈ ds, d ∣ number b.minimum ∧ d < number b.minimum)
    (hsum : divisorSum b.minimum = 2 * number b.minimum + ds.sum) : b.Closed := by
  intro xs ys hmatch hvalid hw hproper
  have hv : PrimeCoordinates b.minimum := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hnondef : 2 * number b.minimum ≤ divisorSum b.minimum := by omega
  have h : (number b.minimum).Pseudoperfect := pseudoperfect_of_excess_list
    (number_pos hv.1) hnodup hdivs (divisorSum_eq hv ▸ hsum)
  exact close_at_nondeficient_minimum hnondef (Or.inr (Or.inl h)) xs ys hmatch hvalid hw hproper

theorem close_minimum_has_nondeficient_divisor {b : Box} {d : ℕ}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hdvd : d ∣ number b.minimum) (hdlt : d < number b.minimum) (hd : ¬ d.Deficient) :
    b.Closed :=
  close_at_nondeficient_minimum hnondef (Or.inr (Or.inr
    ⟨d, Nat.mem_properDivisors.mpr ⟨hdvd, hdlt⟩, hd⟩))

theorem number_gt_one_of_tail {p : ℕ} {ys : Coordinates} (h : TailFits p ys)
    (hne : ys ≠ []) : 1 < number ys := by
  induction ys generalizing p with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, hq, hprime, _, he, ht⟩ := h
    have hpow : 1 < q ^ e := one_lt_pow₀ (by omega) he.ne'
    rw [number_cons]
    change 1 < q ^ e * number ys
    by_cases hnil : ys = []
    · simpa [hnil, number] using hpow
    · exact hpow.trans_le (Nat.le_mul_of_pos_right _ (ih ht hnil).pos)

theorem close_minimum_with_tail {b : Box} (hr : 0 < b.remaining)
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum) : b.Closed := by
  intro xs ys ⟨hfit, htail, hylen⟩ hvalid hw hprimitive
  have hne : ys ≠ [] := by
    rintro rfl
    simp at hylen
    omega
  have hlarge := number_gt_one_of_tail htail hne
  have hxs : 0 < number xs := number_pos (primeCoordinates_left hvalid).1
  have hdvd := minimum_dvd hfit
  have hlt : number b.minimum < number (xs ++ ys) := by
    rw [number_append]
    exact (Nat.le_of_dvd hxs hdvd).trans_lt (by
      simpa using (Nat.mul_lt_mul_of_pos_left hlarge hxs))
  have hmem : number b.minimum ∈ (number (xs ++ ys)).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨by
      rw [number_append]
      exact dvd_mul_of_dvd_left hdvd _, hlt⟩
  have hv : PrimeCoordinates b.minimum := minimum_valid hfit (primeCoordinates_left hvalid)
  exact (deficient_iff_divisorSum_lt hv).mp (hprimitive _ hmem) |>.not_ge hnondef

def decrement : Coordinates → ℕ → Coordinates
  | [], _ => []
  | (p, e) :: xs, 0 => (p, e - 1) :: xs
  | x :: xs, i + 1 => x :: decrement xs i

theorem decrement_primes (xs : Coordinates) (i : ℕ) :
    (decrement xs i).map Prod.fst = xs.map Prod.fst := by
  induction xs generalizing i with
  | nil => simp [decrement]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero => rfl
    | succ i => simp [decrement, ih i]

theorem decrement_coordinates {xs : Coordinates} (h : PrimeCoordinates xs) (i : ℕ) :
    PrimeCoordinates (decrement xs i) := by
  have hprime (ls : Coordinates) :
      (∀ x ∈ ls, Nat.Prime x.1) ↔ ∀ p ∈ ls.map Prod.fst, Nat.Prime p := by simp
  have hordered (ls : Coordinates) :
      ls.Pairwise (fun x y => x.1 < y.1) ↔ (ls.map Prod.fst).Pairwise (· < ·) :=
    List.pairwise_map.symm
  rw [PrimeCoordinates, hprime, hordered, decrement_primes]
  exact ⟨(hprime xs).mp h.1, (hordered xs).mp h.2⟩

theorem decrement_dvd (xs : Coordinates) (i : ℕ) :
    number (decrement xs i) ∣ number xs := by
  induction xs generalizing i with
  | nil => simp [decrement]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero =>
      simp only [decrement, number_cons]
      exact Nat.mul_dvd_mul (pow_dvd_pow p (Nat.sub_le e 1)) dvd_rfl
    | succ i =>
      exact Nat.mul_dvd_mul dvd_rfl (ih i)

theorem close_minimum_decrement {b : Box} {i : ℕ}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hlt : number (decrement b.minimum i) < number b.minimum)
    (hdec : 2 * number (decrement b.minimum i) ≤ divisorSum (decrement b.minimum i)) :
    b.Closed := by
  intro xs ys hfit hvalid hw hprim
  have hv : PrimeCoordinates b.minimum := minimum_valid hfit.1 (primeCoordinates_left hvalid)
  have hd : ¬ (number (decrement b.minimum i)).Deficient :=
    fun h => (deficient_iff_divisorSum_lt (decrement_coordinates hv i)).mp h |>.not_ge hdec
  exact close_minimum_has_nondeficient_divisor hnondef (decrement_dvd b.minimum i)
    hlt hd xs ys hfit hvalid hw hprim

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def witnessOk (n s : ℕ) (ds : List ℕ) : Bool :=
  ds.all (fun d => decide (d ∣ n ∧ d < n)) && tightlySorted ds && decide (s = 2 * n + ds.sum)

theorem witnessOk_closes {b : Box} {ds : List ℕ}
    (h : witnessOk (number b.minimum) (divisorSum b.minimum) ds = true) :
    b.Closed := by
  simp only [witnessOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact close_minimum_witness (tightlySorted_nodup h.1.2) (by simpa using h.1.1) h.2

def decrementOk (fs : Coordinates) (i : ℕ) : Bool :=
  let ds := decrement fs i
  decide (number ds < number fs ∧ 2 * number ds ≤ divisorSum ds)

def minimumOk (witness : ℕ → List ℕ) (b : Box) : Bool :=
  let n := number b.minimum
  let s := divisorSum b.minimum
  decide (0 < b.remaining) || decide (s = 2 * n) ||
    (List.range b.slots.length).any (decrementOk b.minimum) || witnessOk n s (witness n)

theorem minimumOk_closes {witness : ℕ → List ℕ} {b : Box}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (h : minimumOk witness b = true) : b.Closed := by
  simp only [minimumOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact close_minimum_with_tail h hnondef
  · exact close_minimum_eq_two h
  · obtain ⟨i, _, hi⟩ := h
    simp only [decrementOk, decide_eq_true_eq] at hi
    exact close_minimum_decrement hnondef hi.1 hi.2
  · exact witnessOk_closes h

def chooseSlot (b : Box) : Option ℕ :=
  ((b.slots.zipIdx.filter (fun (s, _) => !s.fixed)).foldl
    (fun best (s, i) =>
      let key := s.prime ^ (s.exponent + 1)
      if (b.remaining == 0 || key < b.next) && key < best.1
      then (key, some i) else best)
    (b.slots.foldl (fun n s => max n (s.prime ^ (s.exponent + 1) + 1)) 1, none)).2

def replay (witness : ℕ → List ℕ) : ℕ → Box → Bool
  | 0, _ => false
  | fuel + 1, b =>
    if 2 * number b.minimum ≤ divisorSum b.minimum then minimumOk witness b
    else if b.upperNum ≤ 2 * b.upperDen then true
    else match (chooseSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
    | some (i, s) =>
      if s.fixed then false else
      replay witness fuel {b with slots := b.slots.set i {s with fixed := true}} &&
      replay witness fuel {b with slots := b.slots.set i {s with exponent := s.exponent + 1}}
    | none =>
      match b.remaining with
      | 0 => false
      | r + 1 =>
        replay witness fuel ⟨b.slots, b.next + 2, r + 1⟩ &&
        if b.next.minFac = b.next then
          replay witness fuel ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩
        else true

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open scoped BigOperators

def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (fun p => (p, n.factorization p))

theorem mem_primeCoordinates {n p a : ℕ} :
    (p, a) ∈ primeCoordinates n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp only [primeCoordinates, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

theorem primeCoordinates_pairwise (n : ℕ) :
    (primeCoordinates n).Pairwise (fun x y => x.1 < y.1) := by
  simpa only [primeCoordinates, List.pairwise_map] using n.primeFactors.sortedLT_sort.pairwise

theorem primeCoordinates_length (n : ℕ) :
    (primeCoordinates n).length = n.primeFactors.card := by
  simp [primeCoordinates, Finset.length_sort]

theorem primeCoordinates_prime_pos {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : x.1.Prime ∧ 0 < x.2 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨hp, rfl⟩ := mem_primeCoordinates.mp hx
  exact ⟨Nat.prime_of_mem_primeFactors hp, by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp⟩

theorem primeCoordinates_odd {n : ℕ} (hn : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : Odd x.1 := by
  obtain ⟨p, a⟩ := x
  exact hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1)

theorem primeCoordinates_prod_map (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ((primeCoordinates n).map f).prod =
      ∏ p ∈ n.primeFactors, f (p, n.factorization p) := by
  rw [primeCoordinates, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  rfl

theorem primeCoordinates_prod {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (fun x => x.1 ^ x.2)).prod = n := by
  rw [primeCoordinates_prod_map]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

theorem primeCoordinates_three {n : ℕ} (hodd : Odd n) (hthree : 3 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n = (3, n.factorization 3) :: xs ∧
      ∀ x ∈ xs, 5 ≤ x.1 := by
  have hp : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, hthree, hodd.pos.ne'⟩
  let tail := n.primeFactors.erase 3
  have htail (p : ℕ) (hp' : p ∈ tail) : 5 ≤ p := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp'
    have hmin := (Nat.prime_of_mem_primeFactors hmem).one_lt
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hmem)
    omega
  have hlo : ∀ p ∈ tail, 3 ≤ p := fun p hp' => (show 3 ≤ 5 by decide).trans (htail p hp')
  have hn3 : 3 ∉ tail := Finset.notMem_erase _ _
  refine ⟨tail.sort.map (fun p => (p, n.factorization p)), ?_, ?_⟩
  · rw [primeCoordinates, ← Finset.insert_erase hp, Finset.sort_insert (· ≤ ·) hlo hn3]
    rfl
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact htail p ((Finset.mem_sort (· ≤ ·)).mp hp)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def tailMinimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => p * tailMinimum (p + 2) r

theorem tailMinimum_mono {p q : ℕ} (hpq : p ≤ q) (r : ℕ) :
    tailMinimum p r ≤ tailMinimum q r := by
  induction r generalizing p q with
  | zero => simp [tailMinimum]
  | succ r ih => exact Nat.mul_le_mul hpq (ih (by omega))

theorem tailMinimum_le_number {ys : Coordinates} {p : ℕ} (h : TailFits p ys) :
    tailMinimum p ys.length ≤ number ys := by
  induction ys generalizing p with
  | nil => simp [tailMinimum, number]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, _, hprime, _, he, ht⟩ := h
    rw [number_cons]
    simp only [List.length_cons, tailMinimum]
    refine Nat.mul_le_mul (hpq.trans ?_) ?_
    · simpa using (Nat.pow_le_pow_right hprime.pos (show 1 ≤ e by omega))
    · exact (tailMinimum_mono (show p + 2 ≤ q + 2 by omega) _).trans (ih ht)

def Box.ClosedBelow (b : Box) (B : ℕ) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    number (xs ++ ys) < B → (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

theorem closedBelow_of_closed {b : Box} (h : b.Closed) (B : ℕ) : b.ClosedBelow B :=
  fun xs ys hm hv _ hw hp => h xs ys hm hv hw hp

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem tailFits_weaken {p q : ℕ} {xs : Coordinates} (hp : p ≤ q) (h : TailFits q xs) :
    TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨r, e⟩ := x
    obtain ⟨hlo, hpos, hprime, hodd, he, ht⟩ := h
    exact ⟨hp.trans hlo, hpos, hprime, hodd, he, ht⟩

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem squarefreeExcess {m q s : ℕ} (hq : q.Prime) (hfresh : ¬ q ∣ m)
    (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m) :
    (∑ d ∈ (m * q).divisors, d) + (2 * m - s) * q = 2 * (m * q) + s := by
  have hc : m.Coprime q := (hq.coprime_iff_not_dvd.mpr hfresh).symm
  have hqsum : (∑ d ∈ q.divisors, d) = 1 + q := by
    rw [hq.divisors]
    simp [hq.ne_one.symm]
  have hadd := congrArg (· * q) (Nat.sub_add_cancel hdef)
  rw [Nat.add_mul, Nat.mul_assoc] at hadd
  rw [hc.sum_divisors_mul, hs, hqsum, Nat.mul_add, Nat.mul_one]
  omega

theorem squarefreePseudoperfectOfSubset {m q s h : ℕ} (hq : q.Prime) (hfresh : ¬ q ∣ m)
    (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors) {t : Finset ℕ} (ht : t ⊆ m.divisors)
    (htsum : (∑ d ∈ t, d) + (2 * m - s + h) * q = s) :
    (m * q).Pseudoperfect := by
  have hm : 0 < m := Nat.pos_of_ne_zero (fun hm => hfresh (hm ▸ dvd_zero q))
  have hmq : 0 < m * q := Nat.mul_pos hm hq.pos
  have hltmq : m < m * q := by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hm
  have heq := squarefreeExcess hq hfresh hs hdef
  rw [Nat.add_mul] at htsum
  have hbase : t ⊆ (m * q).properDivisors := by
    intro d hd
    have hdvd := (Nat.mem_divisors.mp (ht hd)).1
    exact Nat.mem_properDivisors.mpr
      ⟨hdvd.trans (dvd_mul_right m q),
        (Nat.le_of_dvd hm hdvd).trans_lt hltmq⟩
  suffices hex : ∃ u ⊆ (m * q).properDivisors, ∑ d ∈ u, d = (∑ d ∈ t, d) + h * q by
    obtain ⟨u, hu, hus⟩ := hex
    refine ⟨hmq, (m * q).properDivisors \ u, Finset.sdiff_subset, ?_⟩
    have hc := Finset.sum_sdiff (f := fun d : ℕ => d) hu
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at heq
    omega
  rcases hh with rfl | hh
  · exact ⟨t, hbase, by simp⟩
  · obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hh
    have hmem : h * q ∈ (m * q).properDivisors := Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right hdiv q, Nat.mul_lt_mul_of_pos_right hlt hq.pos⟩
    have hnot : h * q ∉ t := fun htq =>
      hfresh ((dvd_mul_left q h).trans (Nat.mem_divisors.mp (ht htq)).1)
    refine ⟨insert (h * q) t, Finset.insert_subset hmem hbase, ?_⟩
    rw [Finset.sum_insert hnot, Nat.add_comm]

theorem squarefreePseudoperfectOfInterval {m q s h a b : ℕ} (hq : q.Prime)
    (hfresh : ¬ q ∣ m) (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.divisors, ∑ d ∈ t, d = x)
    (hlo : a + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + (2 * m - s + h) * q) : (m * q).Pseudoperfect := by
  obtain ⟨t, ht, hsum⟩ := hcover (s - (2 * m - s + h) * q) (by omega) (by omega)
  exact squarefreePseudoperfectOfSubset hq hfresh hs hdef hh ht (by omega)

theorem subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ} (hv : v ∉ D)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (htouch : a + v ≤ b + 1) :
    ∀ x, a ≤ x → x ≤ b + v → ∃ t ⊆ insert v D, ∑ d ∈ t, d = x := by
  intro x ha hb
  by_cases hx : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x ha hx
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    refine ⟨insert v t, Finset.insert_subset_insert _ ht, ?_⟩
    rw [Finset.sum_insert (fun h => hv (ht h)), hs]
    omega

theorem subsetSumIntervalReflect {D : Finset ℕ} {a b : ℕ}
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (hab : a ≤ b) (hb : b ≤ ∑ d ∈ D, d) :
    ∀ x, (∑ d ∈ D, d) - b ≤ x → x ≤ (∑ d ∈ D, d) - a →
      ∃ t ⊆ D, ∑ d ∈ t, d = x := by
  intro x hlow hhigh
  obtain ⟨t, ht, hs⟩ := hcover ((∑ d ∈ D, d) - x) (by omega) (by omega)
  refine ⟨D \ t, Finset.sdiff_subset, ?_⟩
  have htotal := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  omega

theorem squarefreePseudoperfectOfProperInterval {m q s h a b c : ℕ} (hq : q.Prime)
    (hfresh : ¬ q ∣ m) (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlo : a + c + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + c + (2 * m - s + h) * q) : (m * q).Pseudoperfect := by
  refine squarefreePseudoperfectOfInterval hq hfresh hs hdef hh ?_ hlo hhi
  intro x hx hy
  have hm : m ≠ 0 := fun hm => hfresh (hm ▸ dvd_zero q)
  obtain ⟨t, ht, hsum⟩ := hcover (x - c) (by omega) (by omega)
  have hbase : t ⊆ m.divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨(Nat.mem_properDivisors.mp (ht hd)).1, hm⟩
  rcases hc with hz | he
  · subst c
    exact ⟨t, hbase, by simpa using hsum⟩
  · subst c
    have hnot : m ∉ t := fun h => (lt_irrefl m) (Nat.mem_properDivisors.mp (ht h)).2
    refine ⟨insert m t, Finset.insert_subset (Nat.mem_divisors.mpr ⟨dvd_rfl, hm⟩) hbase, ?_⟩
    rw [Finset.sum_insert hnot, hsum]
    omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem close_squarefree_interval
    {ss : List Slot} {q next : ℕ} {m s h a b c : ℕ}
    (hm : number (ss.map Slot.minimum) = m)
    (hs : divisorSum (ss.map Slot.minimum) = s)
    (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ (h ∣ m ∧ h < m)) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlo : a + c + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + c + (2 * m - s + h) * q)
    (hnd : (2 * m - s) * q ≤ s) :
    (⟨ss ++ [⟨q, 1, false⟩], next, 0⟩ : Box).Closed := by
  let box : Box := ⟨ss ++ [⟨q, 1, false⟩], next, 0⟩
  intro xs ys hmatch hvalid hw hprim
  have hminimum : PrimeCoordinates box.minimum :=
    minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hcoords : box.minimum = ss.map Slot.minimum ++ [(q, 1)] := by
    simp [box, Box.minimum, Slot.minimum]
  rw [hcoords] at hminimum
  have hq : q.Prime := hminimum.1 (q, 1) (by simp)
  have hqcop : q.Coprime m := by
    rw [← hm]
    apply Nat.coprime_list_prod_right_iff.mpr
    intro w hw
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
    have hyq := (List.pairwise_append.mp hminimum.2).2.2 y hy (q, 1) (by simp)
    rw [← pow_one q]
    exact Nat.coprime_pow_primes _ _ hq (hminimum.1 y (List.mem_append_left _ hy)) (Ne.symm hyq.ne)
  have hsum : ∑ d ∈ m.divisors, d = s := by
    rw [← hm, ← divisorSum_eq (primeCoordinates_left hminimum), hs]
  have hnot : ¬ q ∣ m := hq.coprime_iff_not_dvd.mp hqcop
  have hpp : (m * q).Pseudoperfect := squarefreePseudoperfectOfProperInterval hq hnot
    hsum hdef (hh.imp_right Nat.mem_properDivisors.mpr) hc hcover hlo hhi
  have hn : number box.minimum = m * q := by
    rw [hcoords, number_append, hm]
    simp [number]
  have hd : 2 * number box.minimum ≤ divisorSum box.minimum := by
    rw [divisorSum_eq (hcoords.symm ▸ hminimum), hn]
    have he := squarefreeExcess hq hnot hsum hdef
    omega
  exact close_at_nondeficient_minimum hd (Or.inr (Or.inl (hn.symm ▸ hpp)))
    xs ys hmatch hvalid hw hprim

def HeadRangeClosed (ss : List Slot) (r lo hi : ℕ) : Prop :=
  ∀ q, lo ≤ q → q < hi → q.Prime → Odd q →
    (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).Closed

theorem headRange_single {ss : List Slot} {r q : ℕ}
    (h : q.Prime → Odd q → (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).Closed) :
    HeadRangeClosed ss r q (q + 1) := by
  intro p hlo hhi hp ho
  have e : p = q := by omega
  subst p
  exact h hp ho

theorem headRange_squarefree {ss : List Slot} {m s h a b c lo hi : ℕ}
    (hm : number (ss.map Slot.minimum) = m)
    (hs : divisorSum (ss.map Slot.minimum) = s)
    (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ (h ∣ m ∧ h < m)) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlow : s ≤ b + c + (2 * m - s + h) * lo)
    (hhigh : a + c + (2 * m - s + h) * (hi - 1) ≤ s) :
    HeadRangeClosed ss 0 lo hi := by
  intro q hqlo hqhi _ _
  have hu : q ≤ hi - 1 := by omega
  have ha := Nat.mul_le_mul_left (2 * m - s + h) hu
  have hb := Nat.mul_le_mul_left (2 * m - s + h) hqlo
  have hc' := Nat.mul_le_mul_right q (show 2 * m - s ≤ 2 * m - s + h by omega)
  exact close_squarefree_interval hm hs hdef hh hc hcover (by omega) (by omega) (by omega)

theorem decrement_append_left {xs ys : Coordinates} {i : ℕ} (hi : i < xs.length) :
    decrement (xs ++ ys) i = decrement xs i ++ ys := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero => rfl
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      simp [decrement, ih hi']

theorem product_after_head (ss : List Slot) (q : ℕ) :
    number ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum)
    = number (ss.map Slot.minimum) * q := by
  rw [List.map_append, number_append]
  simp [number, Slot.minimum]

theorem headRange_decrement_nondeficient {ss : List Slot} {r lo hi i z t : ℕ}
    (hi' : i < ss.length)
    (hz : number (decrement (ss.map Slot.minimum) i) = z)
    (ht : divisorSum (decrement (ss.map Slot.minimum) i) = t)
    (hzlt : z < number (ss.map Slot.minimum))
    (hcut : (2 * z - t) * (hi - 1) ≤ t) :
    HeadRangeClosed ss r lo hi := by
  intro q _ hqhi hq _
  let b : Box := ⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩
  intro xs ys hfit hcoord hw hprim
  have hv : PrimeCoordinates b.minimum :=
    minimum_valid hfit.1 (primeCoordinates_left hcoord)
  have hminimum : b.minimum = ss.map Slot.minimum ++ [(q, 1)] := by
    simp [b, Box.minimum, Slot.minimum]
  have hcut' : 2 * (z * q) ≤ t * (1 + q) := by
    have hq' : q ≤ hi - 1 := by omega
    have h₁ := (Nat.mul_le_mul_left (2 * z - t) hq').trans hcut
    have h₂ := Nat.mul_le_mul_right q (show 2 * z ≤ 2 * z - t + t by omega)
    rw [Nat.add_mul] at h₂
    rw [← Nat.mul_assoc, Nat.mul_add] 
    simp only [Nat.mul_one]
    omega
  have hdcoords : decrement b.minimum i = decrement (ss.map Slot.minimum) i ++ [(q, 1)] := by
    rw [hminimum, decrement_append_left (by simpa using hi')]
  have hdn : number (decrement b.minimum i) = z * q := by
    rw [hdcoords, number_append, hz]
    simp [number]
  have hds : divisorSum (decrement b.minimum i) = t * (1 + q) := by
    rw [hdcoords, divisorSum_append, ht]
    simp [divisorSum, powerSum]
  have hdnd : ¬ (number (decrement b.minimum i)).Deficient := by
    rw [deficient_iff_divisorSum_lt (decrement_coordinates hv i), hdn, hds]
    exact hcut'.not_gt
  have hdnlt : number (decrement b.minimum i) < number b.minimum := by
    rw [hdn, show number b.minimum = _ from product_after_head ss q]
    exact Nat.mul_lt_mul_of_pos_right hzlt hq.pos
  have hminDvd : number b.minimum ∣ number (xs ++ ys) := by
    rw [number_append]
    exact dvd_mul_of_dvd_left (minimum_dvd hfit.1) _
  have hdvd := (decrement_dvd b.minimum i).trans hminDvd
  have hlt := hdnlt.trans_le (Nat.le_of_dvd hw.1.pos hminDvd)
  exact hdnd (hprim _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def hasOddFactor (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if n < d * d then false
    else if n % d = 0 then true
    else hasOddFactor n fuel (d + 2)

theorem hasOddFactor_false_of_prime {n : ℕ} (hp : n.Prime) (fuel d : ℕ)
    (hd : 2 ≤ d) : hasOddFactor n fuel d = false := by
  induction fuel generalizing d with
  | zero => rfl
  | succ fuel ih =>
    rw [hasOddFactor]
    split
    · rfl
    · next h =>
      have hlt : d < n := by
        have h₂ := Nat.mul_le_mul_right d hd
        omega
      have hmod : n % d ≠ 0 := by
        intro hmod
        rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h₁ | hn
        · omega
        · omega
      exact (if_neg hmod).trans (ih (d + 2) (by omega))

def mayBeOddPrime (n : ℕ) : Bool := !hasOddFactor n n 3

theorem mayBeOddPrime_of_prime {n : ℕ} (hp : n.Prime) : mayBeOddPrime n = true := by
  simp [mayBeOddPrime, hasOddFactor_false_of_prime hp]

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

def bitsStep (bits value : ℕ) : ℕ := bits ||| (bits <<< value)

def subsetBits : List ℕ → ℕ
  | [] => 1
  | w :: ws => bitsStep (subsetBits ws) w

theorem testBit_subsetBits {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
    (h : (subsetBits ds).testBit x = true) :
    ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons w ws ih =>
    obtain ⟨hnmem, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [subsetBits, bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hlo, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      have hnot : w ∉ t := fun hmem => hnmem (List.mem_toFinset.mp (ht hmem))
      refine ⟨insert w t, by simpa using Finset.insert_subset_insert w ht, ?_⟩
      rw [sum_insert hnot, hs]
      omega

def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := 2 ^ (b + 1 - a) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

theorem cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, decide_eq_true_eq] at h
  have hb := congrArg (fun k : ℕ => k.testBit (x - a)) h
  have hj : x - a < b + 1 - a := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true] at hb
  rw [show a + (x - a) = x by omega] at hb
  exact testBit_subsetBits hnodup hb

def growIntervalOk (a : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, w :: ws => decide (a + w ≤ b + 1) && growIntervalOk a (b + w) ws

theorem cover_of_growIntervalOk {ds ws : List ℕ} {a b : ℕ}
    (hnodup : (ds ++ ws).Nodup) (hcover : Covered ds.toFinset a b)
    (h : growIntervalOk a b ws = true) :
    Covered (ds ++ ws).toFinset a (b + ws.sum) := by
  induction ws generalizing ds b with
  | nil => simpa using hcover
  | cons w ws ih =>
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have heq : ds ++ w :: ws = (ds ++ [w]) ++ ws := by simp [List.append_assoc]
    rw [heq] at hnodup ⊢
    rw [List.sum_cons, ← Nat.add_assoc]
    apply ih hnodup _ h.2
    have hnot : w ∉ ds.toFinset := by
      intro hw
      have hnd : (ds ++ [w]).Nodup := (List.nodup_append.mp hnodup).1
      exact (List.nodup_append.mp hnd).2.2 _ (List.mem_toFinset.mp hw) _ (by simp) rfl
    have heq' : (ds ++ [w]).toFinset = insert w ds.toFinset := by
      ext d
      simp
    rw [heq']
    exact subsetSumIntervalInsert hnot hcover h.1

theorem cover_mono {D E : Finset ℕ} {a b : ℕ} (hDE : D ⊆ E)
    (h : Covered D a b) : Covered E a b := by
  intro x hx hy
  obtain ⟨t, ht, hs⟩ := h x hx hy
  exact ⟨t, ht.trans hDE, hs⟩

def divisorListOk (n : ℕ) (ds : List ℕ) : Bool :=
  tightlySorted ds && ds.all (fun d => decide (d ∣ n ∧ d < n))

theorem divisorListOk_sound {n : ℕ} {ds : List ℕ} (h : divisorListOk n ds = true) :
    ds.Nodup ∧ ds.toFinset ⊆ n.properDivisors := by
  simp only [divisorListOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨tightlySorted_nodup h.1, fun d hd => Nat.mem_properDivisors.mpr (h.2 d (List.mem_toFinset.mp hd))⟩

theorem cover_of_validated_growth {n a b : ℕ} {ds ws : List ℕ}
    (hd : divisorListOk n (ds ++ ws) = true)
    (hb : bitIntervalOk ds a b = true) (hg : growIntervalOk a b ws = true) :
    Covered n.properDivisors a (b + ws.sum) := by
  obtain ⟨hnodup, hsub⟩ := divisorListOk_sound hd
  exact cover_mono hsub (cover_of_growIntervalOk hnodup
    (cover_of_bitIntervalOk (List.nodup_append.mp hnodup).1 hb) hg)

theorem sum_toFinset_of_nodup {ds : List ℕ} (h : ds.Nodup) :
    ∑ d ∈ ds.toFinset, d = ds.sum := by
  simpa using List.sum_toFinset (fun x : ℕ => x) h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def smallPrefix : ℕ → List ℕ → List ℕ
  | _, [] => []
  | room, d :: ds => if d ≤ room then d :: smallPrefix (room - d) ds else []

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

structure IntervalSource where
  kind : ℕ
  low : ℕ
  high : ℕ

structure CoreCoverage where
  proper : List ℕ
  small : List ℕ
  growing : List ℕ
  seedLo : ℕ
  seedHi : ℕ
  central : List IntervalSource

def IntervalSource.endpoints (c : CoreCoverage) (t : IntervalSource) : ℕ × ℕ :=
  if t.kind = 2 then (c.proper.sum - t.high, c.proper.sum - t.low)
  else (t.low, t.high)

def IntervalSource.ok (n : ℕ) (c : CoreCoverage) (t : IntervalSource) : Bool :=
  if t.kind = 0 then
    divisorListOk n (c.small ++ c.growing) &&
      bitIntervalOk c.small c.seedLo c.seedHi &&
      growIntervalOk c.seedLo c.seedHi c.growing &&
      decide (c.seedLo ≤ t.low ∧ t.high ≤ c.seedHi + c.growing.sum)
  else if t.kind = 1 then
    divisorListOk n c.small && bitIntervalOk c.small t.low t.high
  else if t.kind = 2 then
    divisorListOk n c.proper && tightlySorted c.small &&
      decide (c.small = c.proper.take c.small.length) &&
      bitIntervalOk c.small t.low t.high &&
      decide (t.low ≤ t.high ∧ t.high ≤ c.proper.sum)
  else false

structure SweepInterval where
  source : IntervalSource
  multiple : ℕ
  shift : ℕ
  remainUntil : ℕ

end OddWeirdSubproblems

namespace OddWeirdSubproblems

structure LiteralInterval where
  seed : List ℕ
  growth : List ℕ
  low : ℕ
  seedHigh : ℕ
  multiple : ℕ
  shift : ℕ

def literalIntervalOk (n s first stop : ℕ) (a : LiteralInterval) : Bool :=
  let high := a.seedHigh + a.growth.sum
  let slope := 2 * n - s + a.multiple
  divisorListOk n (a.seed ++ a.growth) &&
  bitIntervalOk a.seed a.low a.seedHigh &&
  growIntervalOk a.low a.seedHigh a.growth &&
  decide (s ≤ 2 * n ∧ (a.multiple = 0 ∨ (a.multiple ∣ n ∧ a.multiple < n)) ∧
    (a.shift = 0 ∨ a.shift = n) ∧
    s ≤ high + a.shift + slope * first ∧ a.low + a.shift + slope * (stop - 1) ≤ s)

theorem literalIntervalOk_closes {ss : List Slot} {first stop : ℕ} {a : LiteralInterval}
    (h : literalIntervalOk (number (ss.map Slot.minimum)) (divisorSum (ss.map Slot.minimum))
      first stop a = true) : HeadRangeClosed ss 0 first stop := by
  simp only [literalIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact headRange_squarefree rfl rfl h.2.1 h.2.2.1 h.2.2.2.1
    (cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2) h.2.2.2.2.1 h.2.2.2.2.2

inductive SweepAction where
  | nonprimitive (i stop : ℕ)
  | interval (stop : ℕ) (cert : LiteralInterval)
  | composite (stop : ℕ)
  | point (witness : List ℕ)

def SweepAction.stop (first : ℕ) : SweepAction → ℕ
  | .nonprimitive _ stop | .interval stop _ | .composite stop => stop
  | .point _ => first + 1

def sweepActionOk (ss : List Slot) (first : ℕ) : SweepAction → Bool
  | .nonprimitive i stop =>
    let fs := ss.map Slot.minimum
    let ds := decrement fs i
    let z := number ds
    let t := divisorSum ds
    decide (i < ss.length ∧ z < number fs ∧ (2 * z - t) * (stop - 1) ≤ t)
  | .interval stop cert =>
    let fs := ss.map Slot.minimum
    literalIntervalOk (number fs) (divisorSum fs) first stop cert
  | .composite stop =>
    (List.range (stop - first)).all
      (fun j => decide ((first + j) % 2 = 0) || !mayBeOddPrime (first + j))
  | .point ds =>
    let b : Box := ⟨ss ++ [⟨first, 1, false⟩], first + 2, 0⟩
    decide (2 * number b.minimum ≤ divisorSum b.minimum) &&
      minimumOk (fun _ => ds) b

theorem sweepActionOk_closes {ss : List Slot} {first : ℕ} {a : SweepAction}
    (h : sweepActionOk ss first a = true) : HeadRangeClosed ss 0 first (a.stop first) := by
  cases a with
  | nonprimitive i stop =>
    simp only [sweepActionOk, decide_eq_true_eq] at h
    exact headRange_decrement_nondeficient h.1 rfl rfl h.2.1 h.2.2
  | interval stop cert =>
    exact literalIntervalOk_closes h
  | composite stop =>
    simp only [sweepActionOk, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    intro q hlo hhi hp ho
    change q < stop at hhi
    have hno := h (q - first) (List.mem_range.mpr (by omega))
    rw [show first + (q - first) = q by omega] at hno
    rcases hno with he | hnp
    · obtain ⟨k, hk⟩ := ho
      omega
    · exact (Bool.false_ne_true (hnp.symm.trans (mayBeOddPrime_of_prime hp))).elim
  | point ds =>
    simp only [sweepActionOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact headRange_single (fun _ _ => minimumOk_closes h.1 h.2)

structure LiteralInputs where
  point : Box → List ℕ
  sweep : Box → List SweepAction

end OddWeirdSubproblems

namespace OddWeirdSubproblems

structure PointReplay where
  verify : Box → List ℕ → Option (List ℕ)
  sound : ∀ {b data tail}, verify b data = some tail → b.Closed

def PointReplay.ofDivisors (read : Box → List ℕ → Option (List ℕ × List ℕ)) : PointReplay where
  verify b data := do
    let (ds, tail) ← read b data
    if witnessOk (number b.minimum) (divisorSum b.minimum) ds then some tail else none
  sound := by
    intro b data tail h
    obtain ⟨⟨ds, tail'⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · exact witnessOk_closes ‹_›
    · contradiction

abbrev SweepReader := Box → ℕ → ℕ → List ℕ → Option (SweepAction × List ℕ)

structure SweepVerifier where
  run : Box → ℕ → ℕ → List ℕ → Option (ℕ × List ℕ)
  sound : ∀ {b first top data stop tail}, run b first top data = some (stop, tail) →
    HeadRangeClosed b.slots 0 first stop

def SweepVerifier.ofActions (reader : SweepReader) : SweepVerifier where
  run b first top data := do
    let (a, rest) ← reader b first top data
    if sweepActionOk b.slots first a then some (a.stop first, rest) else none
  sound := by
    intro b first top data stop tail h
    obtain ⟨⟨a, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · have he : a.stop first = stop := by simpa using congrArg (Option.map Prod.fst) h
      exact he ▸ sweepActionOk_closes ‹_›
    · contradiction

structure BranchPruning where
  verify : Box → List ℕ → Option (Bool × List ℕ)
  sound : ∀ {b data tail}, verify b data = some (true, tail) → b.Closed

def BranchPruning.none : BranchPruning where
  verify _ data := some (false, data)
  sound := by
    intro _ _ _ h
    simp at h

inductive ClosedCuts : List Box → Prop
  | nil : ClosedCuts []
  | cons {b : Box} {bs : List Box} : b.Closed → ClosedCuts bs → ClosedCuts (b :: bs)

theorem ClosedCuts.closedOfMem {cuts : List Box} (hcuts : ClosedCuts cuts)
    {b : Box} (hb : b ∈ cuts) : b.Closed := by
  induction hcuts with
  | nil => simp at hb
  | cons hd _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hd
    · exact ih hb

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def raiseAfterOddExclusion (b : Box) (i : ℕ) (s : Slot) : Box :=
  let step := if Even s.exponent then 2 else 1
  {b with slots := b.slots.set i {s with exponent := s.exponent + step}}

structure OddSplitReplay where
  verify : Box → List ℕ → Option (Option (ℕ × Slot) × List ℕ)
  sound : ∀ {b data i s rest B}, verify b data = some (some (i, s), rest) →
    (Even s.exponent → ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B) →
    (raiseAfterOddExclusion b i s).ClosedBelow B → b.ClosedBelow B

def OddSplitReplay.none : OddSplitReplay where
  verify _ data := some (Option.none, data)
  sound := by
    intro _ _ _ _ _ _ h
    simp at h

structure BoundedBranchPruning (B : ℕ) where
  verify : Box → List ℕ → Option (Bool × List ℕ)
  sound : ∀ {b data tail}, verify b data = some (true, tail) → b.ClosedBelow B

def BranchPruning.bounded (prune : BranchPruning) (B : ℕ) : BoundedBranchPruning B where
  verify := prune.verify
  sound h := closedBelow_of_closed (prune.sound h) B

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def PrefixGapBound : ℕ → List ℕ → Prop
  | _, [] => True
  | G, d :: ds => d ≤ G ∧ PrefixGapBound (G + d) ds

theorem PrefixGapBound.scale {G : ℕ} {ds : List ℕ} (h : PrefixGapBound G ds) (v : ℕ) :
    PrefixGapBound (v * G) (ds.map (v * ·)) := by
  induction ds generalizing G with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨hd, hs⟩ := h
    exact ⟨Nat.mul_le_mul_left v hd, by simpa only [Nat.mul_add] using ih hs⟩

theorem growIntervalOk_of_prefixGapBound {C T G : ℕ} {ws : List ℕ}
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    growIntervalOk C (T - C) ws = true := by
  induction ws generalizing T G with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨hw, htail⟩ := hgap
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    rw [show T - C + w = T + w - C by omega]
    exact ih htail (by omega)

theorem cover_of_fresh_prefixGapBound {D : Finset ℕ} {ws : List ℕ} {C T G : ℕ}
    (hcover : Covered D C (T - C)) (hnd : ws.Nodup) (hfresh : Disjoint D ws.toFinset)
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    Covered (D ∪ ws.toFinset) C (T + ws.sum - C) := by
  have hnodup : (D.toList ++ ws).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨Finset.nodup_toList _, hnd, ?_⟩
    intro d hd d' hd' h
    subst d'
    exact (Finset.disjoint_left.mp hfresh) (Finset.mem_toList.mp hd) (List.mem_toFinset.mpr hd')
  have hg := cover_of_growIntervalOk hnodup (by simpa using hcover)
    (growIntervalOk_of_prefixGapBound hgap hwidth)
  simpa only [List.toFinset_append, Finset.toList_toFinset, show T - C + ws.sum = T + ws.sum - C by omega]
    using hg

theorem sumDivisors_coprime_prime_power {u p : ℕ} (hp : p.Prime) (hpu : ¬ p ∣ u)
    (b : ℕ) : (∑ d ∈ (u * p ^ b).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (b + 1), p ^ j := by
  rw [((hp.coprime_iff_not_dvd.mpr hpu).symm.pow_right b).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hp]

theorem sumProperDivisors_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) =
      (∑ d ∈ (u * p ^ a).properDivisors, d) + p ^ (a + 1) * (∑ d ∈ u.properDivisors, d) + u * p ^ a := by
  let hsum := sumDivisors_coprime_prime_power hp hpu
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      (∑ d ∈ (u * p ^ a).divisors, d) + (∑ d ∈ u.divisors, d) * p ^ (a + 1) := by
    rw [hsum, hsum, sum_range_succ, Nat.mul_add]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)), Nat.add_mul,
    mul_comm (∑ d ∈ u.properDivisors, d)] at h
  omega

theorem cover_raise_coprime_prime_power {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let n := u * p ^ (a + 1)
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m n v T U hcover hscaled hlast
  let ws := ds.map (v * ·)
  have hv : 0 < v := pow_pos hp.pos _
  have hm : 0 < m := Nat.mul_pos hu (pow_pos hp.pos _)
  have hn : n = m * p := by simp only [n, m, pow_succ, mul_assoc]
  have hvnot : ¬ v ∣ m := by
    intro hvm
    apply hpu
    apply (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos a)).mp
    simpa only [v, m, pow_succ, mul_comm p, mul_comm u] using hvm
  have hval {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, d = v * e := by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    exact ⟨e, hds ▸ List.mem_toFinset.mpr he, heq.symm⟩
  have hfresh : Disjoint m.properDivisors ws.toFinset := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨e, _, rfl⟩ := hval hd'
    exact hvnot ((dvd_mul_right v e).trans (Nat.mem_properDivisors.mp hd).1)
  have hws : ws.Nodup := hnd.map (mul_right_injective₀ hv.ne')
  have hsum : ws.sum = v * U := by
    unfold U
    rw [← hds, sum_toFinset_of_nodup hnd]
    simpa only [List.map_id, ws, id_eq] using List.sum_map_mul_left ds id v
  have hc := cover_of_fresh_prefixGapBound hcover hws hfresh (hgap.scale v) hscaled
  rw [hsum] at hc
  have hnot : m ∉ m.properDivisors ∪ ws.toFinset := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact Nat.self_notMem_properDivisors h
    · obtain ⟨e, _, he⟩ := hval h
      exact hvnot ⟨e, he⟩
  have hmore := subsetSumIntervalInsert hnot hc (by omega : C + m ≤ T + v * U - C + 1)
  have hsub : insert m (m.properDivisors ∪ ws.toFinset) ⊆ n.properDivisors := by
    have hmlt : m < n := by
      rw [hn]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt hm
    have hmdvd : m ∣ n := hn ▸ dvd_mul_right m p
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.mem_properDivisors.mpr ⟨hmdvd, hmlt⟩
    rcases Finset.mem_union.mp hd with hd | hd
    · exact Nat.mem_properDivisors.mpr
        ⟨(Nat.mem_properDivisors.mp hd).1.trans hmdvd, (Nat.mem_properDivisors.mp hd).2.trans hmlt⟩
    · obtain ⟨e, he, rfl⟩ := hval hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [mul_comm u v]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left v hdvd, Nat.mul_lt_mul_of_pos_left hlt hv⟩
  have htotal : (∑ d ∈ n.properDivisors, d) = T + v * U + m :=
    sumProperDivisors_raise_coprime_prime_power (a := a) hp hpu
  rw [htotal, show T + v * U + m - C = T + v * U - C + m by omega]
  exact cover_mono hsub hmore

theorem mul_sumProperDivisors_le_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    p * (∑ d ∈ (u * p ^ a).properDivisors, d) ≤ (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) := by
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      p * (∑ d ∈ (u * p ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_coprime_prime_power hp hpu (a + 1), sumDivisors_coprime_prime_power hp hpu a,
      geom_sum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have hm : u * p ^ (a + 1) = p * (u * p ^ a) := by
    rw [pow_succ]
    ac_rfl
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a), Nat.mul_add] at h
  conv at h =>
    lhs
    arg 2
    rw [hm]
  omega

theorem cover_raise_coprime_prime_power_add {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hC : 0 < C) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    ∀ j : ℕ, let n := u * p ^ (a + j)
      Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m v T U hcover hscaled hlast j
  let M (b : ℕ) := u * p ^ b
  let V (b : ℕ) := p ^ (b + 1)
  let S (b : ℕ) := ∑ d ∈ (M b).properDivisors, d
  have hpush {x y : ℕ} (h : x + 2 * C ≤ y + 1) :
      p * x + 2 * C ≤ p * y + 1 := by
    have hm := Nat.mul_le_mul_left p (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Nat.le_mul_of_pos_left (2 * C - 1) hp.pos
    omega
  have hstep (b : ℕ) (hc : Covered (M b).properDivisors C (S b - C))
      (hs : V b * G + 2 * C ≤ S b + 1) (hl : M b + 2 * C ≤ S b + V b * U + 1) :
      Covered (M (b + 1)).properDivisors C (S (b + 1) - C) ∧
      V (b + 1) * G + 2 * C ≤ S (b + 1) + 1 ∧
      M (b + 1) + 2 * C ≤ S (b + 1) + V (b + 1) * U + 1 := by
    have hM : M (b + 1) = p * M b := by
      unfold M
      rw [pow_succ]
      ac_rfl
    have hV : V (b + 1) = p * V b := by simp only [V, pow_succ']
    have hS : p * S b ≤ S (b + 1) := mul_sumProperDivisors_le_raise_coprime_prime_power hp hpu
    refine ⟨cover_raise_coprime_prime_power (a := b) hu hp hpu hnd hds hgap hc hs hl, ?_, ?_⟩
    · rw [hV, mul_assoc]
      exact (hpush hs).trans (Nat.add_le_add_right hS 1)
    · rw [hM, hV, mul_assoc p (V b) U]
      have hh := hpush hl
      rw [Nat.mul_add] at hh
      exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hS _) 1)
  have hall (i : ℕ) : Covered (M (a + i)).properDivisors C (S (a + i) - C) ∧
      V (a + i) * G + 2 * C ≤ S (a + i) + 1 ∧
      M (a + i) + 2 * C ≤ S (a + i) + V (a + i) * U + 1 := by
    induction i with
    | zero => exact ⟨hcover, hscaled, hlast⟩
    | succ i ih => exact hstep (a + i) ih.1 ih.2.1 ih.2.2
  exact (hall j).1

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def GapUpTo (n g : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ g + ∑ x ∈ n.properDivisors.filter (· < d), x

instance (n g : ℕ) : Decidable (GapUpTo n g) := by
  unfold GapUpTo
  infer_instance

theorem GapUpTo.mul_prime {u q g : ℕ} (hg : GapUpTo u g) (hu : 0 < u) (hq : q.Prime) :
    GapUpTo (u * q) (max (q * g) (2 * u - ∑ d ∈ u.divisors, d)) := by
  let G := max (q * g) (2 * u - ∑ d ∈ u.divisors, d)
  have hle : q * g ≤ G := le_max_left _ _
  have hult : u < u * q := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hu
  have hsub : u.properDivisors ⊆ (u * q).properDivisors := by
    intro d hd
    obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hdvd.trans (dvd_mul_right u q), hlt.trans hult⟩
  have hsum (d : ℕ) : (∑ x ∈ u.properDivisors.filter (· < d), x) ≤
      ∑ x ∈ (u * q).properDivisors.filter (· < d), x := by
    apply Finset.sum_le_sum_of_subset
    intro x hx
    obtain ⟨hx, hlt⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hsub hx, hlt⟩
  intro d hd
  obtain ⟨hdvd, hdlt⟩ := Nat.mem_properDivisors.mp hd
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hdvd
  rcases (Nat.dvd_prime hq).mp hb with hb | hb
  · subst b
    simp only [mul_one]
    have hal := Nat.le_of_dvd hu ha
    by_cases h : a = u
    · subst a
      have hB : 2 * u - ∑ d ∈ u.divisors, d ≤ G := le_max_right _ _
      rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hB
      have hsumu : u.properDivisors.filter (· < u) = u.properDivisors :=
        Finset.filter_true_of_mem fun d hd => (Nat.mem_properDivisors.mp hd).2
      have hs := hsum u
      rw [hsumu] at hs
      omega
    · have hap : a ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨ha, lt_of_le_of_ne hal h⟩
      exact (hg a hap).trans (Nat.add_le_add ((Nat.le_mul_of_pos_left g hq.pos).trans hle) (hsum a))
  · subst b
    have hap : a ∈ u.properDivisors := Nat.mem_properDivisors.mpr
      ⟨ha, (Nat.mul_lt_mul_right hq.pos).mp hdlt⟩
    rw [mul_comm a q]
    have hscaled : (u.properDivisors.filter (· < a)).image (q * ·) ⊆
        (u * q).properDivisors.filter (· < q * a) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hy, hylt⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyd, hyu⟩ := Nat.mem_properDivisors.mp hy
      refine Finset.mem_filter.mpr ⟨?_, Nat.mul_lt_mul_of_pos_left hylt hq.pos⟩
      rw [mul_comm u q]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left q hyd, Nat.mul_lt_mul_of_pos_left hyu hq.pos⟩
    have hsumScaled := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hscaled
    rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum] at hsumScaled
    exact (Nat.mul_le_mul_left q (hg a hap)).trans (by
      rw [Nat.mul_add]
      exact Nat.add_le_add hle hsumScaled)

theorem sum_filtered_toFinset_eq_listSum {ds : List ℕ} (hnd : ds.Nodup) (d : ℕ) :
    (∑ x ∈ ds.toFinset.filter (· < d), x) = (ds.filter (fun x => decide (x < d))).sum := by
  rw [← sum_toFinset_of_nodup (hnd.filter (fun x => decide (x < d))), List.toFinset_filter]
  simp

theorem prefixGapBound_of_sortedLT {ds : List ℕ} {g : ℕ} (hs : ds.SortedLT)
    (hg : ∀ d ∈ ds, d ≤ g + (ds.filter (fun x => decide (x < d))).sum) :
    PrefixGapBound g ds := by
  induction ds generalizing g with
  | nil => trivial
  | cons w ds ih =>
    obtain ⟨hsmall, htail⟩ := List.pairwise_cons.mp hs.pairwise
    refine ⟨?_, ih htail.sortedLT ?_⟩
    · have hnil : ds.filter (fun d => decide (d < w)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro d hd
        simpa only [decide_eq_true_eq] using not_lt_of_gt (hsmall d hd)
      have hw := hg w List.mem_cons_self
      simpa [List.filter_cons, hnil] using hw
    · intro d hd
      have hh := hg d (List.mem_cons_of_mem _ hd)
      simpa [List.filter_cons, hsmall d hd, Nat.add_assoc] using hh

theorem GapUpTo.prefixGapBound_sort {n g : ℕ} (hg : GapUpTo n g) :
    PrefixGapBound g n.properDivisors.sort := by
  let ds := n.properDivisors.sort
  have hd : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  apply prefixGapBound_of_sortedLT (Finset.sortedLT_sort n.properDivisors)
  intro d hmem
  rw [← sum_filtered_toFinset_eq_listSum (Finset.sort_nodup _ _) d, hd]
  exact hg d (hd ▸ List.mem_toFinset.mpr hmem)

theorem le_gap_add_sum_smaller_of_prefixGapBound {ds : List ℕ} {g d : ℕ}
    (hg : PrefixGapBound g ds) (hd : d ∈ ds) :
    d ≤ g + (ds.filter (fun x => decide (x < d))).sum := by
  induction ds generalizing g with
  | nil => simp at hd
  | cons w ds ih =>
    rcases hg with ⟨hw, htail⟩
    by_cases h : w < d
    · have hmem : d ∈ ds := (List.mem_cons.mp hd).resolve_left (by omega)
      simpa [List.filter_cons, h, Nat.add_assoc] using ih htail hmem
    · exact ((Nat.le_of_not_gt h).trans hw).trans (Nat.le_add_right _ _)

theorem PrefixGapBound.gapUpTo {ds : List ℕ} {n g : ℕ} (hg : PrefixGapBound g ds)
    (hnd : ds.Nodup) (hds : ds.toFinset = n.properDivisors) : GapUpTo n g := by
  intro d hd
  rw [← hds, sum_filtered_toFinset_eq_listSum hnd]
  exact le_gap_add_sum_smaller_of_prefixGapBound hg (List.mem_toFinset.mp (hds.symm ▸ hd))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def HasSubsetSum (D : Finset ℕ) (x : ℕ) : Prop := ∃ t ⊆ D, ∑ d ∈ t, d = x

def DenseLowSums (D : Finset ℕ) (C G : ℕ) : Prop :=
  ∀ j, j + G ≤ C → ∃ x, j ≤ x ∧ x < j + G ∧ HasSubsetSum D x

theorem DenseLowSums.mono {D E : Finset ℕ} {C G : ℕ} (h : DenseLowSums D C G)
    (hsub : D ⊆ E) : DenseLowSums E C G := by
  intro j hj
  obtain ⟨x, hx, hy, t, ht, hs⟩ := h j hj
  exact ⟨x, hx, hy, t, ht.trans hsub, hs⟩

theorem gapUpTo_of_central_and_low {n C G : ℕ}
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ n.properDivisors, d)
    (hcovered : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hlow : DenseLowSums n.properDivisors C G) : GapUpTo n G := by
  intro d hd
  let D := n.properDivisors
  let T := ∑ v ∈ D, v
  let S := ∑ v ∈ D.filter (· < d), v
  change d ≤ G + S
  by_contra! hgap
  have hdT : d ≤ T := single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
  have hC' : 2 * C ≤ T := hC
  have hgap' : S + G < d := by omega
  obtain ⟨x, hx, hx', t, hsub, hsum⟩ : ∃ x, S < x ∧ x ≤ S + G ∧ HasSubsetSum D x := by
    by_cases hS : S < C
    · by_cases hspace : S + 1 + G ≤ C
      · obtain ⟨x, hx, hx', hp⟩ := hlow (S + 1) hspace
        exact ⟨x, by omega, by omega, hp⟩
      · have hc := hcovered C le_rfl (by omega : C ≤ T - C)
        exact ⟨C, hS, by omega, hc⟩
    · by_cases hS' : S < T - C
      · have hc := hcovered (S + 1) (by omega) (by omega : S + 1 ≤ T - C)
        exact ⟨S + 1, by omega, by omega, hc⟩
      · let j := T - (S + G)
        have hj : j + G ≤ C := by dsimp [j]; omega
        obtain ⟨z, hz, hz', t, ht, hs⟩ := hlow j hj
        have ht' := sum_sdiff (f := fun v : ℕ => v) ht
        change (∑ v ∈ D \ t, v) + (∑ v ∈ t, v) = T at ht'
        refine ⟨T - z, ?_, ?_, D \ t, sdiff_subset, ?_⟩
        · dsimp [j] at hz'
          omega
        · dsimp [j] at hz
          omega
        · omega
  have hsmall : t ⊆ D.filter (· < d) := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨hsub hv, ?_⟩
    have hle : v ≤ ∑ k ∈ t, k := single_le_sum (f := fun k : ℕ => k) (fun _ _ => Nat.zero_le _) hv
    omega
  have hle : (∑ v ∈ t, v) ≤ S := sum_le_sum_of_subset hsmall
  omega

def lowDensityOk (ds : List ℕ) (C G : ℕ) : Bool :=
  let bits := subsetBits ds
  (List.range (C + 1 - G)).all (fun j =>
    (List.range G).any (fun i => bits.testBit (j + i)))

theorem lowDensityOk_sound {ds : List ℕ} {C G : ℕ} (hn : ds.Nodup)
    (h : lowDensityOk ds C G = true) : DenseLowSums ds.toFinset C G := by
  intro j hj
  simp only [lowDensityOk, List.all_eq_true, List.any_eq_true, List.mem_range] at h
  obtain ⟨i, hi, hbit⟩ := h j (by omega)
  exact ⟨j + i, by omega, by omega, testBit_subsetBits hn hbit⟩

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem freshPrime_deficiency_lt {u s t r : ℕ} (hu : 0 < u) (ht : 1 < t)
    (hs : s ≤ 2 * u)
    (hratio : 2 < ((s : ℚ) / u) * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - s) * t < 2 * r * u := by
  have huq : (0 : ℚ) < u := by exact_mod_cast hu
  have htq : (1 : ℚ) < t := by exact_mod_cast ht
  have htq0 : (0 : ℚ) < t := zero_lt_one.trans htq
  have hz : (0 : ℚ) < ((t : ℚ) - 1) / t := div_pos (sub_pos.mpr htq) htq0
  have hrecip : ((t : ℚ) / ((t : ℚ) - 1)) ^ r =
      ((((t : ℚ) - 1) / t) ^ r)⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [hrecip, ← div_eq_mul_inv, lt_div_iff₀ (pow_pos hz r)] at hratio
  have hzsub : ((t : ℚ) - 1) / t - 1 = -(1 / (t : ℚ)) := by
    rw [sub_div, div_self htq0.ne', sub_sub_cancel_left]
  have hbern := one_add_mul_sub_le_pow ((by norm_num : (-1 : ℚ) ≤ 0).trans hz.le) r
  rw [hzsub, mul_neg, ← sub_eq_add_neg, mul_one_div] at hbern
  have hmul := mul_lt_mul_of_pos_right
    ((lt_div_iff₀ huq).mp ((mul_le_mul_of_nonneg_left hbern (by norm_num : (0 : ℚ) ≤ 2)).trans_lt
      hratio)) htq0
  have hclear : 2 * (1 - (r : ℚ) / t) * (u : ℚ) * (t : ℚ) =
      2 * (u : ℚ) * (t : ℚ) - 2 * (r : ℚ) * (u : ℚ) := by
    calc
      _ = 2 * (u : ℚ) * ((1 - (r : ℚ) / t) * (t : ℚ)) := by ring
      _ = _ := by rw [sub_mul, one_mul, div_mul_cancel₀ _ htq0.ne']; ring
  rw [hclear] at hmul
  have hq : (2 * (u : ℚ) - s) * (t : ℚ) < 2 * (r : ℚ) * (u : ℚ) := by
    nlinarith only [hmul]
  exact_mod_cast (show (((2 * u - s : ℕ) : ℚ) * (t : ℚ)) < 2 * (r : ℚ) * (u : ℚ) by
    simpa only [Nat.cast_sub hs, Nat.cast_mul, Nat.cast_ofNat] using hq)

theorem freshPrimeBudget_of_ratio {u s t P r : ℕ} (hu : 0 < u) (ht : 1 < t)
    (hus : u ≤ s) (hs : s ≤ 2 * u) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hratio : 2 < ((s : ℚ) / u) * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - s) * t < 2 * r * u ∧ (P - 2 * r) * u < P * (s - u) := by
  have htbudget := freshPrime_deficiency_lt hu ht hs hratio
  have hPbudget := (Nat.mul_le_mul_left (2 * u - s) hPt).trans_lt htbudget
  have hsum : 2 * u - s + (s - u) = u := by omega
  have h₁ := congrArg (fun n : ℕ => P * n) hsum
  have h₂ := congrArg (fun n : ℕ => n * u) (Nat.sub_add_cancel hP)
  simp only [Nat.mul_add, Nat.add_mul] at h₁ h₂
  rw [Nat.mul_comm (2 * u - s) P] at hPbudget
  exact ⟨htbudget, by omega⟩

theorem freshPrimeBudget {u t P r : ℕ} (hu : 0 < u) (hdef : u.Deficient)
    (ht : 1 < t) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hratio : 2 < u.abundancyIndex * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - ∑ d ∈ u.divisors, d) * t < 2 * r * u ∧
      (P - 2 * r) * u < P * (∑ d ∈ u.properDivisors, d) := by
  have hsum : (∑ d ∈ u.divisors, d) = (∑ d ∈ u.properDivisors, d) + u :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hus : u ≤ ∑ d ∈ u.divisors, d := by omega
  have hs : (∑ d ∈ u.divisors, d) ≤ 2 * u := by
    unfold Nat.Deficient at hdef
    omega
  have h := freshPrimeBudget_of_ratio hu ht hus hs hP hPt hratio
  simpa only [hsum, Nat.add_sub_cancel_right] using h

theorem abundancyIndex_le_pow_of_fresh_primes {v t r : ℕ} (hv : 0 < v) (ht : 1 < t)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ p ∈ v.primeFactors, t ≤ p) :
    v.abundancyIndex ≤ ((t : ℚ) / ((t : ℚ) - 1)) ^ r := by
  let localIndex (p : ℕ) : ℚ :=
    (∑ i ∈ Finset.range (v.factorization p + 1), (p : ℚ) ^ i) /
      (p : ℚ) ^ v.factorization p
  have hindex : v.abundancyIndex = ∏ p ∈ v.primeFactors, localIndex p := by
    have hsigma := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (k := 1) hv.ne'
    rw [ArithmeticFunction.sigma_one_apply] at hsigma
    simp only [mul_one] at hsigma
    rw [Nat.abundancyIndex, hsigma]
    conv_lhs => arg 2; rw [Nat.prod_primeFactors_pow_factorization hv.ne']
    simp only [localIndex, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, ← Finset.prod_div_distrib]
  have htq : (1 : ℚ) < t := by exact_mod_cast ht
  have hone : (1 : ℚ) ≤ (t : ℚ) / ((t : ℚ) - 1) := by
    exact (one_le_div (sub_pos.mpr htq)).mpr (by linarith)
  rw [hindex]
  refine (Finset.prod_le_prod (g := fun _ => (t : ℚ) / ((t : ℚ) - 1))
    (fun p _ => ?_) (fun p hp => ?_)).trans ?_
  · unfold localIndex
    exact div_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg p) _)
      (pow_nonneg (Nat.cast_nonneg p) _)
  · have hpq : (t : ℚ) ≤ p := by exact_mod_cast hmin p hp
    have hpq1 := htq.trans_le hpq
    calc
      localIndex p ≤ (p : ℚ) / ((p : ℚ) - 1) := by
        unfold localIndex
        rw [div_le_div_iff₀ (pow_pos (show (0 : ℚ) < p by linarith) _) (sub_pos.mpr hpq1),
          geom_sum_mul, pow_succ]
        linarith
      _ ≤ (t : ℚ) / ((t : ℚ) - 1) := by
        rw [div_le_div_iff₀ (sub_pos.mpr hpq1) (sub_pos.mpr htq)]
        nlinarith
  · rw [Finset.prod_const]
    exact pow_le_pow_right₀ hone hcard

theorem freshPrimeBudget_of_coprime_completion {u v t P r : ℕ}
    (hdef : u.Deficient) (hcop : u.Coprime v) (habund : (u * v).Abundant)
    (ht : 1 < t) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ p ∈ v.primeFactors, t ≤ p) :
    (2 * u - ∑ d ∈ u.divisors, d) * t < 2 * r * u ∧
      (P - 2 * r) * u < P * (∑ d ∈ u.properDivisors, d) := by
  have hu := Nat.pos_of_mul_pos_right habund.pos
  have hv := Nat.pos_of_mul_pos_left habund.pos
  have hidx := Nat.abundant_iff_two_lt_abundancyIndex.mp habund
  have hmul : (u * v).abundancyIndex = u.abundancyIndex * v.abundancyIndex := by
    simp only [Nat.abundancyIndex, hcop.sum_divisors_mul, Nat.cast_mul, div_mul_div_comm]
  rw [hmul] at hidx
  have huindex : 0 ≤ u.abundancyIndex := by unfold Nat.abundancyIndex; positivity
  exact freshPrimeBudget hu hdef ht hP hPt
    (hidx.trans_le (mul_le_mul_of_nonneg_left
      (abundancyIndex_le_pow_of_fresh_primes hv ht hcard hmin) huindex))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem coprime_coordinateProduct {p : ℕ} {xs : Coordinates} (hp : p.Prime)
    (hv : ∀ x ∈ xs, x.1.Prime) (hf : ∀ x ∈ xs, p ≠ x.1) : p.Coprime (number xs) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro w hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  rw [← pow_one p]
  exact Nat.coprime_pow_primes _ _ hp (hv x hx) (hf x hx)

theorem cover_proper_central {n lo hi : ℕ}
    (h : Covered n.properDivisors lo hi) (hlo : lo ≤ hi)
    (hhi : hi ≤ ∑ d ∈ n.properDivisors, d)
    (hmid : (∑ d ∈ n.properDivisors, d) / 2 ≤ hi) :
    Covered n.properDivisors lo ((∑ d ∈ n.properDivisors, d) - lo) := by
  intro x hx hy
  by_cases hx' : x ≤ hi
  · exact h x hx hx'
  · exact subsetSumIntervalReflect h hlo hhi x (by omega) hy

structure CentralCoverData where
  seed : List ℕ
  growth : List ℕ
  low : ℕ
  seedHigh : ℕ

def CentralCoverData.ok (data : CentralCoverData) (n total : ℕ) : Bool :=
  let high := data.seedHigh + data.growth.sum
  divisorListOk n (data.seed ++ data.growth) &&
    bitIntervalOk data.seed data.low data.seedHigh &&
    growIntervalOk data.low data.seedHigh data.growth &&
    decide (data.low ≤ high ∧ high ≤ total ∧ total / 2 ≤ high)

theorem CentralCoverData.sound {data : CentralCoverData} {n total : ℕ}
    (hsum : ∑ d ∈ n.properDivisors, d = total) (h : data.ok n total = true) :
    Covered n.properDivisors data.low (total - data.low) := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← hsum]
  exact cover_proper_central (cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2)
    h.2.1 (hsum.symm ▸ h.2.2.1) (hsum.symm ▸ h.2.2.2)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem affine_mul_bound_of_le {base u a b c : ℕ}
    (hbase : 0 < base) (hu : base ≤ u) (h : a * base + c ≤ b * base) :
    a * u + c ≤ b * u := by
  have hab : a ≤ b := (Nat.mul_le_mul_right_iff hbase).mp (le_trans (Nat.le_add_right _ _) h)
  have hd := Nat.mul_le_mul_left (b - a) hu
  have hb := Nat.sub_add_cancel hab
  have hb₁ := congrArg (· * base) hb
  have hb₂ := congrArg (· * u) hb
  rw [Nat.add_mul] at hb₁ hb₂
  omega

def FreshIntervalBudget (base P r C G M : ℕ) : Prop :=
  let R := base * (P - 2 * r)
  let Z := base * P
  let K := (2 * C - 1) * P
  2 * r * G * Z + M * K ≤ M * R ∧ Z + K ≤ (P + 1) * R

instance (base P r C G M : ℕ) : Decidable (FreshIntervalBudget base P r C G M) := by
  unfold FreshIntervalBudget
  infer_instance

theorem FreshIntervalBudget.lift {base P r C G M u v p a : ℕ}
    (hbudget : FreshIntervalBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPt : P ≤ p)
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hdef : u.Deficient)
    (hcop : u.Coprime v) (hA : (u * v).Abundant)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ q ∈ v.primeFactors, p ≤ q)
    (hM : M ∣ 2 * u - ∑ d ∈ u.divisors, d) (hgap : GapUpTo u G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * p ^ a).properDivisors C ((∑ d ∈ (u * p ^ a).properDivisors, d) - C) := by
  let T := ∑ d ∈ u.properDivisors, d
  let delta := 2 * u - ∑ d ∈ u.divisors, d
  let k := 2 * C - 1
  have hu := hbase.trans_le hle
  have hp0 : 0 < P := Nat.zero_le _ |>.trans_lt hP
  have hT : T < u := hdef
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
  have hdelta : 0 < delta := by dsimp [delta, T] at *; omega
  have hM0 : 0 < M := Nat.pos_of_dvd_of_pos hM hdelta
  have hMle := Nat.le_of_dvd hdelta hM
  have ⟨hpbound, hTbound⟩ :=
    freshPrimeBudget_of_coprime_completion hdef hcop hA hp.one_lt hP.le hPt hcard hmin
  change delta * p < 2 * r * u at hpbound
  change (P - 2 * r) * u < P * T at hTbound
  have ha₁ : (2 * r * G * P) * u + M * (k * P) ≤ (M * (P - 2 * r)) * u := by
    apply affine_mul_bound_of_le hbase hle
    simpa only [FreshIntervalBudget, k, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hbudget.1
  have hb₁ : p * G + k ≤ T := by
    apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hM0 hp0)).mp
    calc
      (p * G + k) * (M * P) ≤ (2 * r * G * P) * u + M * (k * P) := by
        have hm := Nat.mul_le_mul_right (G * P)
          ((Nat.mul_le_mul_right p hMle).trans hpbound.le)
        rw [Nat.add_mul]
        apply Nat.add_le_add
        · simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hm
        · exact le_of_eq (by ac_rfl)
      _ ≤ (M * (P - 2 * r)) * u := ha₁
      _ ≤ T * (M * P) := by
        simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
          Nat.mul_le_mul_left M hTbound.le
  have ha₂ : P * u + k * P ≤ ((P + 1) * (P - 2 * r)) * u := by
    apply affine_mul_bound_of_le hbase hle
    simpa only [FreshIntervalBudget, k, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hbudget.2
  have hb₂ : u + k ≤ (p + 1) * T := by
    apply (Nat.mul_le_mul_right_iff hp0).mp
    calc
      (u + k) * P = P * u + k * P := by rw [Nat.add_mul, mul_comm u P]
      _ ≤ ((P + 1) * (P - 2 * r)) * u := ha₂
      _ ≤ ((P + 1) * T) * P := by
        simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
          Nat.mul_le_mul_left (P + 1) hTbound.le
      _ ≤ ((p + 1) * T) * P := by
        exact Nat.mul_le_mul_right P (Nat.mul_le_mul_right T (Nat.succ_le_succ hPt))
  have ha := cover_raise_coprime_prime_power_add (a := 0) hu hp hpu hC
    (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _) hgap.prefixGapBound_sort
  simp only [pow_zero, mul_one, zero_add, pow_one] at ha
  refine ha hcover (by dsimp [k] at hb₁; omega) ?_ a
  change u + 2 * C ≤ T + p * T + 1
  rw [Nat.add_mul, Nat.one_mul] at hb₂
  dsimp [k] at hb₂
  omega

theorem properDivisors_subset_of_dvd {u v : ℕ} (hv : 0 < v) (huv : u ∣ v) :
    u.properDivisors ⊆ v.properDivisors := by
  intro d h
  obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp h
  exact Nat.mem_properDivisors.mpr ⟨hd.trans huv, hlt.trans_le (Nat.le_of_dvd hv huv)⟩

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def properSum (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

theorem sumDivisors_fresh_pow {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) :
    (∑ d ∈ (u * q ^ a).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (a + 1), q ^ j := by
  rw [((hq.coprime_iff_not_dvd.mpr hqu).symm.pow_right a).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hq]

theorem properSum_fresh_pow_step {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) :
    properSum (u * q ^ (a + 1)) = properSum (u * q ^ a) + q ^ (a + 1) * properSum u +
      u * q ^ a := by
  have h := calc
    (∑ d ∈ (u * q ^ (a + 1)).divisors, d) =
        (∑ d ∈ u.divisors, d) * ∑ j ∈ range (a + 1 + 1), q ^ j :=
      sumDivisors_fresh_pow hq hqu (a + 1)
    _ = (∑ d ∈ (u * q ^ a).divisors, d) + (∑ d ∈ u.divisors, d) * q ^ (a + 1) := by
      rw [sum_range_succ, Nat.mul_add, sumDivisors_fresh_pow hq hqu a]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ a),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u), Nat.add_mul,
    mul_comm (∑ d ∈ u.properDivisors, d)] at h
  unfold properSum
  omega

theorem properSum_scale_le_fresh_pow {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) : q * properSum (u * q ^ a) ≤ properSum (u * q ^ (a + 1)) := by
  have h : (∑ d ∈ (u * q ^ (a + 1)).divisors, d) =
      q * (∑ d ∈ (u * q ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_fresh_pow hq hqu (a + 1), sumDivisors_fresh_pow hq hqu a,
      geom_sum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have hscale : u * q ^ (a + 1) = q * (u * q ^ a) := by
    rw [pow_succ]
    ac_rfl
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ a), Nat.mul_add] at h
  conv at h =>
    lhs
    arg 2
    rw [hscale]
  unfold properSum
  omega

theorem cover_raise_fresh_pow_alternate {u q a C G : ℕ} {ds : List ℕ}
    (hu : 1 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors.erase 1) (hgap : PrefixGapBound (G + 1) ds) :
    let m := u * q ^ a
    let v := q ^ (a + 1)
    let T := properSum m
    Covered m.properDivisors C (T - C) →
      v + 2 * C ≤ T + 1 →
      m + 2 * C ≤ T + v + 1 →
      v * G + 2 * C ≤ T + m + 1 →
      Covered (u * q ^ (a + 1)).properDivisors C (properSum (u * q ^ (a + 1)) - C) := by
  intro m v T hcover hfirst hsecond hthird
  let n := u * q ^ (a + 1)
  let ws := ds.map (v * ·)
  have hv : 0 < v := pow_pos hq.pos _
  have hm : 0 < m := Nat.mul_pos (Nat.zero_lt_one.trans hu) (pow_pos hq.pos _)
  have hn : n = m * q := by simp only [n, m, pow_succ, mul_assoc]
  have hvnot : ¬ v ∣ m := by
    intro h
    apply hqu
    apply (Nat.mul_dvd_mul_iff_left (pow_pos hq.pos a)).mp
    simpa only [v, m, pow_succ, mul_comm q, mul_comm u] using h
  have hvm : v ≠ m := fun he => hvnot (he ▸ dvd_rfl)
  have hvfresh : v ∉ m.properDivisors := fun h => hvnot (Nat.mem_properDivisors.mp h).1
  have hmfresh : m ∉ insert v m.properDivisors := by
    intro h
    rcases Finset.mem_insert.mp h with he | hm'
    · exact hvm he.symm
    · exact Nat.self_notMem_properDivisors hm'
  have hcover₁ := subsetSumIntervalInsert hvfresh hcover (by omega : C + v ≤ T - C + 1)
  have hcover₂ := subsetSumIntervalInsert hmfresh hcover₁ (by omega : C + m ≤ T - C + v + 1)
  have hinterval : Covered (insert m (insert v m.properDivisors)) C (T + v + m - C) := by
    rwa [show T + v + m - C = T - C + v + m by omega]
  have hval {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, e ≠ 1 ∧ d = v * e := by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    have hei := Finset.mem_erase.mp (hds ▸ List.mem_toFinset.mpr he)
    exact ⟨e, hei.2, hei.1, heq.symm⟩
  have hdisjoint : Disjoint (insert m (insert v m.properDivisors)) ws.toFinset := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨e, _, he, rfl⟩ := hval hd'
    rcases Finset.mem_insert.mp hd with hm' | hd
    · exact hvnot ⟨e, hm'.symm⟩
    rcases Finset.mem_insert.mp hd with hv' | hd
    · apply he
      apply mul_left_cancel₀ hv.ne'
      simpa only [mul_one] using hv'
    · exact hvnot ((dvd_mul_right v e).trans (Nat.mem_properDivisors.mp hd).1)
  have hws : ws.Nodup := hnd.map (mul_right_injective₀ hv.ne')
  have hwidth : v * (G + 1) + 2 * C ≤ T + v + m + 1 := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hfinal := cover_of_fresh_prefixGapBound hinterval hws hdisjoint (hgap.scale v) hwidth
  have hsub : insert m (insert v m.properDivisors) ∪ ws.toFinset ⊆ n.properDivisors := by
    have hmlt : m < n := by
      rw [hn]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hm
    have hmdvd : m ∣ n := hn ▸ dvd_mul_right m q
    intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · rcases Finset.mem_insert.mp hd with rfl | hd
      · exact Nat.mem_properDivisors.mpr ⟨hmdvd, hmlt⟩
      rcases Finset.mem_insert.mp hd with rfl | hd
      · refine Nat.mem_properDivisors.mpr ⟨dvd_mul_left v u, ?_⟩
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hu hv
      · obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
        exact Nat.mem_properDivisors.mpr ⟨hdvd.trans hmdvd, hlt.trans hmlt⟩
    · obtain ⟨e, he, _, rfl⟩ := hval hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [mul_comm u v]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left v hdvd, Nat.mul_lt_mul_of_pos_left hlt hv⟩
  have hone : 1 ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, hu⟩
  have hsum : ds.sum + 1 = properSum u := by
    rw [← sum_toFinset_of_nodup hnd, hds]
    exact Finset.sum_erase_add _ (fun d => d) hone
  have hscaled : ws.sum = v * ds.sum := by
    simpa only [List.map_id, ws, id_eq] using List.sum_map_mul_left ds id v
  have htotal : properSum n = T + v + m + ws.sum := by
    rw [show properSum n = T + v * properSum u + m from properSum_fresh_pow_step hq hqu a,
      ← hsum, hscaled, Nat.mul_add, Nat.mul_one]
    ac_rfl
  change Covered n.properDivisors C (properSum n - C)
  rw [htotal]
  exact cover_mono hsub hfinal

theorem cover_coprime_prime_power_alternate {u q C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (hC : 0 < C)
    (hgap : GapUpTo u G) :
    let T := ∑ d ∈ u.properDivisors, d
    Covered u.properDivisors C (T - C) →
    q + 2 * C ≤ T + 1 →
    u + 2 * C ≤ T + q + 1 →
    q * G + 2 * C ≤ T + u + 1 →
    ∀ a : ℕ, Covered (u * q ^ a).properDivisors C ((∑ d ∈ (u * q ^ a).properDivisors, d) - C) := by
  intro T hcover hfirst hsecond hthird
  have hu' : 1 < u := by
    by_contra! h
    have he : u = 1 := by omega
    have hT : T = 0 := by simp [T, he]
    have hp := hq.one_lt
    omega
  let ds := (u.properDivisors.erase 1).sort
  have hone : 1 ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, hu'⟩
  have hs : u.properDivisors.sort = 1 :: ds := by
    calc
      _ = (insert 1 (u.properDivisors.erase 1)).sort := by rw [Finset.insert_erase hone]
      _ = _ := by
        apply Finset.sort_insert (· ≤ ·)
        · intro d hd
          have hdiv := (Nat.mem_properDivisors.mp ((Finset.mem_erase.mp hd).2)).1
          exact Nat.pos_of_dvd_of_pos hdiv hu
        · simp
  have hds : ds.toFinset = u.properDivisors.erase 1 := Finset.sort_toFinset _ _
  have hrest : PrefixGapBound (G + 1) ds := by
    have hg := hgap.prefixGapBound_sort
    rw [hs] at hg
    exact hg.2
  let M (a : ℕ) := u * q ^ a
  let V (a : ℕ) := q ^ (a + 1)
  let S (a : ℕ) := properSum (M a)
  have hpush {x y : ℕ} (h : x + 2 * C ≤ y + 1) : q * x + 2 * C ≤ q * y + 1 := by
    have hm := Nat.mul_le_mul_left q (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Nat.le_mul_of_pos_left (2 * C - 1) hq.pos
    omega
  have hall (a : ℕ) : Covered (M a).properDivisors C (S a - C) ∧
      V a + 2 * C ≤ S a + 1 ∧ M a + 2 * C ≤ S a + V a + 1 ∧
      V a * G + 2 * C ≤ S a + M a + 1 := by
    induction a with
    | zero => simpa [M, V, S, properSum, T] using ⟨hcover, hfirst, hsecond, hthird⟩
    | succ a ih =>
      obtain ⟨hc, h₁, h₂, h₃⟩ := ih
      have hm : M (a + 1) = q * M a := by unfold M; rw [pow_succ]; ac_rfl
      have hv : V (a + 1) = q * V a := by simp only [V, pow_succ']
      have hs : q * S a ≤ S (a + 1) := properSum_scale_le_fresh_pow hq hqu a
      refine ⟨cover_raise_fresh_pow_alternate (a := a) hu' hq hqu
          (Finset.sort_nodup _ _) hds hrest hc h₁ h₂ h₃, ?_, ?_, ?_⟩
      · rw [hv]
        exact (hpush h₁).trans (Nat.add_le_add_right hs 1)
      · rw [hm, hv]
        have hh := hpush h₂
        rw [Nat.mul_add] at hh
        exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hs _) 1)
      · rw [hv, mul_assoc, hm]
        have hh := hpush h₃
        rw [Nat.mul_add] at hh
        exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hs _) 1)
  intro a
  exact (hall a).1

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def FreshTwoCaseBudget (base P r C G M : ℕ) : Prop :=
  let R := base * (P - 2 * r)
  let Z := base * P
  let K := (2 * C - 1) * P
  2 * r * Z + M * K ≤ M * R ∧
    Z + K ≤ (P + 1) * R ∧
    2 * r * G * Z + M * K ≤ M * (R + Z) ∧
    2 * r * G * base + (G + 1) * K ≤ R

instance (base P r C G M : ℕ) : Decidable (FreshTwoCaseBudget base P r C G M) := by
  unfold FreshTwoCaseBudget
  infer_instance

theorem affine_mul_mono {base u a b c : ℕ}
    (hb : 0 < base) (hu : base ≤ u) (h : a * base + c ≤ b * base) :
    a * u + c ≤ b * u := by
  have hab : a ≤ b := (Nat.mul_le_mul_right_iff hb).mp (le_trans (Nat.le_add_right _ _) h)
  have hbase : c ≤ (b - a) * base := by
    have he := congrArg (· * base) (Nat.sub_add_cancel hab)
    rw [Nat.add_mul] at he
    omega
  have hnew := hbase.trans (Nat.mul_le_mul_left _ hu)
  have he := congrArg (· * u) (Nat.sub_add_cancel hab)
  rw [Nat.add_mul] at he
  omega

theorem FreshTwoCaseBudget.alternatives {base u T P r C G M p : ℕ}
    (h : FreshTwoCaseBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPp : P ≤ p) (hT : T < u)
    (hM : M ∣ u - T) (hprime : (u - T) * p < 2 * r * u)
    (hratio : (P - 2 * r) * u < P * T) :
    (p * G + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ (p + 1) * T + 1) ∨
    (p + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ T + p + 1 ∧
      p * G + 2 * C ≤ T + u + 1) := by
  let k := 2 * C - 1
  let R := (P - 2 * r) * u
  have hPpos : 0 < P := by omega
  have hdelta : 0 < u - T := by omega
  have hMpos : 0 < M := Nat.pos_of_dvd_of_pos hM hdelta
  have hMle : M ≤ u - T := Nat.le_of_dvd hdelta hM
  have hMp : M * p ≤ 2 * r * u := ((Nat.mul_le_mul_right p hMle).trans_lt hprime).le
  have hk₂ : k + 1 = 2 * C := by dsimp [k]; omega
  change 2 * r * (base * P) + M * (k * P) ≤ M * (base * (P - 2 * r)) ∧
    base * P + k * P ≤ (P + 1) * (base * (P - 2 * r)) ∧
    2 * r * G * (base * P) + M * (k * P) ≤ M * (base * (P - 2 * r) + base * P) ∧
    2 * r * G * base + (G + 1) * (k * P) ≤ base * (P - 2 * r) at h
  have ha : 2 * r * (u * P) + M * (k * P) ≤ M * R := by
    have hx : (2 * r * P) * base + M * (k * P) ≤ (M * (P - 2 * r)) * base :=
      by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.1
    simpa only [R, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using affine_mul_mono hbase hle hx
  have hb : u * P + k * P ≤ (P + 1) * R := by
    have hx : P * base + k * P ≤ ((P + 1) * (P - 2 * r)) * base :=
      by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.2.1
    simpa only [R, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using affine_mul_mono hbase hle hx
  have hc : 2 * r * G * (u * P) + M * (k * P) ≤ M * (R + P * u) := by
    have hx : (2 * r * G * P) * base + M * (k * P) ≤
        (M * (P - 2 * r + P)) * base := by
      simp only [Nat.mul_add, Nat.add_mul]
      simpa only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.2.2.1
    have hv := affine_mul_mono hbase hle hx
    simpa only [R, Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hv
  have hd : 2 * r * G * u + (G + 1) * (k * P) ≤ R := by
    apply affine_mul_mono hbase hle
    simpa only [Nat.mul_comm (P - 2 * r) base] using h.2.2.2
  have hR : R ≤ P * T := hratio.le
  have hqk : p + k ≤ T := by
    apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hMpos hPpos)).mp
    calc
      (p + k) * (M * P) = (M * p) * P + M * (k * P) := by rw [Nat.add_mul]; ac_rfl
      _ ≤ 2 * r * (u * P) + M * (k * P) := by
        simpa only [Nat.mul_assoc] using Nat.add_le_add_right (Nat.mul_le_mul_right P hMp) _
      _ ≤ M * R := ha
      _ ≤ T * (M * P) := by
        simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_left M hR
  have hlast : u + k ≤ (p + 1) * T := by
    apply (Nat.mul_le_mul_right_iff hPpos).mp
    rw [Nat.add_mul]
    calc
      _ ≤ (P + 1) * R := hb
      _ ≤ (P + 1) * (P * T) := Nat.mul_le_mul_left _ hR
      _ ≤ (p + 1) * T * P := by
        have hm := Nat.mul_le_mul_right (P * T) (Nat.succ_le_succ hPp)
        simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hm
  by_cases hsmall : p * G + k ≤ T
  · left
    omega
  · right
    have hscaled : p * G + k ≤ T + u := by
      apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hMpos hPpos)).mp
      calc
        (p * G + k) * (M * P) = (M * p) * (G * P) + M * (k * P) := by rw [Nat.add_mul]; ac_rfl
        _ ≤ 2 * r * G * (u * P) + M * (k * P) := by
          simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.add_le_add_right (Nat.mul_le_mul_right (G * P) hMp) _
        _ ≤ M * (R + P * u) := hc
        _ ≤ (T + u) * (M * P) := by
          simpa only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.mul_le_mul_left M (Nat.add_le_add_right hR (P * u))
    have hmiss : G * (u - T + k) + k ≤ T := by
      apply (Nat.mul_le_mul_right_iff hPpos).mp
      have huT : (u - T) * P + T * P = u * P := by rw [← Nat.add_mul, Nat.sub_add_cancel hT.le]
      have hd₀ : P * u - T * P ≤ 2 * r * u := by
        have hsum : R + 2 * r * u = P * u := by
          unfold R
          rw [← Nat.add_mul, Nat.sub_add_cancel hP.le]
        have hRT : R ≤ T * P := by simpa only [Nat.mul_comm T P] using hR
        exact Nat.sub_le_iff_le_add.mpr (by
          rw [← hsum, Nat.add_comm]
          exact Nat.add_le_add_left hRT _)
      have he := Nat.mul_le_mul_left G hd₀
      have hd₁ : (u - T) * P = P * u - T * P := by
        rw [Nat.mul_comm P u]
        omega
      rw [← hd₁] at he
      calc
        _ = G * ((u - T) * P) + (G + 1) * (k * P) := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
          ac_rfl
        _ ≤ 2 * r * G * u + (G + 1) * (k * P) := by
          simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.add_le_add_right he ((G + 1) * (k * P))
        _ ≤ R := hd
        _ ≤ T * P := by simpa only [Nat.mul_comm T P] using hR
    have hwide : u - T + k < p := by
      by_contra! hm
      have hx := Nat.mul_le_mul_right G hm
      rw [Nat.mul_comm (u - T + k) G] at hx
      omega
    exact ⟨by omega, by omega, by omega⟩

theorem FreshTwoCaseBudget.lift {base P r C G M u v p a : ℕ}
    (hbudget : FreshTwoCaseBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPt : P ≤ p)
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hdef : u.Deficient)
    (hcop : u.Coprime v) (hA : (u * v).Abundant)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ q ∈ v.primeFactors, p ≤ q)
    (hM : M ∣ 2 * u - ∑ d ∈ u.divisors, d) (hgap : GapUpTo u G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * p ^ a).properDivisors C ((∑ d ∈ (u * p ^ a).properDivisors, d) - C) := by
  let T := ∑ d ∈ u.properDivisors, d
  have hsum : (∑ d ∈ u.divisors, d) = T + u := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hdeficiency : 2 * u - (∑ d ∈ u.divisors, d) = u - T := by rw [hsum]; omega
  obtain ⟨hprime, hratio⟩ :=
    freshPrimeBudget_of_coprime_completion hdef hcop hA hp.one_lt hP.le hPt hcard hmin
  rw [hdeficiency] at hprime hM
  obtain ⟨hw, hlast⟩ | ⟨hfirst, hsecond, hthird⟩ :=
    hbudget.alternatives hbase hle hC hP hPt hdef hM hprime hratio
  · have hstep := cover_raise_coprime_prime_power_add (a := 0) (hbase.trans_le hle) hp hpu hC
      (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _) hgap.prefixGapBound_sort
    simp only [pow_zero, mul_one, zero_add, pow_one] at hstep
    apply hstep hcover hw _ a
    change u + 2 * C ≤ T + p * T + 1
    calc
      _ ≤ (p + 1) * T + 1 := hlast
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]; ac_rfl
  · exact cover_coprime_prime_power_alternate (hbase.trans_le hle) hp hpu hC hgap
      hcover hfirst hsecond hthird a

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def CentralCoverData.growUntil (low target : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | high, d :: ds =>
    if high < target && low + d ≤ high + 1 then
      d :: CentralCoverData.growUntil low target (high + d) ds
    else []

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem properSum_of_validCoordinates {fs : Coordinates} (hv : PrimeCoordinates fs) :
    ∑ d ∈ (number fs).properDivisors, d = divisorSum fs - number fs := by
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number fs)
  rw [← divisorSum_eq hv] at hs
  omega

theorem CentralCoverData.seed_sound {data : CentralCoverData} {n T : ℕ}
    (hok : data.ok n T = true) : data.seed.Nodup ∧ data.seed.toFinset ⊆ n.properDivisors := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hnodup, hseed⟩ := divisorListOk_sound hok.1.1.1
  refine ⟨(List.nodup_append.mp hnodup).1, ?_⟩
  intro x hx
  exact hseed (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx)))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

inductive ClosedBelowCuts (B : ℕ) : List Box → Prop
  | nil : ClosedBelowCuts B []
  | cons {b : Box} {bs : List Box} :
      b.ClosedBelow B → ClosedBelowCuts B bs → ClosedBelowCuts B (b :: bs)

theorem ClosedBelowCuts.closedOfMem {B : ℕ} {cuts : List Box} (hcuts : ClosedBelowCuts B cuts)
    {b : Box} (hb : b ∈ cuts) : b.ClosedBelow B := by
  induction hcuts with
  | nil => simp at hb
  | cons hd _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hd
    · exact ih hb

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def CoverInv (u C G : ℕ) (NS : List ℕ) : Prop :=
  0 < C ∧ 0 < G ∧ C ≤ u ∧ 2 * C ≤ ∑ d ∈ u.properDivisors, d ∧
    Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C) ∧
    DenseLowSums u.properDivisors C G ∧
    ∀ x, x < C → x ∉ NS → HasSubsetSum u.properDivisors x

def coverNS (seed : List ℕ) (C : ℕ) : List ℕ :=
  (List.range C).filter fun x => !(subsetBits seed).testBit x

def coverCtxOk (fs : Coordinates) (data : CentralCoverData) (G : ℕ) : Bool :=
  let u := number fs
  let T := divisorSum fs - u
  data.ok u T && decide (0 < data.low ∧ 0 < G ∧ data.low ≤ u ∧ 2 * data.low ≤ T) &&
    lowDensityOk data.seed data.low G

def sizeLiftOk (B C G : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | _, _, _, 0 => true
  | base, Tl, P, rem + 1 =>
    decide (B ≤ base * ((Tl + 1 - 2 * C) / G + 1) ^ (rem + 1)) &&
      sizeLiftOk B C G (base * P) (Tl * P) (P + 2) rem

theorem hole_residue_of_inverse {u s w sw x' g A D inv : ℕ} (hg : 0 < g) (hApos : 0 < A)
    (hA : s = g * A) (hD : 2 * u = g * D) (hinv : (D * inv) % A = 1 % A)
    (heq : s * sw = 2 * u * w + g * x') :
    w % A = ((A - x' % A) * inv) % A := by
  have h1 : A * sw = D * w + x' := by
    have h : g * (A * sw) = g * (D * w + x') := by
      rw [hA, hD] at heq
      linarith
    exact Nat.eq_of_mul_eq_mul_left hg h
  have hinvm : D * inv ≡ 1 [MOD A] := hinv
  have h2 : D * w + x' ≡ 0 [MOD A] :=
    (Nat.modEq_zero_iff_dvd).2 ⟨sw, by linarith⟩
  have h3 : w + inv * x' ≡ 0 [MOD A] := by
    calc w + inv * x' = w * 1 + inv * x' := by ring
      _ ≡ w * (D * inv) + inv * x' [MOD A] := (hinvm.mul_left w).symm.add_right _
      _ = inv * (D * w + x') := by ring
      _ ≡ inv * 0 [MOD A] := h2.mul_left inv
      _ = 0 := by ring
  have hdvd : A ∣ A - x' % A + x' := by
    have hlt := Nat.mod_lt x' hApos
    have hdm := Nat.div_add_mod x' A
    refine ⟨1 + x' / A, ?_⟩
    rw [mul_add, mul_one]
    omega
  have h4 : ((A - x' % A) * inv) % A + inv * x' ≡ 0 [MOD A] := by
    calc ((A - x' % A) * inv) % A + inv * x'
        ≡ (A - x' % A) * inv + inv * x' [MOD A] :=
          (Nat.mod_modEq _ _).add_right _
      _ = inv * (A - x' % A + x') := by ring
      _ ≡ inv * 0 [MOD A] :=
          (((Nat.modEq_zero_iff_dvd).2 hdvd)).mul_left inv
      _ = 0 := by ring
  have h5 : w + inv * x' ≡ ((A - x' % A) * inv) % A + inv * x' [MOD A] :=
    h3.trans h4.symm
  have h6 : w ≡ ((A - x' % A) * inv) % A [MOD A] := Nat.ModEq.add_right_cancel' _ h5
  have h7 : w % A = (((A - x' % A) * inv) % A) % A := h6
  rw [h7, Nat.mod_mod]

theorem hole_excluded_of_inverse {u s w sw x' g A D inv B : ℕ} (hg : 0 < g)
    (hA : s = g * A) (hD : 2 * u = g * D) (hinv : (D * inv) % A = 1 % A)
    (heq : s * sw = 2 * u * w + g * x')
    (hB : B ≤ u * (((A - x' % A) * inv) % A)) : B ≤ u * w := by
  rcases Nat.eq_zero_or_pos A with h0 | hpos
  · subst h0
    have h : ((0 - x' % 0) * inv) % 0 = 0 := by simp
    rw [h, mul_zero] at hB
    exact le_trans hB (Nat.zero_le _)
  · have hr := hole_residue_of_inverse hg hpos hA hD hinv heq
    rw [← hr] at hB
    exact le_trans hB (Nat.mul_le_mul_left u (Nat.mod_le w A))

theorem last_prime_excess {u s q x : ℕ} (hdef : s < 2 * u)
    (heq : s * (q + 1) = 2 * u * q + x) :
    x ≤ s ∧ (2 * u - s) ∣ (s - x) ∧ (s - x) / (2 * u - s) = q := by
  obtain ⟨d, hd⟩ : ∃ d, 2 * u = s + d := ⟨2 * u - s, by omega⟩
  have hd' : 2 * u - s = d := by omega
  have hdpos : 0 < d := by omega
  rw [hd] at heq
  have hs : s = d * q + x := by linarith
  have hsx : s - x = d * q := by omega
  rw [hd', hsx]
  refine ⟨by omega, ⟨q, rfl⟩, Nat.mul_div_cancel_left q hdpos⟩

theorem excess_dvd_of_gcd {u s sw w x : ℕ} (heq : s * sw = 2 * u * w + x) :
    Nat.gcd (2 * u) s ∣ x := by
  have h1 : Nat.gcd (2 * u) s ∣ 2 * u * w := Dvd.dvd.mul_right (Nat.gcd_dvd_left _ _) w
  have h2 : Nat.gcd (2 * u) s ∣ s * sw := Dvd.dvd.mul_right (Nat.gcd_dvd_right _ _) sw
  rw [heq] at h2
  exact (Nat.dvd_add_right h1).1 h2

theorem powerSum_mul_pred (q b : ℕ) (hq : 1 ≤ q) :
    powerSum q b * (q - 1) + 1 = q ^ (b + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  induction b with
  | zero => simp [powerSum]
  | succ b ih =>
    rw [powerSum]
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [pow_succ (k + 1) (b + 1)]
    linarith

theorem last_prime_bound {u s q b : ℕ} (hu : 0 < u) (hq : 2 ≤ q) (hb : 1 ≤ b)
    (hab : 2 * (u * q ^ b) < s * powerSum q b) : (2 * u - s) * q < 2 * u := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hP := powerSum_mul_pred (k + 1) b (by omega)
  simp only [Nat.add_sub_cancel] at hP
  have hspos : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h
      simp at hab
    · exact h
  have h1 : (k + 1) ^ b * (2 * u * k) < (k + 1) ^ b * (s * (k + 1)) := by
    have h2 : 2 * (u * (k + 1) ^ b) * k < s * powerSum (k + 1) b * k :=
      mul_lt_mul_of_pos_right hab (by omega)
    calc (k + 1) ^ b * (2 * u * k) = 2 * (u * (k + 1) ^ b) * k := by ring
      _ < s * powerSum (k + 1) b * k := h2
      _ = s * (powerSum (k + 1) b * k) := by ring
      _ < s * (powerSum (k + 1) b * k + 1) := by
          rw [mul_add, mul_one]; omega
      _ = s * (k + 1) ^ (b + 1) := by rw [hP]
      _ = (k + 1) ^ b * (s * (k + 1)) := by ring
  have h3 := Nat.lt_of_mul_lt_mul_left h1
  by_cases h : 2 * u ≤ s
  · have h0 : 2 * u - s = 0 := by omega
    rw [h0, zero_mul]
    omega
  · obtain ⟨d, hd⟩ : ∃ d, 2 * u = s + d := ⟨2 * u - s, by omega⟩
    have hd' : 2 * u - s = d := by omega
    rw [hd'] 
    rw [hd] at h3 ⊢
    linarith

theorem zone_prime {u s q b : ℕ} (hu : 0 < u) (hq : 2 ≤ q) (hb : 1 ≤ b)
    (hdefq : s * (q + 1) < 2 * (u * q))
    (hab : 2 * (u * q ^ b) < s * powerSum q b) :
    q = s / (2 * u - s) + 1 ∧ ¬ (2 * u - s) ∣ s := by
  have hbound := last_prime_bound hu hq hb hab
  have hs : s < 2 * u := by
    by_contra h
    replace h := not_lt.mp h
    have := Nat.mul_le_mul_right (q + 1) h
    nlinarith
  obtain ⟨d, hd⟩ : ∃ d, 2 * u = s + d := ⟨2 * u - s, by omega⟩
  have hd' : 2 * u - s = d := by omega
  have hdpos : 0 < d := by omega
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  rw [hd'] at hbound ⊢
  have e1 : 2 * (u * (k + 1)) = 2 * u * (k + 1) := by ring
  rw [e1, hd] at hdefq
  rw [hd] at hbound
  have hlo : d * k < s := by nlinarith
  have hhi : s < d * (k + 1) := by nlinarith
  constructor
  · have : s / d = k := Nat.div_eq_of_lt_le (by linarith) (by linarith)
    omega
  · rintro ⟨c, hc⟩
    have h1 : d * k < d * c := by rw [← hc]; exact hlo
    have h2 : d * c < d * (k + 1) := by rw [← hc]; exact hhi
    have h3 := Nat.lt_of_mul_lt_mul_left h1
    have h4 := Nat.lt_of_mul_lt_mul_left h2
    omega

theorem pseudoperfect_of_coverInv {n C G : ℕ} {NS : List ℕ} (h : CoverInv n C G NS)
    (hA : n.Abundant) (hE : (∑ d ∈ n.divisors, d) - 2 * n ∉ NS) : n.Pseudoperfect := by
  obtain ⟨hC, hG, hCn, hCT, hcover, hlow, hsmall⟩ := h
  let T := ∑ d ∈ n.properDivisors, d
  have ha : n < T := hA
  have heq := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  change (∑ d ∈ n.divisors, d) = T + n at heq
  rw [heq, show T + n - 2 * n = T - n by omega] at hE
  have hwitness : HasSubsetSum n.properDivisors (T - n) := by
    by_cases hlt : T - n < C
    · exact hsmall _ hlt hE
    · exact hcover (T - n) (by omega) (by omega)
  obtain ⟨t, ht, hsum⟩ := hwitness
  refine ⟨hA.pos, n.properDivisors \ t, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun v : ℕ => v) ht
  change (∑ v ∈ n.properDivisors \ t, v) + (∑ v ∈ t, v) = T at hdiff
  omega

theorem CoverInv.lift {u C G : ℕ} {NS : List ℕ} (h : CoverInv u C G NS) {p : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u)
    (h1 : p * G + 2 * C ≤ (∑ d ∈ u.properDivisors, d) + 1)
    (h2 : u + 2 * C ≤ (p + 1) * (∑ d ∈ u.properDivisors, d) + 1) (e : ℕ) :
    CoverInv (u * p ^ e) C G NS := by
  obtain ⟨hC, hG, hCu, hCT, hcover, hlow, hsmall⟩ := h
  have hu : 0 < u := by omega
  have hlift := cover_raise_coprime_prime_power_add (a := 0) hu hp hpu hC
    (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _)
    (gapUpTo_of_central_and_low hG hCT hcover hlow).prefixGapBound_sort
  simp only [pow_zero, mul_one, zero_add, pow_one] at hlift
  have hl : u + 2 * C ≤ (∑ d ∈ u.properDivisors, d) + p * (∑ d ∈ u.properDivisors, d) + 1 := by
    simpa only [Nat.add_mul, Nat.one_mul, Nat.add_comm (p * _)] using h2
  have hcov := hlift hcover h1 hl e
  have hpe : 0 < u * p ^ e := Nat.mul_pos hu (pow_pos hp.pos e)
  have hsub := properDivisors_subset_of_dvd hpe (dvd_mul_right u (p ^ e))
  refine ⟨hC, hG, hCu.trans (Nat.le_mul_of_pos_right u (pow_pos hp.pos e)),
    hCT.trans (sum_le_sum_of_subset hsub), hcov, hlow.mono hsub, ?_⟩
  intro x hx hxn
  obtain ⟨t, ht, hs⟩ := hsmall x hx hxn
  exact ⟨t, ht.trans hsub, hs⟩

theorem coverInv_of_data {fs : Coordinates} (hv : PrimeCoordinates fs)
    {data : CentralCoverData} {G : ℕ}
    (hok : data.ok (number fs) (divisorSum fs - number fs) = true)
    (hpos : 0 < data.low ∧ 0 < G ∧ data.low ≤ number fs ∧
      2 * data.low ≤ divisorSum fs - number fs)
    (hdense : DenseLowSums data.seed.toFinset data.low G) :
    CoverInv (number fs) data.low G (coverNS data.seed data.low) := by
  have hps := properSum_of_validCoordinates hv
  obtain ⟨hnodup, hsub⟩ := CentralCoverData.seed_sound hok
  have hcov := CentralCoverData.sound hps hok
  refine ⟨hpos.1, hpos.2.1, hpos.2.2.1, by rw [hps]; exact hpos.2.2.2,
    by rw [hps]; exact hcov,
    hdense.mono hsub, ?_⟩
  intro x hx hxn
  have hbit : (subsetBits data.seed).testBit x = true := by
    by_contra hb
    apply hxn
    simp only [coverNS, List.mem_filter, List.mem_range]
    exact ⟨hx, by simpa using hb⟩
  obtain ⟨t, ht, hs⟩ := testBit_subsetBits hnodup hbit
  exact ⟨t, ht.trans hsub, hs⟩

theorem coverInv_of_coverCtxOk {fs : Coordinates} (hv : PrimeCoordinates fs)
    {data : CentralCoverData} {G : ℕ} (h : coverCtxOk fs data G = true) :
    CoverInv (number fs) data.low G (coverNS data.seed data.low) := by
  simp only [coverCtxOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hok, hpos⟩, hd⟩ := h
  obtain ⟨hnodup, _⟩ := CentralCoverData.seed_sound hok
  exact coverInv_of_data hv hok hpos (lowDensityOk_sound hnodup hd)

def denseFold (bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | G + 1 => denseFold bits G ||| (bits >>> G)

def denseBitsOk (bits C G : ℕ) : Bool :=
  let mask := 2 ^ (C + 1 - G) - 1
  decide ((denseFold bits G &&& mask) = mask)

theorem denseFold_spec (bits : ℕ) (G j : ℕ) (h : (denseFold bits G).testBit j = true) :
    ∃ i, i < G ∧ bits.testBit (j + i) = true := by
  induction G with
  | zero => simp [denseFold] at h
  | succ G ih =>
    simp only [denseFold, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at h
    rcases h with h | h
    · obtain ⟨i, hi, hb⟩ := ih h
      exact ⟨i, by omega, hb⟩
    · exact ⟨G, by omega, by rwa [Nat.add_comm]⟩

theorem denseBitsOk_sound {seed : List ℕ} {C G : ℕ} (hn : seed.Nodup)
    (h : denseBitsOk (subsetBits seed) C G = true) : DenseLowSums seed.toFinset C G := by
  intro j hj
  simp only [denseBitsOk, decide_eq_true_eq] at h
  have h1 := congrArg (fun x => Nat.testBit x j) h
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one] at h1
  have hjm : j < C + 1 - G := by omega
  simp only [hjm, decide_true, Bool.and_true] at h1
  obtain ⟨i, hi, hb⟩ := denseFold_spec _ G j h1
  exact ⟨j + i, by omega, by omega, testBit_subsetBits hn hb⟩

def coverCtxOk2 (fs : Coordinates) (data : CentralCoverData) (G : ℕ) : Bool :=
  let u := number fs
  let T := divisorSum fs - u
  data.ok u T && decide (0 < data.low ∧ 0 < G ∧ data.low ≤ u ∧ 2 * data.low ≤ T) &&
    denseBitsOk (subsetBits data.seed) data.low G

theorem coverInv_of_coverCtxOk2 {fs : Coordinates} (hv : PrimeCoordinates fs)
    {data : CentralCoverData} {G : ℕ} (h : coverCtxOk2 fs data G = true) :
    CoverInv (number fs) data.low G (coverNS data.seed data.low) := by
  simp only [coverCtxOk2, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hok, hpos⟩, hd⟩ := h
  obtain ⟨hnodup, _⟩ := CentralCoverData.seed_sound hok
  exact coverInv_of_data hv hok hpos (denseBitsOk_sound hnodup hd)

theorem sum_properDivisors_mul_ge (u w : ℕ) (hu : 0 < u) (hw : 0 < w) :
    w * ∑ d ∈ u.properDivisors, d ≤ ∑ d ∈ (u * w).properDivisors, d := by
  have hinj : Set.InjOn (fun d => d * w) (u.properDivisors : Set ℕ) := by
    intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_right hw h
  have hsub : u.properDivisors.image (fun d => d * w) ⊆ (u * w).properDivisors := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    rw [Nat.mem_properDivisors] at hd ⊢
    exact ⟨Nat.mul_dvd_mul_right hd.1 w, by nlinarith [hd.2]⟩
  calc w * ∑ d ∈ u.properDivisors, d = ∑ d ∈ u.properDivisors, d * w := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun d _ => mul_comm _ _)
    _ = ∑ x ∈ u.properDivisors.image (fun d => d * w), x := (Finset.sum_image (f := fun x => x) (g := fun d => d * w) hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

theorem pow_length_le_number_of_tailFits {q : ℕ} {ys : Coordinates} (h : TailFits q ys) :
    q ^ ys.length ≤ number ys := by
  induction ys generalizing q with
  | nil => simp [number]
  | cons x ys ih =>
    obtain ⟨q', e⟩ := x
    obtain ⟨hlo, hpos, hprime, hodd, he, ht⟩ := h
    have h1 : (q' + 2) ^ ys.length ≤ number ys := ih ht
    have h2 : q' ^ ys.length ≤ number ys :=
      le_trans (Nat.pow_le_pow_left (by omega) _) h1
    have h3 : q' ≤ q' ^ e := Nat.le_self_pow (by omega) q'
    have hn : number ((q', e) :: ys) = q' ^ e * number ys := number_cons _ _
    rw [hn, List.length_cons, pow_succ]
    calc q ^ ys.length * q ≤ q' ^ ys.length * q' :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hlo _) hlo
      _ ≤ number ys * q' ^ e := Nat.mul_le_mul h2 h3
      _ = q' ^ e * number ys := mul_comm _ _

theorem coverInv_tail_aux {B u C G P : ℕ} {NS : List ℕ}
    (hC : 0 < C) (hG : 0 < G) (hu : 0 < u)
    (hA2 : u + 2 * C ≤ (P + 1) * (∑ d ∈ u.properDivisors, d) + 1) :
    ∀ (ys : Coordinates) (w wmin Pj : ℕ), 0 < w → wmin ≤ w → P ≤ Pj →
      CoverInv (u * w) C G NS → PrimeCoordinates ys → TailFits Pj ys →
      (u * w).Coprime (number ys) → u * w * number ys < B →
      sizeLiftOk B C G (u * wmin) ((∑ d ∈ u.properDivisors, d) * wmin) Pj ys.length = true →
      CoverInv (u * w * number ys) C G NS := by
  intro ys
  induction ys with
  | nil =>
    intro w wmin Pj hw hwmin hPj hinv hv htail hcop hlt hok
    simpa [number] using hinv
  | cons x ys' ih =>
    intro w wmin Pj hw hwmin hPj hinv hv htail hcop hlt hok
    obtain ⟨q, e⟩ := x
    obtain ⟨hPjq, hq2, hqp, hqodd, he, htail'⟩ := htail
    have hn : number ((q, e) :: ys') = q ^ e * number ys' := number_cons _ _
    generalize hT : (∑ d ∈ u.properDivisors, d) = T at hA2 hok
    simp only [List.length_cons, sizeLiftOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hok1, hok2⟩ := hok
    obtain ⟨D, hD⟩ : ∃ D, D = (T * wmin + 1 - 2 * C) / G := ⟨_, rfl⟩
    rw [← hD] at hok1
    have hTx : w * T ≤ ∑ d ∈ (u * w).properDivisors, d := by
      rw [← hT]; exact sum_properDivisors_mul_ge u w hu hw
    have hTl : T * wmin ≤ w * T :=
      calc T * wmin ≤ T * w := Nat.mul_le_mul_left _ hwmin
        _ = w * T := mul_comm _ _
    have hqe : q ≤ q ^ e := Nat.le_self_pow (by omega) q
    have hpow : q ^ (ys'.length + 1) ≤ number ((q, e) :: ys') := by
      have h1 : q ^ ys'.length ≤ number ys' :=
        pow_length_le_number_of_tailFits (tailFits_weaken (by omega : q ≤ q + 2) htail')
      rw [hn, pow_succ]
      calc q ^ ys'.length * q ≤ number ys' * q ^ e := Nat.mul_le_mul h1 hqe
        _ = q ^ e * number ys' := mul_comm _ _
    have hqD : q ≤ D := by
      by_contra hlt'
      have hQ : D + 1 ≤ q := Nat.lt_of_not_ge hlt'
      have hQ2 : (D + 1) ^ (ys'.length + 1) ≤ q ^ (ys'.length + 1) :=
        Nat.pow_le_pow_left hQ _
      have hb : B ≤ u * w * number ((q, e) :: ys') :=
        calc B ≤ u * wmin * (D + 1) ^ (ys'.length + 1) := hok1
          _ ≤ u * w * q ^ (ys'.length + 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left u hwmin) hQ2
          _ ≤ _ := Nat.mul_le_mul_left _ hpow
      omega
    have hqG : q * G ≤ T * wmin + 1 - 2 * C := by
      calc q * G ≤ D * G := Nat.mul_le_mul_right _ hqD
        _ ≤ _ := by rw [hD]; exact Nat.div_mul_le_self _ _
    have hqGpos : 0 < q * G := Nat.mul_pos (by omega) hG
    have h1 : q * G + 2 * C ≤ (∑ d ∈ (u * w).properDivisors, d) + 1 := by omega
    have hP1 : P + 1 ≤ q + 1 := by omega
    have hw1 : 1 ≤ w := hw
    have hC1 : 1 ≤ C := hC
    have h3 : w * ((P + 1) * T) ≤ (q + 1) * ∑ d ∈ (u * w).properDivisors, d :=
      calc w * ((P + 1) * T) = (P + 1) * (w * T) := by ring
        _ ≤ _ := Nat.mul_le_mul hP1 hTx
    have h4 : w * (u + 2 * C) ≤ w * ((P + 1) * T + 1) := Nat.mul_le_mul_left w hA2
    have h2 : u * w + 2 * C ≤ (q + 1) * (∑ d ∈ (u * w).properDivisors, d) + 1 := by
      nlinarith [h3, h4, Nat.mul_le_mul hw1 hC1]
    have hcop' : (u * w).Coprime (q ^ e * number ys') := by rw [← hn]; exact hcop
    have hnd : ¬ q ∣ u * w := by
      intro hd
      have hdq : q ∣ q ^ e * number ys' :=
        dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) _
      have := Nat.dvd_gcd hd hdq
      rw [Nat.Coprime.gcd_eq_one hcop'] at this
      exact hqp.one_lt.ne' (Nat.dvd_one.mp this)
    have hlift : CoverInv (u * w * q ^ e) C G NS :=
      CoverInv.lift hinv hqp hnd h1 h2 e
    have hv1 := hv.1
    have hv2 := List.pairwise_cons.mp hv.2
    have hvs : PrimeCoordinates ys' :=
      ⟨fun y hy => hv1 y (List.mem_cons_of_mem _ hy), hv2.2⟩
    have hcopq : (q ^ e).Coprime (number ys') :=
      Nat.Coprime.pow_left e (coprime_coordinateProduct hqp hvs.1
        (fun y hy => (hv2.1 y hy).ne))
    have hcop1 : (u * w).Coprime (number ys') :=
      Nat.Coprime.coprime_mul_left_right hcop'
    have hcop2 : (u * (w * q ^ e)).Coprime (number ys') := by
      rw [← mul_assoc]; exact Nat.Coprime.mul_left hcop1 hcopq
    have hlt2 : u * (w * q ^ e) * number ys' < B := by
      have : u * (w * q ^ e) * number ys' = u * w * number ((q, e) :: ys') := by
        rw [hn]; ring
      rw [this]; exact hlt
    have hok3 : sizeLiftOk B C G (u * (wmin * Pj)) (T * (wmin * Pj)) (Pj + 2) ys'.length
        = true := by
      rw [← mul_assoc, ← mul_assoc]; exact hok2
    have hw2 : 0 < w * q ^ e := Nat.mul_pos hw (pow_pos (by omega) _)
    have hwmin2 : wmin * Pj ≤ w * q ^ e :=
      Nat.mul_le_mul hwmin (le_trans hPjq hqe)
    have res := ih (w * q ^ e) (wmin * Pj) (Pj + 2) hw2 hwmin2 (by omega)
      (by rw [← mul_assoc]; exact hlift) hvs (tailFits_weaken (by omega) htail') hcop2 hlt2
      (by rw [hT]; exact hok3)
    have : u * w * number ((q, e) :: ys') = u * (w * q ^ e) * number ys' := by
      rw [hn]; ring
    rw [this]; exact res

theorem coverInv_tail_of_sizeLiftOk {B u C G P : ℕ} {NS : List ℕ} {ys : Coordinates}
    (hinv : CoverInv u C G NS) (hv : PrimeCoordinates ys) (htail : TailFits P ys)
    (hcop : u.Coprime (number ys)) (hlt : u * number ys < B)
    (hA2 : u + 2 * C ≤ (P + 1) * (∑ d ∈ u.properDivisors, d) + 1)
    (hok : sizeLiftOk B C G u (∑ d ∈ u.properDivisors, d) P ys.length = true) :
    CoverInv (u * number ys) C G NS := by
  have hC : 0 < C := hinv.1
  have hG : 0 < G := hinv.2.1
  have hu : 0 < u := lt_of_lt_of_le hC hinv.2.2.1
  have := coverInv_tail_aux (B := B) (NS := NS) hC hG hu hA2 ys 1 1 P Nat.one_pos le_rfl
    le_rfl (by rw [mul_one]; exact hinv) hv htail (by rw [mul_one]; exact hcop)
    (by rw [mul_one]; exact hlt) (by rw [mul_one, mul_one]; exact hok)
  rwa [mul_one] at this

def x1HolesOk (B u s P : ℕ) (NS : List ℕ) : Bool :=
  NS.all fun x =>
    !(decide (x ≤ s) && decide ((2 * u - s) ∣ (s - x)) &&
      decide (P ≤ (s - x) / (2 * u - s)) && decide (u * ((s - x) / (2 * u - s)) < B))

def zoneLoopOk (B u s qz : ℕ) (NS : List ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, b =>
    if B ≤ u * qz ^ b then true
    else !(decide (s * powerSum qz b - 2 * (u * qz ^ b) ∈ NS)) &&
      zoneLoopOk B u s qz NS fuel (b + 1)

def x1Ok (B u s P C G : ℕ) (NS : List ℕ) : Bool :=
  decide (s < 2 * u) &&
  decide (min ((2 * u - 1) / (2 * u - s)) ((B - 1) / u) * G + 2 * C ≤ (s - u) + 1) &&
  decide (u + 2 * C ≤ (P + 1) * (s - u) + 1) &&
  x1HolesOk B u s P NS &&
  (decide ((2 * u - s) ∣ s) || decide (s / (2 * u - s) + 1 < P) ||
    zoneLoopOk B u s (s / (2 * u - s) + 1) NS 80 2)

theorem zoneLoopOk_sound {B u s qz : ℕ} {NS : List ℕ} (hq : 1 ≤ qz) :
    ∀ (fuel b0 b : ℕ), zoneLoopOk B u s qz NS fuel b0 = true → b0 ≤ b → u * qz ^ b < B →
      s * powerSum qz b - 2 * (u * qz ^ b) ∉ NS := by
  intro fuel
  induction fuel with
  | zero => intro b0 b h; simp [zoneLoopOk] at h
  | succ fuel ih =>
    intro b0 b h hb hlt
    simp only [zoneLoopOk] at h
    by_cases hB : B ≤ u * qz ^ b0
    · exfalso
      have : u * qz ^ b0 ≤ u * qz ^ b :=
        Nat.mul_le_mul_left u (Nat.pow_le_pow_right hq hb)
      omega
    · simp only [hB, if_false, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
      obtain ⟨hn, hrest⟩ := h
      rcases Nat.eq_or_lt_of_le hb with heq | hlt'
      · subst heq; exact hn
      · exact ih (b0 + 1) b hrest hlt' hlt

theorem x1_sound {B u s P C G : ℕ} {NS : List ℕ}
    (hs : ∑ d ∈ u.divisors, d = s) (hinv : CoverInv u C G NS)
    (hok : x1Ok B u s P C G NS = true)
    {q b : ℕ} (hq : q.Prime) (hPq : P ≤ q) (hb : 0 < b) (hqu : ¬ q ∣ u)
    (hlt : u * q ^ b < B) (hA : (u * q ^ b).Abundant)
    (hprim : ∀ d ∈ (u * q ^ b).properDivisors, d.Deficient) : (u * q ^ b).Pseudoperfect := by
  have hu : 0 < u := by
    obtain ⟨hC, _, hCu, _⟩ := hinv
    omega
  have hq2 : 2 ≤ q := hq.two_le
  unfold x1Ok at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hok
  have hT := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
  have hsig : ∑ d ∈ (u * q ^ b).divisors, d = s * powerSum q b := by
    rw [sumDivisors_coprime_prime_power hq hqu b, hs, powerSum_eq_sum]
  have hsigp := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ b)
  have hA' : u * q ^ b < ∑ i ∈ (u * q ^ b).properDivisors, i := hA
  have hab : 2 * (u * q ^ b) < s * powerSum q b := by omega
  have hbd := last_prime_bound hu hq2 (by omega) hab
  have hdpos : 0 < 2 * u - s := by omega
  have hq1 : q ≤ (2 * u - 1) / (2 * u - s) := by
    rw [Nat.le_div_iff_mul_le hdpos]
    have h' : q * (2 * u - s) < 2 * u := by rw [mul_comm]; exact hbd
    omega
  have hq3 : q ≤ (B - 1) / u := by
    rw [Nat.le_div_iff_mul_le hu]
    have : u * q ≤ u * q ^ b := Nat.mul_le_mul_left u (Nat.le_self_pow (by omega) q)
    have h'' : q * u ≤ u * q := by rw [mul_comm]
    omega
  have hmin := Nat.mul_le_mul_right G (le_min hq1 hq3)
  have hTT : s - u = ∑ d ∈ u.properDivisors, d := by omega
  rw [hTT] at h2 h3
  have h1' : q * G + 2 * C ≤ (∑ d ∈ u.properDivisors, d) + 1 := by omega
  have h2' : u + 2 * C ≤ (q + 1) * (∑ d ∈ u.properDivisors, d) + 1 := by
    have := Nat.mul_le_mul_right (∑ d ∈ u.properDivisors, d) (show P + 1 ≤ q + 1 by omega)
    omega
  have hlift := CoverInv.lift hinv hq hqu h1' h2' b
  refine pseudoperfect_of_coverInv hlift hA ?_
  intro hE
  rw [hsig] at hE
  rcases Nat.eq_or_lt_of_le (show 1 ≤ b by omega) with hb1 | hb2
  · subst hb1
    simp only [pow_one] at hE hab hlt
    have hps : powerSum q 1 = q + 1 := by
      simp [powerSum_eq_sum, Finset.sum_range_succ, add_comm]
    rw [hps] at hE hab
    have heq : s * (q + 1) = 2 * u * q + (s * (q + 1) - 2 * (u * q)) := by
      have : 2 * u * q = 2 * (u * q) := by ring
      omega
    obtain ⟨hxs, hdvd, hdiv⟩ := last_prime_excess (by omega) heq
    have hall := List.all_eq_true.mp h4 _ hE
    have key : (decide (s * (q + 1) - 2 * (u * q) ≤ s) &&
        decide ((2 * u - s) ∣ (s - (s * (q + 1) - 2 * (u * q)))) &&
        decide (P ≤ (s - (s * (q + 1) - 2 * (u * q))) / (2 * u - s)) &&
        decide (u * ((s - (s * (q + 1) - 2 * (u * q))) / (2 * u - s)) < B)) = true := by
      rw [hdiv]
      simp [hxs, hdvd, hPq, hlt]
    rw [key] at hall
    simp at hall
  · have hmem : u * q ∈ (u * q ^ b).properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨mul_dvd_mul_left u (dvd_pow_self q (by omega)), ?_⟩
      have := Nat.pow_lt_pow_right hq.one_lt (show 1 < b by omega)
      rw [pow_one] at this
      nlinarith
    have hdef := hprim _ hmem
    have hps : powerSum q 1 = q + 1 := by
      simp [powerSum_eq_sum, Finset.sum_range_succ, add_comm]
    have hs1 := sumDivisors_coprime_prime_power hq hqu 1
    rw [← powerSum_eq_sum, hps, hs] at hs1
    simp only [pow_one] at hs1
    have hsp1 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q)
    have hdef' : ∑ i ∈ (u * q).properDivisors, i < u * q := hdef
    have hdefq : s * (q + 1) < 2 * (u * q) := by omega
    obtain ⟨hqeq, hnd⟩ := zone_prime hu hq2 (by omega) hdefq hab
    rcases h5 with (h | h) | h
    · exact hnd h
    · omega
    · rw [← hqeq] at h
      exact zoneLoopOk_sound (by omega) 80 2 b h (by omega) hlt hE

def invLoop : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, t0, _ => t0
  | fuel + 1, m, r0, r1, t0, t1 =>
    if r1 = 0 then t0
    else invLoop fuel m r1 (r0 % r1) t1 ((t0 + (m - (r0 / r1 * t1) % m)) % m)

def modInv (m a : ℕ) : ℕ := invLoop 200 m m (a % m) 0 1

def xsHolesOk (B u s : ℕ) (NS : List ℕ) : Bool :=
  let g := Nat.gcd (2 * u) s
  let hs := NS.filter fun x => decide (g ∣ x)
  hs.isEmpty ||
    (let A := s / g
     let D := 2 * u / g
     let inv := modInv A D
     decide ((D * inv) % A = 1 % A) &&
       hs.all fun x => decide (B ≤ u * (((A - (x / g) % A) * inv) % A)))

def xsOk (B u s P r C G : ℕ) (NS : List ℕ) : Bool :=
  decide (u + 2 * C ≤ (P + 1) * (s - u) + 1) && sizeLiftOk B C G u (s - u) P r &&
    xsHolesOk B u s NS

theorem xs_sound {B u s P C G : ℕ} {NS : List ℕ} {ys : Coordinates}
    (hs : ∑ d ∈ u.divisors, d = s) (hinv : CoverInv u C G NS)
    (hok : xsOk B u s P ys.length C G NS = true)
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hcop : u.Coprime (number ys))
    (hlt : u * number ys < B) (hA : (u * number ys).Abundant) :
    (u * number ys).Pseudoperfect := by
  have hu : 0 < u := lt_of_lt_of_le hinv.1 hinv.2.2.1
  have hT : ∑ d ∈ u.properDivisors, d = s - u := by
    have := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
    omega
  have hspos : 0 < s := by
    have := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
    omega
  unfold xsOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hA2, hlift⟩, hholes⟩ := hok
  rw [← hT] at hA2 hlift
  have hinvn := coverInv_tail_of_sizeLiftOk hinv hv htail hcop hlt hA2 hlift
  apply pseudoperfect_of_coverInv hinvn hA
  intro hE
  have hsig : ∑ d ∈ (u * number ys).divisors, d
      = s * ∑ d ∈ (number ys).divisors, d := by
    rw [Nat.Coprime.sum_divisors_mul hcop, hs]
  rw [hsig] at hE
  have hlt2 : 2 * (u * number ys) < s * ∑ d ∈ (number ys).divisors, d := by
    have h1 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * number ys)
    unfold Nat.Abundant at hA
    rw [hsig] at h1
    omega
  generalize hw : number ys = w at *
  generalize hsw : ∑ d ∈ w.divisors, d = sw at *
  generalize hEd : s * sw - 2 * (u * w) = E at *
  have heq : s * sw = 2 * u * w + E := by
    rw [mul_assoc, ← hEd]
    exact (Nat.add_sub_of_le hlt2.le).symm
  have hg1 : Nat.gcd (2 * u) s ∣ 2 * u * w :=
    Dvd.dvd.mul_right (Nat.gcd_dvd_left _ _) w
  have hg2 : Nat.gcd (2 * u) s ∣ s * sw :=
    Dvd.dvd.mul_right (Nat.gcd_dvd_right _ _) sw
  rw [heq] at hg2
  have hgE : Nat.gcd (2 * u) s ∣ E := (Nat.dvd_add_right hg1).mp hg2
  have hgpos : 0 < Nat.gcd (2 * u) s := Nat.gcd_pos_of_pos_right _ hspos
  have hmem : E ∈ NS.filter (fun x => decide (Nat.gcd (2 * u) s ∣ x)) :=
    List.mem_filter.2 ⟨hE, by simpa using hgE⟩
  unfold xsHolesOk at hholes
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.isEmpty_iff] at hholes
  rcases hholes with h | ⟨hinvc, hall⟩
  · rw [h] at hmem
    simp at hmem
  · have hB := hall E hmem
    have hsA : s = Nat.gcd (2 * u) s * (s / Nat.gcd (2 * u) s) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
    have hDA : 2 * u = Nat.gcd (2 * u) s * (2 * u / Nat.gcd (2 * u) s) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    have heq' : s * sw = 2 * u * w + Nat.gcd (2 * u) s * (E / Nat.gcd (2 * u) s) := by
      rw [Nat.mul_div_cancel' hgE]
      exact heq
    have := hole_excluded_of_inverse hgpos hsA hDA hinvc heq' hB
    omega

def NodeClosed (B : ℕ) (fs : Coordinates) (P r : ℕ) : Prop :=
  ∀ ys : Coordinates, TailFits P ys → ys.length = r → PrimeCoordinates (fs ++ ys) →
    number (fs ++ ys) < B → (number (fs ++ ys)).Abundant →
    (∀ d ∈ (number (fs ++ ys)).properDivisors, d.Deficient) →
    (number (fs ++ ys)).Pseudoperfect

def RangeClosed (B : ℕ) (fs : Coordinates) (P stop r : ℕ) : Prop :=
  ∀ (q e : ℕ) (ys : Coordinates), q < stop → TailFits P ((q, e) :: ys) →
    ((q, e) :: ys).length = r → PrimeCoordinates (fs ++ (q, e) :: ys) →
    number (fs ++ (q, e) :: ys) < B → (number (fs ++ (q, e) :: ys)).Abundant →
    (∀ d ∈ (number (fs ++ (q, e) :: ys)).properDivisors, d.Deficient) →
    (number (fs ++ (q, e) :: ys)).Pseudoperfect

structure CoverCtx where
  C : ℕ
  G : ℕ
  NS : List ℕ

def CtxValid (u : ℕ) : Option CoverCtx → Prop
  | none => True
  | some c => CoverInv u c.C c.G c.NS

noncomputable def force {α : Type} (v : ℕ) (k : ℕ → α) : α :=
  Nat.casesOn (motive := fun _ => α) v (k 0) (fun p => k (p + 1))

theorem force_eq {α : Type} (v : ℕ) (k : ℕ → α) : force v k = k v := by
  cases v <;> rfl

noncomputable def forceList {α : Type} : List ℕ → (List ℕ → α) → α
  | [], k => k []
  | x :: xs, k => force x fun x1 => forceList xs fun xs1 => k (x1 :: xs1)

theorem forceList_eq {α : Type} (l : List ℕ) (k : List ℕ → α) : forceList l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih => simp only [forceList, force_eq, ih]

def multMask (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => bitsStep (multMask p k) (p * 2 ^ k)

def sieveStep (lg acc j : ℕ) : ℕ :=
  acc ||| ((multMask (2 * j + 3) (lg - Nat.log2 (2 * j + 3)) >>> (2 * (2 * j + 3))) <<<
    (2 * (2 * j + 3)))

def sieveMask (lg : ℕ) : ℕ := (List.range (2 ^ (lg / 2) / 2)).foldl (sieveStep lg) 0

def lowOf (bits W : ℕ) : ℕ :=
  let mask := 2 ^ (W / 2 + 1) - 1
  let missing := mask ^^^ (mask &&& bits)
  if missing = 0 then 0 else Nat.log2 missing + 1

def findG (bits C : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, G, _ => G
  | fuel + 1, G, fold =>
    if fold &&& (2 ^ (C + 1 - G) - 1) = 2 ^ (C + 1 - G) - 1 then G
    else findG bits C fuel (G + 1) (fold ||| (bits >>> G))

def nsLoop : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | fuel + 1, m, acc =>
    if m = 0 then acc else nsLoop fuel (m ^^^ (1 <<< Nat.log2 m)) (Nat.log2 m :: acc)

def nsMask : List ℕ → ℕ
  | [] => 0
  | x :: xs => (1 <<< x) ||| nsMask xs

def nsOk (bits C : ℕ) (NS : List ℕ) : Bool :=
  decide ((bits ||| nsMask NS) &&& (2 ^ C - 1) = 2 ^ C - 1)

def coverCtxOk3 (u T : ℕ) (data : CentralCoverData) (G : ℕ) (NS : List ℕ) : Bool :=
  data.ok u T && decide (0 < data.low ∧ 0 < G ∧ data.low ≤ u ∧ 2 * data.low ≤ T) &&
    denseBitsOk (subsetBits data.seed) data.low G && nsOk (subsetBits data.seed) data.low NS

noncomputable def mergeAsc (fuel : ℕ) : List ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => List ℕ → List ℕ → List ℕ)
    (fun xs _ => xs)
    (fun _ ih xs ys =>
      match xs with
      | [] => ys
      | x :: xs1 =>
        match ys with
        | [] => xs
        | y :: ys1 => bif Nat.ble x y then x :: ih xs1 ys else y :: ih xs ys1)
    fuel

noncomputable def mergePowers (p : ℕ) : ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | e + 1, cur, acc =>
    forceList (cur.map fun d => d * p) fun nxt =>
      forceList (mergeAsc 100000 acc nxt) fun acc1 => mergePowers p e nxt acc1

noncomputable def sortedDivs : Coordinates → List ℕ
  | [] => [1]
  | (p, e) :: fs => forceList (sortedDivs fs) fun ds => mergePowers p e ds ds

noncomputable def growAsc (C target : ℕ) (fuel : ℕ) : ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → List ℕ)
    (fun _ _ => [])
    (fun _ ih hi ds =>
      match ds with
      | [] => []
      | d :: ds1 =>
        bif decide (hi < target) && decide (C + d ≤ hi + 1) then
          force (hi + d) fun hi1 => d :: ih hi1 ds1
        else [])
    fuel

noncomputable def coverBuild {α : Type} (K : ℕ) (fs : Coordinates) (_u T : ℕ)
    (k : List ℕ → List ℕ → ℕ → ℕ → ℕ → List ℕ → α) : α :=
  forceList (sortedDivs fs.reverse).dropLast fun ds =>
  forceList (smallPrefix K ds) fun seed =>
  force seed.sum fun W =>
  force (subsetBits seed) fun bits =>
  force (lowOf bits W) fun C =>
  force (W - C) fun hi =>
  forceList (growAsc C (T / 2) 100000 hi (ds.drop seed.length)) fun growth =>
  force (findG bits C 64 1 bits) fun G =>
  forceList (nsLoop (C + 1) ((2 ^ C - 1) ^^^ ((2 ^ C - 1) &&& bits)) []) fun NS =>
  k seed growth C hi G NS

noncomputable def mkCover (K : ℕ) (fs : Coordinates) (u s : ℕ) : Option CoverCtx :=
  force (s - u) fun T =>
  coverBuild K fs u T fun seed growth C hi G NS =>
    if coverCtxOk3 u T ⟨seed, growth, C, hi⟩ G NS = true then some ⟨C, G, NS⟩ else none

def thr (u s : ℕ) : ℕ := 2 * ((s / (2 * u - s) + 1) / 2) + 1

def liftOk (u s q : ℕ) (c : CoverCtx) : Bool :=
  decide (q * c.G + 2 * c.C ≤ (s - u) + 1) && decide (u + 2 * c.C ≤ (q + 1) * (s - u) + 1)

def ctxLeafOk (B u s P : ℕ) (c : CoverCtx) : Bool :=
  x1Ok B u s P c.C c.G c.NS || xsOk B u s P 1 c.C c.G c.NS

noncomputable def leafOk (B K : ℕ) (fs : Coordinates) (u s P : ℕ) (cc : Option CoverCtx) :
    Bool :=
  decide (2 * u ≤ s) || decide (s * tailNum P 1 ≤ 2 * (u * tailDen P 1)) ||
    (match cc with
     | some c => ctxLeafOk B u s P c
     | none =>
       match mkCover K fs u s with
       | some c => ctxLeafOk B u s P c
       | none => false)

noncomputable def expLoop (B : ℕ)
    (child : Coordinates → ℕ → ℕ → ℕ → Option CoverCtx → Bool)
    (fs : Coordinates) (s q tm : ℕ) (cc : Option CoverCtx) (fuel : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
    (fun _ _ _ => false)
    (fun _ ih a u2 s2 =>
      decide (B ≤ u2 * tm) ||
        (child (fs ++ [(q, a)]) u2 s2 (q + 2) cc &&
          force (a + 1) fun a1 => force (u2 * q) fun u3 => force (s2 * q + s) fun s3 =>
            ih a1 u3 s3))
    fuel

noncomputable def takeOk (B r1 : ℕ)
    (child : Coordinates → ℕ → ℕ → ℕ → Option CoverCtx → Bool)
    (fs : Coordinates) (u s : ℕ) (cc : Option CoverCtx) (q : ℕ) : Bool :=
  force (tailMinimum (q + 2) r1) fun tm =>
    force (u * q) fun u2 => force (s * (q + 1)) fun s2 =>
      match cc with
      | none => expLoop B child fs s q tm none 70 1 u2 s2
      | some c =>
        bif liftOk u s q c then expLoop B child fs s q tm (some c) 70 1 u2 s2
        else expLoop B child fs s q tm none 70 1 u2 s2

noncomputable def branchLoop (B r1 skip : ℕ)
    (child : Coordinates → ℕ → ℕ → ℕ → Option CoverCtx → Bool)
    (fs : Coordinates) (u s : ℕ) (cc : Option CoverCtx) (stop fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool)
    (fun _ => false)
    (fun _ ih q =>
      decide (stop ≤ q) ||
        (bif skip.testBit q then force (q + 2) ih
         else
           decide (B ≤ u * tailMinimum q (r1 + 1)) ||
           decide (s * tailNum q (r1 + 1) ≤ 2 * (u * tailDen q (r1 + 1))) ||
           (takeOk B r1 child fs u s cc q && force (q + 2) ih)))
    fuel

noncomputable def ctxBranchOk (B r1 skip : ℕ)
    (child : Coordinates → ℕ → ℕ → ℕ → Option CoverCtx → Bool)
    (fs : Coordinates) (u s P1 : ℕ) : Option CoverCtx → Bool
  | some c =>
    xsOk B u s P1 (r1 + 1) c.C c.G c.NS ||
      branchLoop B r1 skip child fs u s (some c) B 4000000 P1
  | none => branchLoop B r1 skip child fs u s none B 4000000 P1

noncomputable def nodeStep (B K r1 skip : ℕ)
    (child : Coordinates → ℕ → ℕ → ℕ → Option CoverCtx → Bool)
    (fs : Coordinates) (u s P : ℕ) (cc : Option CoverCtx) : Bool :=
  decide (2 * u ≤ s) ||
    force (max P (thr u s)) fun P1 =>
      decide (B ≤ u * tailMinimum P1 (r1 + 1)) ||
      decide (s * tailNum P1 (r1 + 1) ≤ 2 * (u * tailDen P1 (r1 + 1))) ||
      (match cc with
       | some c => ctxBranchOk B r1 skip child fs u s P1 (some c)
       | none => ctxBranchOk B r1 skip child fs u s P1 (mkCover K fs u s))

noncomputable def node1 (B K : ℕ) : Coordinates → ℕ → ℕ → ℕ → Option CoverCtx → Bool :=
  leafOk B K

noncomputable def node2 (B K skip : ℕ) : Coordinates → ℕ → ℕ → ℕ → Option CoverCtx → Bool :=
  nodeStep B K 1 skip (node1 B K)

noncomputable def node3 (B K skip : ℕ) : Coordinates → ℕ → ℕ → ℕ → Option CoverCtx → Bool :=
  nodeStep B K 2 skip (node2 B K skip)

noncomputable def node4 (B K skip : ℕ) : Coordinates → ℕ → ℕ → ℕ → Option CoverCtx → Bool :=
  nodeStep B K 3 skip (node3 B K skip)

noncomputable def node5 (B K skip : ℕ) : Coordinates → ℕ → ℕ → ℕ → Option CoverCtx → Bool :=
  nodeStep B K 4 skip (node4 B K skip)

noncomputable def rangeStep (B K r1 skip : ℕ)
    (child : Coordinates → ℕ → ℕ → ℕ → Option CoverCtx → Bool)
    (fs : Coordinates) (u s q0 stop : ℕ) : Bool :=
  decide (s < 2 * u) && decide (q0 % 2 = 1) && decide (1 < q0) &&
    force (max q0 (thr u s)) fun P1 =>
      match mkCover K fs u s with
      | some c => branchLoop B r1 skip child fs u s (some c) stop 4000000 P1
      | none => branchLoop B r1 skip child fs u s none stop 4000000 P1

noncomputable def rangeOk (B K lg r : ℕ) (fs : Coordinates) (q0 stop : ℕ) : Bool :=
  force (number fs) fun u => force (divisorSum fs) fun s =>
    force (sieveMask lg) fun skip =>
      match r with
      | 2 => rangeStep B K 1 skip (node1 B K) fs u s q0 stop
      | 3 => rangeStep B K 2 skip (node2 B K skip) fs u s q0 stop
      | 4 => rangeStep B K 3 skip (node3 B K skip) fs u s q0 stop
      | 5 => rangeStep B K 4 skip (node4 B K skip) fs u s q0 stop
      | 6 => rangeStep B K 5 skip (node5 B K skip) fs u s q0 stop
      | _ => false

def ChildSound (B r1 : ℕ) (child : Coordinates → ℕ → ℕ → ℕ → Option CoverCtx → Bool) : Prop :=
  ∀ (fs : Coordinates) (u s P : ℕ) (cc : Option CoverCtx), number fs = u → divisorSum fs = s →
    1 < P → Odd P → (PrimeCoordinates fs → CtxValid u cc) → child fs u s P cc = true →
    NodeClosed B fs P r1

theorem rules_powerSum_ge (q : ℕ) : ∀ e, 1 ≤ e → q ^ e * (q + 1) ≤ powerSum q e * q := by
  intro e he
  induction e, he using Nat.le_induction with
  | base =>
    have h : powerSum q 1 = 1 + q := by simp [powerSum]
    rw [h, pow_one]
    nlinarith
  | succ e he ih =>
    have h : powerSum q (e + 1) = powerSum q e + q ^ (e + 1) := rfl
    rw [h, pow_succ]
    nlinarith [ih]

theorem rules_jump_arith {u s q e : ℕ} (he : 1 ≤ e) (hqp : 0 < q)
    (hlt : s * powerSum q e < 2 * (u * q ^ e)) : s * (q + 1) < 2 * u * q := by
  have h1 := rules_powerSum_ge q e he
  have h2 : s * (q ^ e * (q + 1)) ≤ s * (powerSum q e * q) := Nat.mul_le_mul_left _ h1
  have h3 : s * powerSum q e * q < 2 * (u * q ^ e) * q := Nat.mul_lt_mul_of_pos_right hlt hqp
  have hpos : 0 < q ^ e := pow_pos hqp e
  by_contra hc
  have hc' : 2 * u * q ≤ s * (q + 1) := Nat.le_of_not_lt hc
  have h4 : 2 * u * q * q ^ e ≤ s * (q + 1) * q ^ e := Nat.mul_le_mul_right _ hc'
  nlinarith [h2, h3, h4]

theorem rules_thr_le_of_ineq {u s q : ℕ} (hdef : s < 2 * u) (hq : Odd q)
    (hlt : s * (q + 1) < 2 * u * q) : thr u s ≤ q := by
  unfold thr
  obtain ⟨d, hd⟩ : ∃ d, 2 * u = s + d := ⟨2 * u - s, by omega⟩
  have hdpos : 0 < d := by omega
  rw [hd] at hlt
  have h1 : s < d * q := by nlinarith
  have h2 : s / d < q := Nat.div_lt_of_lt_mul h1
  rw [show 2 * u - s = d by omega]
  obtain ⟨m, hm⟩ := hq
  generalize s / d = k at h2 ⊢
  omega

theorem rules_thr_le {fs : Coordinates} {q e : ℕ} {ys : Coordinates}
    (hdef : divisorSum fs < 2 * number fs) (hq : Odd q) (hqp : 0 < q) (he : 0 < e)
    (hy : TailFits (q + 2) ys) (hne : ys ≠ [])
    (hprim : PrimeCoordinates (fs ++ (q, e) :: ys))
    (hpr : ∀ d ∈ (number (fs ++ (q, e) :: ys)).properDivisors, d.Deficient) :
    thr (number fs) (divisorSum fs) ≤ q := by
  have hsplit : fs ++ (q, e) :: ys = (fs ++ [(q, e)]) ++ ys := by simp
  rw [hsplit] at hprim hpr
  have hv : PrimeCoordinates (fs ++ [(q, e)]) := primeCoordinates_left hprim
  have hlarge := number_gt_one_of_tail hy hne
  have hpos : 0 < number (fs ++ [(q, e)]) := number_pos hv.1
  have hmem : number (fs ++ [(q, e)]) ∈ (number ((fs ++ [(q, e)]) ++ ys)).properDivisors := by
    refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
    · rw [number_append (fs ++ [(q, e)]) ys]
      exact dvd_mul_right _ _
    · rw [number_append (fs ++ [(q, e)]) ys]
      simpa using (Nat.mul_lt_mul_of_pos_left hlarge hpos)
  have hd := (deficient_iff_divisorSum_lt hv).mp (hpr _ hmem)
  have h1 : divisorSum [(q, e)] = powerSum q e := by simp [divisorSum]
  have h2 : number [(q, e)] = q ^ e := by simp [number]
  rw [divisorSum_append fs [(q, e)], number_append fs [(q, e)], h1, h2] at hd
  exact rules_thr_le_of_ineq hdef hq (rules_jump_arith he hqp hd)

theorem thr_odd (u s : ℕ) : Odd (thr u s) := ⟨(s / (2 * u - s) + 1) / 2, rfl⟩

theorem nodeClosed_of_size {B : ℕ} {fs : Coordinates} {P r : ℕ}
    (h : B ≤ number fs * tailMinimum P r) : NodeClosed B fs P r := by
  intro ys hfit hlen _ hlt _ _
  have h1 := tailMinimum_le_number hfit
  rw [hlen] at h1
  rw [number_append] at hlt
  exact absurd hlt (not_lt.mpr (h.trans (Nat.mul_le_mul_left _ h1)))

theorem nodeClosed_of_nondeficient {B : ℕ} {fs : Coordinates} {P r : ℕ} (hr : 0 < r)
    (h : 2 * number fs ≤ divisorSum fs) : NodeClosed B fs P r := by
  intro ys hfit hlen hprim _ _ hpr
  have hne : ys ≠ [] := by
    rintro rfl
    simp at hlen
    omega
  have hlarge := number_gt_one_of_tail hfit hne
  have hv : PrimeCoordinates fs := primeCoordinates_left hprim
  have hpos : 0 < number fs := number_pos hv.1
  have hmem : number fs ∈ (number (fs ++ ys)).properDivisors := by
    refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
    · rw [number_append]
      exact dvd_mul_right _ _
    · rw [number_append]
      simpa using (Nat.mul_lt_mul_of_pos_left hlarge hpos)
  exact absurd ((deficient_iff_divisorSum_lt hv).mp (hpr _ hmem)) (not_lt.mpr h)

theorem rules_slots_fit (fs : Coordinates) (h : ∀ x ∈ fs, x.1.Prime) :
    List.Forall₂ Slot.Fits (fs.map fun x => (⟨x.1, x.2, true⟩ : Slot)) fs := by
  induction fs with
  | nil => exact List.Forall₂.nil
  | cons x xs ih =>
    exact List.Forall₂.cons ⟨h x (by simp), rfl, le_rfl, fun _ => rfl⟩
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem rules_upperNum (fs : Coordinates) :
    ((fs.map fun x => (⟨x.1, x.2, true⟩ : Slot)).map Slot.upperNum).prod = divisorSum fs := by
  induction fs with
  | nil => simp [divisorSum]
  | cons x xs ih =>
    have h : divisorSum (x :: xs) = powerSum x.1 x.2 * divisorSum xs := rfl
    rw [h, ← ih]
    simp [Slot.upperNum]

theorem rules_upperDen (fs : Coordinates) :
    ((fs.map fun x => (⟨x.1, x.2, true⟩ : Slot)).map Slot.upperDen).prod = number fs := by
  induction fs with
  | nil => simp [number]
  | cons x xs ih =>
    have h : number (x :: xs) = x.1 ^ x.2 * number xs := rfl
    rw [h, ← ih]
    simp [Slot.upperDen]

theorem nodeClosed_of_upper {B : ℕ} {fs : Coordinates} {P r : ℕ} (hP : 1 < P)
    (h : divisorSum fs * tailNum P r ≤ 2 * (number fs * tailDen P r)) :
    NodeClosed B fs P r := by
  intro ys hfit hlen hprim _ hab hpr
  have hcl := close_of_upperNum_le
    (b := ⟨fs.map fun x => (⟨x.1, x.2, true⟩ : Slot), P, r⟩) (show 1 < P from hP)
    (by
      simp only [Box.upperNum, Box.upperDen, rules_upperNum, rules_upperDen]
      exact h)
  by_contra hnp
  exact hcl fs ys ⟨rules_slots_fit fs (primeCoordinates_left hprim).1, hfit, hlen⟩ hprim
    ⟨hab, hnp⟩ hpr

theorem nodeClosed_of_jump {B : ℕ} {fs : Coordinates} {P r : ℕ} (hr : 2 ≤ r)
    (hdef : divisorSum fs < 2 * number fs)
    (h : NodeClosed B fs (max P (thr (number fs) (divisorSum fs))) r) :
    NodeClosed B fs P r := by
  intro ys hfit hlen hprim hlt hab hpr
  match ys, hfit, hlen, hprim, hlt, hab, hpr with
  | [], _, hlen, _, _, _, _ => simp at hlen; omega
  | [_], _, hlen, _, _, _, _ => simp at hlen; omega
  | (q, e) :: y2 :: ys2, hfit, hlen, hprim, hlt, hab, hpr =>
    obtain ⟨hpq, _, hprime, hodd, he, ht⟩ := hfit
    have hthr := rules_thr_le hdef hodd hprime.pos he ht (List.cons_ne_nil _ _) hprim hpr
    exact h ((q, e) :: y2 :: ys2) ⟨max_le hpq hthr, by omega, hprime, hodd, he, ht⟩ hlen
      hprim hlt hab hpr

theorem rangeClosed_of_jump {B : ℕ} {fs : Coordinates} {P stop r : ℕ} (hr : 2 ≤ r)
    (hdef : divisorSum fs < 2 * number fs)
    (h : RangeClosed B fs (max P (thr (number fs) (divisorSum fs))) stop r) :
    RangeClosed B fs P stop r := by
  intro q e ys hs hfit hlen hprim hlt hab hpr
  obtain ⟨hpq, h2, hprime, hodd, he, ht⟩ := hfit
  have hne : ys ≠ [] := by
    rintro rfl
    simp at hlen
    omega
  have hthr := rules_thr_le hdef hodd hprime.pos he ht hne hprim hpr
  exact h q e ys hs ⟨max_le hpq hthr, h2, hprime, hodd, he, ht⟩ hlen hprim hlt hab hpr

theorem nodeClosed_of_rangeClosed {B : ℕ} {fs : Coordinates} {P r : ℕ} (hr : 0 < r)
    (h : RangeClosed B fs P B r) : NodeClosed B fs P r := by
  intro ys hfit hlen hprim hlt hab hpr
  match ys, hfit, hlen, hprim, hlt, hab, hpr with
  | [], _, hlen, _, _, _, _ => simp at hlen; omega
  | (q, e) :: ys', hfit, hlen, hprim, hlt, hab, hpr =>
    have he : 0 < e := hfit.2.2.2.2.1
    have hfs : 0 < number fs := number_pos (primeCoordinates_left hprim).1
    have hys' : 0 < number ys' :=
      number_pos fun x hx =>
        hprim.1 x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    have h1 : q ≤ q ^ e * number ys' :=
      le_trans (Nat.le_self_pow he.ne' q) (Nat.le_mul_of_pos_right _ hys')
    have h2 : q ^ e * number ys' ≤ number fs * (q ^ e * number ys') :=
      Nat.le_mul_of_pos_left _ hfs
    have hlt' : number fs * (q ^ e * number ys') < B := by
      rw [number_append, number_cons] at hlt
      exact hlt
    exact h q e ys' ((h1.trans h2).trans_lt hlt') hfit hlen hprim hlt hab hpr

theorem rangeClosed_of_nodeClosed {B : ℕ} {fs : Coordinates} {P stop r : ℕ}
    (h : NodeClosed B fs P r) : RangeClosed B fs P stop r := by
  intro q e ys _ hfit hlen hprim hlt hab hpr
  exact h ((q, e) :: ys) hfit hlen hprim hlt hab hpr

theorem rangeClosed_append {B : ℕ} {fs : Coordinates} {P mid stop r : ℕ}
    (h1 : RangeClosed B fs P mid r) (h2 : RangeClosed B fs mid stop r) :
    RangeClosed B fs P stop r := by
  intro q e ys hs hfit hlen hprim hlt hab hpr
  by_cases hq : q < mid
  · exact h1 q e ys hq hfit hlen hprim hlt hab hpr
  · exact h2 q e ys hs ⟨not_lt.mp hq, hfit.2⟩ hlen hprim hlt hab hpr

theorem rangeClosed_step {B : ℕ} {fs : Coordinates} {q stop r : ℕ} (hq : Odd q)
    (htake : q.Prime → ∀ e, 0 < e → NodeClosed B (fs ++ [(q, e)]) (q + 2) r)
    (hrest : RangeClosed B fs (q + 2) stop (r + 1)) :
    RangeClosed B fs q stop (r + 1) := by
  intro q' e ys hs hfit hlen hprim hlt hab hpr
  rcases eq_or_lt_of_le hfit.1 with h | h
  · subst h
    obtain ⟨_, _, hprime, _, he, ht⟩ := hfit
    have hs' : (fs ++ [(q, e)]) ++ ys = fs ++ (q, e) :: ys := by simp
    have hlen' : ys.length = r := by simpa using hlen
    have key := htake hprime e he ys ht hlen' (by rw [hs']; exact hprim)
      (by rw [hs']; exact hlt) (by rw [hs']; exact hab) (by rw [hs']; exact hpr)
    rw [hs'] at key
    exact key
  · obtain ⟨a, ha⟩ := hq
    obtain ⟨b, hb⟩ := hfit.2.2.2.1
    have hle : q + 2 ≤ q' := by omega
    exact hrest q' e ys hs ⟨hle, hfit.2⟩ hlen hprim hlt hab hpr

theorem rangeClosed_single {B : ℕ} {fs : Coordinates} {q r : ℕ} (hq : Odd q)
    (h : ∀ e, 0 < e → NodeClosed B (fs ++ [(q, e)]) (q + 2) r) :
    RangeClosed B fs q (q + 2) (r + 1) := by
  refine rangeClosed_step hq (fun _ e he => h e he) ?_
  intro q' e ys hlt hfit
  exact absurd hfit.1 (by omega)

theorem nodeClosed_exp_of_size {B : ℕ} {fs : Coordinates} {q E P r : ℕ} (hq : 0 < q)
    (h : B ≤ number fs * q ^ E * tailMinimum P r) :
    ∀ e, E ≤ e → NodeClosed B (fs ++ [(q, e)]) P r := by
  intro e he ys hfit hlen _ hlt _ _
  have h1 := tailMinimum_le_number hfit
  rw [hlen] at h1
  have h2 : q ^ E ≤ q ^ e := Nat.pow_le_pow_right hq he
  have h3 : number fs * q ^ E * tailMinimum P r ≤ number fs * q ^ e * number ys :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h1
  have h4 : number [(q, e)] = q ^ e := by simp [number]
  rw [number_append, number_append, h4] at hlt
  exact absurd hlt (not_lt.mpr (h.trans h3))

theorem rangeClosed_exp_of_size {B : ℕ} {fs : Coordinates} {p E P stop r : ℕ} (hp : 0 < p)
    (h : B ≤ number fs * p ^ E * tailMinimum P r) :
    ∀ e, E ≤ e → RangeClosed B (fs ++ [(p, e)]) P stop r := by
  intro e he
  exact rangeClosed_of_nodeClosed (nodeClosed_exp_of_size hp h e he)

theorem forall_ge_cons {Q : ℕ → Prop} {E : ℕ} (h0 : Q E) (h : ∀ e, E + 1 ≤ e → Q e) :
    ∀ e, E ≤ e → Q e := by
  intro e he
  rcases eq_or_lt_of_le he with rfl | hl
  · exact h0
  · exact h e hl

theorem multMask_dvd {p k i : ℕ} (h : (multMask p k).testBit i = true) : p ∣ i := by
  induction k generalizing i with
  | zero =>
    simp only [multMask] at h
    have : i = 0 := by
      cases i with
      | zero => rfl
      | succ n => simp [Nat.testBit_succ] at h
    subst this
    exact dvd_zero p
  | succ k ih =>
    simp only [multMask, bitsStep, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih h
    · rw [Nat.testBit_shiftLeft] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hle, h2⟩ := h
      have h3 := ih h2
      have h4 : p ∣ p * 2 ^ k := Dvd.intro _ rfl
      have h5 : i = (i - p * 2 ^ k) + p * 2 ^ k := by omega
      rw [h5]
      exact Nat.dvd_add h3 h4

theorem sieve_step_inv {lg j : ℕ} {acc : ℕ}
    (hacc : ∀ q, acc.testBit q = true → ∃ d, 2 ≤ d ∧ d ∣ q ∧ 2 * d ≤ q) :
    ∀ q, (sieveStep lg acc j).testBit q = true → ∃ d, 2 ≤ d ∧ d ∣ q ∧ 2 * d ≤ q := by
  intro q h
  simp only [sieveStep, Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · exact hacc q h
  · rw [Nat.testBit_shiftLeft] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hle, h2⟩ := h
    rw [Nat.testBit_shiftRight] at h2
    have h3 := multMask_dvd h2
    refine ⟨2 * j + 3, by omega, ?_, by omega⟩
    have h5 : 2 * (2 * j + 3) + (q - 2 * (2 * j + 3)) = q := by omega
    rw [h5] at h3
    exact h3

theorem sieve_foldl_inv (lg : ℕ) (l : List ℕ) :
    ∀ acc : ℕ, (∀ q, acc.testBit q = true → ∃ d, 2 ≤ d ∧ d ∣ q ∧ 2 * d ≤ q) →
    ∀ q, (l.foldl (sieveStep lg) acc).testBit q = true → ∃ d, 2 ≤ d ∧ d ∣ q ∧ 2 * d ≤ q := by
  induction l with
  | nil => intro acc hacc; exact hacc
  | cons a t ih =>
    intro acc hacc
    exact ih _ (sieve_step_inv hacc)

theorem sieveMask_sound {lg q : ℕ} (h : (sieveMask lg).testBit q = true) : ¬ q.Prime := by
  have hinv := sieve_foldl_inv lg (List.range (2 ^ (lg / 2) / 2)) 0
    (by intro q hq; simp at hq) q h
  obtain ⟨d, hd2, hdq, hdl⟩ := hinv
  intro hp
  rcases hp.eq_one_or_self_of_dvd d hdq with h1 | h1
  · omega
  · omega

theorem coverb_nsMask_mem (NS : List ℕ) (x : ℕ) (h : (nsMask NS).testBit x = true) :
    x ∈ NS := by
  induction NS with
  | nil => simp [nsMask] at h
  | cons y ys ih =>
    simp only [nsMask, Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft,
      Nat.testBit_two_pow, decide_eq_true_eq] at h
    rcases h with h | h
    · subst h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem nsOk_sound {bits C : ℕ} {NS : List ℕ} (h : nsOk bits C NS = true) :
    ∀ x, x < C → x ∉ NS → bits.testBit x = true := by
  intro x hx hxn
  simp only [nsOk, decide_eq_true_eq] at h
  have h1 := congrArg (fun m => Nat.testBit m x) h
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one, hx,
    decide_true, Bool.and_true] at h1
  have hn : (nsMask NS).testBit x = false := by
    by_contra hc
    exact hxn (coverb_nsMask_mem NS x (by simpa using hc))
  rw [hn, Bool.or_false] at h1
  exact h1

theorem coverInv_of_coverCtxOk3 {fs : Coordinates} (hv : PrimeCoordinates fs) {u T : ℕ}
    (hu : number fs = u) (hT : divisorSum fs - u = T) {data : CentralCoverData} {G : ℕ}
    {NS : List ℕ} (h : coverCtxOk3 u T data G NS = true) : CoverInv u data.low G NS := by
  subst hu
  subst hT
  simp only [coverCtxOk3, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hok, hpos⟩, hd⟩, hns⟩ := h
  have h2 : coverCtxOk2 fs data G = true := by
    simp only [coverCtxOk2, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hok, hpos⟩, hd⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, _⟩ := coverInv_of_coverCtxOk2 hv h2
  obtain ⟨hnodup, hsub⟩ := CentralCoverData.seed_sound hok
  refine ⟨c1, c2, c3, c4, c5, c6, ?_⟩
  intro x hx hxn
  have hbit := nsOk_sound hns x hx hxn
  obtain ⟨t, ht, hs⟩ := testBit_subsetBits hnodup hbit
  exact ⟨t, ht.trans hsub, hs⟩

theorem coverBuild_spec {α : Type} (K : ℕ) (fs : Coordinates) (u T : ℕ)
    (k : List ℕ → List ℕ → ℕ → ℕ → ℕ → List ℕ → α) :
    ∃ seed growth C hi G NS, coverBuild K fs u T k = k seed growth C hi G NS := by
  unfold coverBuild
  simp only [force_eq, forceList_eq]
  exact ⟨_, _, _, _, _, _, rfl⟩

theorem mkCover_sound {K : ℕ} {fs : Coordinates} {u s : ℕ} {c : CoverCtx}
    (hv : PrimeCoordinates fs) (hu : number fs = u) (hs : divisorSum fs = s)
    (h : mkCover K fs u s = some c) : CoverInv u c.C c.G c.NS := by
  unfold mkCover at h
  rw [force_eq] at h
  obtain ⟨seed, growth, C, hi, G, NS, hb⟩ := coverBuild_spec K fs u (s - u)
    (fun (seed growth : List ℕ) (C hi G : ℕ) (NS : List ℕ) =>
      if coverCtxOk3 u (s - u) ⟨seed, growth, C, hi⟩ G NS = true then
        (some ⟨C, G, NS⟩ : Option CoverCtx)
      else none)
  rw [hb] at h
  split at h
  · rename_i hc
    have hc' := Option.some.inj h
    subst hc'
    exact coverInv_of_coverCtxOk3 hv hu (by rw [hs]) (data := ⟨seed, growth, C, hi⟩) hc
  · exact absurd h (by simp)

theorem leaf_number1 (q b : ℕ) : number [(q, b)] = q ^ b := by simp [number]

theorem leaf_divisorSum1 (q b : ℕ) : divisorSum [(q, b)] = powerSum q b := by
  simp [divisorSum]

theorem leaf_powerSum_succ (q a : ℕ) : powerSum q (a + 1) = powerSum q a * q + 1 := by
  rw [powerSum_eq_sum, powerSum_eq_sum, Finset.sum_range_succ', Finset.sum_mul]
  simp [pow_succ]

theorem leaf_powerSum_one (q : ℕ) : powerSum q 1 = q + 1 := by
  show 1 + q ^ 1 = q + 1
  rw [pow_one]; omega

theorem leaf_lt {fs : Coordinates} {q e : ℕ} (hv : PrimeCoordinates (fs ++ [(q, e)])) :
    ∀ x ∈ fs, x.1 < q := by
  intro x hx
  exact (List.pairwise_append.mp hv.2).2.2 x hx (q, e) (by simp)

theorem leaf_not_dvd {fs : Coordinates} {q e : ℕ} (hq : q.Prime)
    (hv : PrimeCoordinates (fs ++ [(q, e)])) : ¬ q ∣ number fs := by
  have hfs := primeCoordinates_left hv
  have hcop : q.Coprime (number fs) :=
    coprime_coordinateProduct hq hfs.1 (fun x hx => (leaf_lt hv x hx).ne')
  intro hd
  exact hq.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcop hd)

theorem ctxLeafOk_sound {B u s P : ℕ} {c : CoverCtx} {fs : Coordinates}
    (hu : number fs = u) (hs : divisorSum fs = s) (hP : 1 < P)
    (hinv : PrimeCoordinates fs → CoverInv u c.C c.G c.NS)
    (h : ctxLeafOk B u s P c = true) : NodeClosed B fs P 1 := by
  intro ys hfit hlen hv hlt hA hprim
  rcases ys with _ | ⟨⟨q, b⟩, _ | ⟨y2, ys⟩⟩
  · simp at hlen
  · obtain ⟨hPq, hq2, hq, hodd, hb, -⟩ := hfit
    have hfs := primeCoordinates_left hv
    have hqu : ¬ q ∣ u := by rw [← hu]; exact leaf_not_dvd hq hv
    have hnum : number (fs ++ [(q, b)]) = u * number [(q, b)] := by
      rw [number_append, hu]
    have hnum1 : number (fs ++ [(q, b)]) = u * q ^ b := by
      rw [hnum, leaf_number1]
    have hsum : ∑ d ∈ u.divisors, d = s := by
      rw [← hu, ← divisorSum_eq hfs]; exact hs
    simp only [ctxLeafOk, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [hnum1] at hlt hA hprim ⊢
      exact x1_sound hsum (hinv hfs) h hq hPq hb hqu hlt hA hprim
    · rw [hnum] at hlt hA hprim ⊢
      have hcop : u.Coprime (number [(q, b)]) := by
        rw [leaf_number1]
        exact Nat.Coprime.pow_right b ((Nat.Prime.coprime_iff_not_dvd hq).2 hqu).symm
      have hv1 : PrimeCoordinates [(q, b)] := ⟨by simp [hq], by simp⟩
      exact xs_sound (ys := [(q, b)]) hsum (hinv hfs) h hv1
        ⟨hPq, hq2, hq, hodd, hb, trivial⟩ hcop hlt hA
  · simp at hlen

theorem leafOk_sound (B K : ℕ) : ChildSound B 1 (leafOk B K) := by
  intro fs u s P cc hu hs hP hodd hcc h
  unfold leafOk at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · exact nodeClosed_of_nondeficient (by norm_num) (by rw [hu, hs]; exact h)
  · exact nodeClosed_of_upper hP (by rw [hu, hs]; exact h)
  · cases cc with
    | some c => exact ctxLeafOk_sound hu hs hP (fun hv => hcc hv) h
    | none =>
      have h' : (match mkCover K fs u s with
          | some c => ctxLeafOk B u s P c
          | none => false) = true := h
      rcases hm : mkCover K fs u s with _ | c
      · rw [hm] at h'
        simp at h'
      · rw [hm] at h'
        exact ctxLeafOk_sound hu hs hP (fun hv => mkCover_sound hv hu hs hm) h'

theorem leaf_expLoop {B r1 : ℕ}
    {child : Coordinates → ℕ → ℕ → ℕ → Option CoverCtx → Bool}
    (hchild : ChildSound B r1 child) {fs : Coordinates} {u s q : ℕ} {cc2 : Option CoverCtx}
    (hu : number fs = u) (hs : divisorSum fs = s) (hq : q.Prime) (hodd : Odd q)
    (hcc : ∀ e, PrimeCoordinates (fs ++ [(q, e)]) → CtxValid (u * q ^ e) cc2) :
    ∀ (fuel a u2 s2 : ℕ), 0 < a → u2 = u * q ^ a → s2 = s * powerSum q a →
      expLoop B child fs s q (tailMinimum (q + 2) r1) cc2 fuel a u2 s2 = true →
      ∀ e, a ≤ e → NodeClosed B (fs ++ [(q, e)]) (q + 2) r1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro a u2 s2 _ _ _ h
    change false = true at h
    exact absurd h (by decide)
  | succ fuel ih =>
    intro a u2 s2 ha hu2 hs2 h
    have h' : (decide (B ≤ u2 * tailMinimum (q + 2) r1) ||
        (child (fs ++ [(q, a)]) u2 s2 (q + 2) cc2 &&
          force (a + 1) fun a1 => force (u2 * q) fun u3 => force (s2 * q + s) fun s3 =>
            expLoop B child fs s q (tailMinimum (q + 2) r1) cc2 fuel a1 u3 s3)) = true := h
    simp only [force_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h'
    rcases h' with hB | ⟨hc, hrec⟩
    · apply nodeClosed_exp_of_size hq.pos
      rw [hu, ← hu2]
      exact hB
    · apply forall_ge_cons (Q := fun e => NodeClosed B (fs ++ [(q, e)]) (q + 2) r1)
      · have hq1 := hq.pos
        refine hchild (fs ++ [(q, a)]) u2 s2 (q + 2) cc2 ?_ ?_ (by omega)
          (hodd.add_even even_two) ?_ hc
        · rw [number_append, hu, leaf_number1, hu2]
        · rw [divisorSum_append, hs, leaf_divisorSum1, hs2]
        · intro hv
          rw [hu2]
          exact hcc a hv
      · intro e he
        refine ih (a + 1) (u2 * q) (s2 * q + s) (by omega) ?_ ?_ hrec e he
        · rw [hu2, pow_succ]; ring
        · rw [hs2, leaf_powerSum_succ]; ring

theorem takeOk_sound {B r1 : ℕ} {child : Coordinates → ℕ → ℕ → ℕ → Option CoverCtx → Bool}
    (hchild : ChildSound B r1 child) {fs : Coordinates} {u s q : ℕ} {cc : Option CoverCtx}
    (hu : number fs = u) (hs : divisorSum fs = s) (hq : q.Prime) (hodd : Odd q)
    (hcc : PrimeCoordinates fs → CtxValid u cc)
    (h : takeOk B r1 child fs u s cc q = true) :
    ∀ e, 0 < e → NodeClosed B (fs ++ [(q, e)]) (q + 2) r1 := by
  have h1 : u * q = u * q ^ 1 := by rw [pow_one]
  have h2 : s * (q + 1) = s * powerSum q 1 := by rw [leaf_powerSum_one]
  have hnone : ∀ h0 : expLoop B child fs s q (tailMinimum (q + 2) r1) none 70 1 (u * q)
      (s * (q + 1)) = true, ∀ e, 0 < e → NodeClosed B (fs ++ [(q, e)]) (q + 2) r1 := by
    intro h0
    exact leaf_expLoop (cc2 := none) hchild hu hs hq hodd (fun e _ => trivial) 70 1 (u * q) (s * (q + 1))
      one_pos h1 h2 h0
  cases cc with
  | none =>
    simp only [takeOk, force_eq] at h
    exact hnone h
  | some c =>
    simp only [takeOk, force_eq] at h
    cases hl : liftOk u s q c
    · rw [hl] at h
      simp only [cond_false] at h
      exact hnone h
    · rw [hl] at h
      simp only [cond_true] at h
      refine leaf_expLoop hchild hu hs hq hodd ?_ 70 1 (u * q) (s * (q + 1))
        one_pos h1 h2 h
      intro e hv
      have hvfs := primeCoordinates_left hv
      have hinv : CoverInv u c.C c.G c.NS := hcc hvfs
      simp only [liftOk, Bool.and_eq_true, decide_eq_true_eq] at hl
      have hps : ∑ d ∈ u.properDivisors, d = s - u := by
        rw [← hu, ← hs]; exact properSum_of_validCoordinates hvfs
      have hqu : ¬ q ∣ u := by rw [← hu]; exact leaf_not_dvd hq hv
      exact CoverInv.lift hinv hq hqu (by rw [hps]; exact hl.1) (by rw [hps]; exact hl.2) e

theorem engine_branchLoop_succ (B r1 skip : ℕ)
    (child : Coordinates → ℕ → ℕ → ℕ → Option CoverCtx → Bool)
    (fs : Coordinates) (u s : ℕ) (cc : Option CoverCtx) (stop n q : ℕ) :
    branchLoop B r1 skip child fs u s cc stop (n + 1) q =
      (decide (stop ≤ q) ||
        (bif skip.testBit q then branchLoop B r1 skip child fs u s cc stop n (q + 2)
         else
           decide (B ≤ u * tailMinimum q (r1 + 1)) ||
           decide (s * tailNum q (r1 + 1) ≤ 2 * (u * tailDen q (r1 + 1))) ||
           (takeOk B r1 child fs u s cc q &&
             branchLoop B r1 skip child fs u s cc stop n (q + 2)))) := by
  first
    | (simp only [branchLoop, Nat.rec_add_one, force_eq]; done)
    | (unfold branchLoop; simp only [force_eq]; done)
    | (unfold branchLoop; simp only [force_eq])
    | rfl

theorem engine_odd_max {a b : ℕ} (ha : Odd a) (hb : Odd b) : Odd (max a b) := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem branchLoop_sound {B r1 skip : ℕ}
    {child : Coordinates → ℕ → ℕ → ℕ → Option CoverCtx → Bool}
    (hchild : ChildSound B r1 child) (hskip : ∀ q, skip.testBit q = true → ¬ q.Prime)
    {fs : Coordinates} {u s : ℕ} {cc : Option CoverCtx} {stop fuel q0 : ℕ}
    (hu : number fs = u) (hs : divisorSum fs = s) (hodd : Odd q0) (hq0 : 1 < q0)
    (hcc : PrimeCoordinates fs → CtxValid u cc)
    (h : branchLoop B r1 skip child fs u s cc stop fuel q0 = true) :
    RangeClosed B fs q0 stop (r1 + 1) := by
  subst hu hs
  induction fuel generalizing q0 with
  | zero => exact absurd h (by simp [branchLoop])
  | succ n ih =>
    rw [engine_branchLoop_succ] at h
    by_cases hstop : stop ≤ q0
    · intro q e ys hq hfit hlen hpc hlt hab hprim
      obtain ⟨hpq, -⟩ := hfit
      omega
    · have hodd2 : Odd (q0 + 2) := hodd.add_even even_two
      cases hsk : skip.testBit q0
      · rw [hsk] at h
        simp only [cond_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with h | (h | h) | ⟨h1, h2⟩
        · exact absurd h hstop
        · exact rangeClosed_of_nodeClosed (nodeClosed_of_size h)
        · exact rangeClosed_of_nodeClosed (nodeClosed_of_upper hq0 h)
        · exact rangeClosed_step hodd
            (fun hprime => takeOk_sound hchild rfl rfl hprime hodd hcc h1)
            (ih hodd2 (by omega) h2)
      · rw [hsk] at h
        simp only [cond_true, Bool.or_eq_true, decide_eq_true_eq] at h
        rcases h with h | h
        · exact absurd h hstop
        · exact rangeClosed_step hodd (fun hp => absurd hp (hskip q0 hsk))
            (ih hodd2 (by omega) h)

theorem engine_ctxBranch {B r1 skip : ℕ}
    {child : Coordinates → ℕ → ℕ → ℕ → Option CoverCtx → Bool}
    (hchild : ChildSound B r1 child) (hskip : ∀ q, skip.testBit q = true → ¬ q.Prime)
    {fs : Coordinates} {u s P1 : ℕ} {cc : Option CoverCtx}
    (hu : number fs = u) (hs : divisorSum fs = s) (hP1 : 1 < P1) (hodd : Odd P1)
    (hcc : PrimeCoordinates fs → CtxValid u cc)
    (h : ctxBranchOk B r1 skip child fs u s P1 cc = true) :
    NodeClosed B fs P1 (r1 + 1) := by
  have hbr : ∀ c : Option CoverCtx, (PrimeCoordinates fs → CtxValid u c) →
      branchLoop B r1 skip child fs u s c B 4000000 P1 = true →
      NodeClosed B fs P1 (r1 + 1) := by
    intro c hc hb
    exact nodeClosed_of_rangeClosed (Nat.succ_pos _)
      (branchLoop_sound hchild hskip hu hs hodd hP1 hc hb)
  cases cc with
  | none => exact hbr none hcc h
  | some c =>
    have h' : xsOk B u s P1 (r1 + 1) c.C c.G c.NS = true ∨
        branchLoop B r1 skip child fs u s (some c) B 4000000 P1 = true := by
      simpa only [ctxBranchOk, Bool.or_eq_true] using h
    rcases h' with hx | hb
    · intro ys hfit hlen hpc hlt hab hprim
      have hv := primeCoordinates_left hpc
      have hinv : CoverInv u c.C c.G c.NS := hcc hv
      have hys : PrimeCoordinates ys :=
        ⟨fun x hx => hpc.1 x (List.mem_append_right _ hx),
          (List.pairwise_append.mp hpc.2).2.1⟩
      have hcop : u.Coprime (number ys) := by
        have key : ∀ x ∈ fs, (x.1 ^ x.2).Coprime (number ys) := by
          intro x hx
          apply Nat.Coprime.pow_left
          apply coprime_coordinateProduct (hv.1 x hx) hys.1
          intro y hy heq
          have := (List.pairwise_append.mp hpc.2).2.2 x hx y hy
          omega
        rw [← hu]
        show (List.prod (fs.map fun x : ℕ × ℕ => x.1 ^ x.2)).Coprime _
        apply Nat.coprime_list_prod_left_iff.mpr
        intro w hw
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
        exact key x hx
      have hsum : ∑ d ∈ u.divisors, d = s := by
        rw [← hu, ← hs]
        exact (divisorSum_eq hv).symm
      have hok : xsOk B u s P1 ys.length c.C c.G c.NS = true := by
        rw [hlen]
        exact hx
      have hlt' : u * number ys < B := by
        rw [number_append, hu] at hlt
        exact hlt
      have hab' : (u * number ys).Abundant := by
        rw [number_append, hu] at hab
        exact hab
      have := xs_sound hsum hinv hok hys hfit hcop hlt' hab'
      rw [number_append, hu]
      exact this
    · exact hbr (some c) hcc hb

theorem nodeStep_sound {B K r1 skip : ℕ}
    {child : Coordinates → ℕ → ℕ → ℕ → Option CoverCtx → Bool} (hr1 : 0 < r1)
    (hchild : ChildSound B r1 child) (hskip : ∀ q, skip.testBit q = true → ¬ q.Prime) :
    ChildSound B (r1 + 1) (nodeStep B K r1 skip child) := by
  intro fs u s P cc hu hs hP hPodd hcc h
  subst hu hs
  unfold nodeStep at h
  simp only [force_eq, Bool.or_eq_true, decide_eq_true_eq] at h
  by_cases hnd : 2 * number fs ≤ divisorSum fs
  · exact nodeClosed_of_nondeficient (Nat.succ_pos _) hnd
  · have hdef : divisorSum fs < 2 * number fs := by omega
    have hodd1 : Odd (max P (thr (number fs) (divisorSum fs))) :=
      engine_odd_max hPodd (thr_odd _ _)
    have hgt1 : 1 < max P (thr (number fs) (divisorSum fs)) :=
      lt_of_lt_of_le hP (le_max_left _ _)
    have key : NodeClosed B fs (max P (thr (number fs) (divisorSum fs))) (r1 + 1) := by
      generalize max P (thr (number fs) (divisorSum fs)) = P1 at h hodd1 hgt1 ⊢
      rcases h with h | (h | h) | h
      · exact absurd h hnd
      · exact nodeClosed_of_size h
      · exact nodeClosed_of_upper hgt1 h
      · cases cc with
        | some c => exact engine_ctxBranch hchild hskip rfl rfl hgt1 hodd1 hcc h
        | none =>
          refine engine_ctxBranch (cc := mkCover K fs (number fs) (divisorSum fs)) hchild hskip rfl rfl
            hgt1 hodd1 ?_ h
          intro hv
          cases hm : mkCover K fs (number fs) (divisorSum fs) with
          | none => exact True.intro
          | some c => exact mkCover_sound hv rfl rfl hm
    exact nodeClosed_of_jump (by omega) hdef key

theorem rangeStep_sound {B K r1 skip : ℕ}
    {child : Coordinates → ℕ → ℕ → ℕ → Option CoverCtx → Bool} (hr1 : 0 < r1)
    (hchild : ChildSound B r1 child) (hskip : ∀ q, skip.testBit q = true → ¬ q.Prime)
    {fs : Coordinates} {u s q0 stop : ℕ} (hu : number fs = u) (hs : divisorSum fs = s)
    (h : rangeStep B K r1 skip child fs u s q0 stop = true) :
    RangeClosed B fs q0 stop (r1 + 1) := by
  subst hu hs
  unfold rangeStep at h
  simp only [force_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hdef, hq⟩, hq1⟩, h⟩ := h
  have hodd1 : Odd (max q0 (thr (number fs) (divisorSum fs))) :=
    engine_odd_max (Nat.odd_iff.mpr hq) (thr_odd _ _)
  have hgt1 : 1 < max q0 (thr (number fs) (divisorSum fs)) :=
    lt_of_lt_of_le hq1 (le_max_left _ _)
  apply rangeClosed_of_jump (by omega) hdef
  cases hm : mkCover K fs (number fs) (divisorSum fs) with
  | none =>
    rw [hm] at h
    exact branchLoop_sound (cc := none) hchild hskip rfl rfl hodd1 hgt1
      (fun _ => True.intro) h
  | some c =>
    rw [hm] at h
    exact branchLoop_sound (cc := some c) hchild hskip rfl rfl hodd1 hgt1
      (fun hv => mkCover_sound hv rfl rfl hm) h

theorem rangeOk_sound {B K lg r : ℕ} {fs : Coordinates} {q0 stop : ℕ}
    (h : rangeOk B K lg r fs q0 stop = true) : RangeClosed B fs q0 stop r := by
  unfold rangeOk at h
  simp only [force_eq] at h
  generalize hsk : sieveMask lg = skip at h
  have hskip : ∀ q, skip.testBit q = true → ¬ q.Prime := by
    rw [← hsk]
    exact fun q hq => sieveMask_sound hq
  have c1 : ChildSound B 1 (node1 B K) := leafOk_sound B K
  have c2 : ChildSound B 2 (node2 B K skip) := nodeStep_sound (by norm_num) c1 hskip
  have c3 : ChildSound B 3 (node3 B K skip) := nodeStep_sound (by norm_num) c2 hskip
  have c4 : ChildSound B 4 (node4 B K skip) := nodeStep_sound (by norm_num) c3 hskip
  have c5 : ChildSound B 5 (node5 B K skip) := nodeStep_sound (by norm_num) c4 hskip
  rcases r with _ | _ | _ | _ | _ | _ | _ | r
  · cases h
  · cases h
  · exact rangeStep_sound (r1 := 1) (by norm_num) c1 hskip rfl rfl h
  · exact rangeStep_sound (r1 := 2) (by norm_num) c2 hskip rfl rfl h
  · exact rangeStep_sound (r1 := 3) (by norm_num) c3 hskip rfl rfl h
  · exact rangeStep_sound (r1 := 4) (by norm_num) c4 hskip rfl rfl h
  · exact rangeStep_sound (r1 := 5) (by norm_num) c5 hskip rfl rfl h
  · cases h

theorem decode_head {l : List (ℕ × ℕ)} {q e : ℕ}
    (hp : l.Pairwise (fun x y => x.1 < y.1)) (hge : ∀ x ∈ l, q ≤ x.1)
    (hm : (q, e) ∈ l) : ∃ t, l = (q, e) :: t ∧ ∀ x ∈ t, q < x.1 := by
  cases l with
  | nil => simp at hm
  | cons x t =>
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp hm with h | h
    · subst h
      exact ⟨t, rfl, fun y hy => hp.1 y hy⟩
    · have h1 : x.1 < q := hp.1 _ h
      have h2 : q ≤ x.1 := hge x (by simp)
      omega

theorem decode_tailFits {n : ℕ} (ho : Odd n) :
    ∀ (l : List (ℕ × ℕ)) (p : ℕ), l.Pairwise (fun x y => x.1 < y.1) →
      (∀ x ∈ l, x ∈ primeCoordinates n) → (∀ x ∈ l, p ≤ x.1) → TailFits p l
  | [], _, _, _, _ => trivial
  | (q, e) :: t, p, hp, hm, hge => by
    have hq : (q, e) ∈ primeCoordinates n := hm _ (by simp)
    have hpr := primeCoordinates_prime_pos hq
    have hpq : q.Prime := hpr.1
    have hod : Odd q := primeCoordinates_odd ho hq
    rw [List.pairwise_cons] at hp
    obtain ⟨k, hk⟩ := hod
    have h2 := hpq.two_le
    refine ⟨hge (q, e) (by simp), by omega, hpq, ⟨k, hk⟩, hpr.2, ?_⟩
    refine decode_tailFits ho t (q + 2) hp.2 (fun x hx => hm x (List.mem_cons_of_mem _ hx)) ?_
    intro x hx
    have h3 : q < x.1 := hp.1 x hx
    have h4 : Odd x.1 := primeCoordinates_odd ho (hm x (List.mem_cons_of_mem _ hx))
    obtain ⟨j, hj⟩ := h4
    omega

theorem decode_shape {n : ℕ} (ho : Odd n) (h3 : 3 ∣ n) (h5 : ¬ 5 ∣ n) (h7 : 7 ∣ n)
    (hn0 : n ≠ 0) :
    ∃ L2 : List (ℕ × ℕ), primeCoordinates n =
      (3, n.factorization 3) :: (7, n.factorization 7) :: L2 ∧ ∀ x ∈ L2, 11 ≤ x.1 := by
  obtain ⟨L1, hL, h5L⟩ := primeCoordinates_three ho h3
  have hge7 : ∀ x ∈ L1, 7 ≤ x.1 := by
    rintro ⟨p, a'⟩ hx
    have hmem : (p, a') ∈ primeCoordinates n := by
      rw [hL]; exact List.mem_cons_of_mem _ hx
    have hod : Odd p := primeCoordinates_odd ho hmem
    have h5p : 5 ≤ p := h5L _ hx
    have hne : p ≠ 5 := by
      intro h
      apply h5
      have := (mem_primeCoordinates.mp hmem).1
      rw [h] at this
      exact Nat.dvd_of_mem_primeFactors this
    obtain ⟨k, hk⟩ := hod
    show 7 ≤ p
    omega
  have hmem7 : (7, n.factorization 7) ∈ primeCoordinates n :=
    mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by norm_num, h7, hn0⟩, rfl⟩
  have hm7 : (7, n.factorization 7) ∈ L1 := by
    rw [hL] at hmem7
    rcases List.mem_cons.mp hmem7 with h | h
    · simp at h
    · exact h
  have hpair := primeCoordinates_pairwise n
  rw [hL, List.pairwise_cons] at hpair
  obtain ⟨L2, hL1, hL2⟩ := decode_head hpair.2 hge7 hm7
  refine ⟨L2, by rw [hL, hL1], ?_⟩
  intro x hx
  have hxm : x ∈ primeCoordinates n := by
    rw [hL, hL1]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
  have hpr : x.1.Prime := (primeCoordinates_prime_pos hxm).1
  have hod : Odd x.1 := primeCoordinates_odd ho hxm
  have hgt : 7 < x.1 := hL2 x hx
  have h9 : x.1 ≠ 9 := by
    intro h
    rw [h] at hpr
    exact absurd hpr (by norm_num)
  obtain ⟨k, hk⟩ := hod
  omega

theorem h3_of_families
    (hA : ∀ b, 1 ≤ b → RangeClosed (10 ^ 21) [(3, 1), (7, b)] 11 13 4)
    (hB : ∀ a, 2 ≤ a → RangeClosed (10 ^ 21) [(3, a)] 7 9 5)
    {n : ℕ} (hn : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) (hc : n.primeFactors.card = 6)
    (h3 : 3 ∣ n) (h5 : ¬ 5 ∣ n) (h7 : 7 ∣ n) (h11 : n.factorization 3 = 1 → 11 ∣ n) :
    n.Pseudoperfect := by
  have hn0 : n ≠ 0 := ho.pos.ne'
  have pcL : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise n⟩
  have hnum : number (primeCoordinates n) = n := by
    unfold number
    exact primeCoordinates_prod hn0
  obtain ⟨L2, hsh, h11L⟩ := decode_shape ho h3 h5 h7 hn0
  have hpair := primeCoordinates_pairwise n
  rw [hsh] at hpair
  have hlen : L2.length = 4 := by
    have h := primeCoordinates_length n
    rw [hc, hsh] at h
    simp at h
    omega
  have hsub : ∀ x ∈ L2, x ∈ primeCoordinates n := fun x hx => by
    rw [hsh]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
  have hmem7 : (7, n.factorization 7) ∈ primeCoordinates n := by
    rw [hsh]; simp
  have hb : 0 < n.factorization 7 := (primeCoordinates_prime_pos hmem7).2
  have hpair1 := (List.pairwise_cons.mp hpair).2
  have hpair2 := (List.pairwise_cons.mp hpair1).2
  by_cases h1 : n.factorization 3 = 1
  · have h11d := h11 h1
    have hm11 : (11, n.factorization 11) ∈ primeCoordinates n :=
      mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by norm_num, h11d, hn0⟩, rfl⟩
    have hm11' : (11, n.factorization 11) ∈ L2 := by
      rw [hsh] at hm11
      rcases List.mem_cons.mp hm11 with h | h
      · simp at h
      · rcases List.mem_cons.mp h with h | h
        · simp at h
        · exact h
    obtain ⟨L3, hL2, hL3⟩ := decode_head hpair2 h11L hm11'
    have hlen3 : L3.length = 3 := by
      rw [hL2] at hlen
      simp at hlen
      omega
    have hfit : TailFits 11 ((11, n.factorization 11) :: L3) := by
      refine decode_tailFits ho _ 11 ?_ ?_ ?_
      · rw [← hL2]; exact hpair2
      · rw [← hL2]; exact hsub
      · rw [← hL2]; exact h11L
    have hcat : [(3, 1), (7, n.factorization 7)] ++ (11, n.factorization 11) :: L3 =
        primeCoordinates n := by
      rw [hsh, hL2, h1]
      try rfl
    have hnum2 : number ([(3, 1), (7, n.factorization 7)] ++
        (11, n.factorization 11) :: L3) = n := by
      rw [hcat]; exact hnum
    have hR := hA _ hb
    unfold RangeClosed at hR
    have h := hR 11 (n.factorization 11) L3 (by norm_num) hfit (by simp [hlen3])
      (by rw [hcat]; exact pcL) (by rw [hnum2]; exact hn) (by rw [hnum2]; exact ha)
      (by rw [hnum2]; exact hprim)
    rwa [hnum2] at h
  · have ha0 : 0 < n.factorization 3 := Nat.prime_three.factorization_pos_of_dvd hn0 h3
    have ha2 : 2 ≤ n.factorization 3 := by omega
    have hfit : TailFits 7 ((7, n.factorization 7) :: L2) := by
      refine decode_tailFits ho _ 7 hpair1 ?_ ?_
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hmem7
        · exact hsub x hx
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · simp
        · have := h11L x hx
          omega
    have hcat : [(3, n.factorization 3)] ++ (7, n.factorization 7) :: L2 =
        primeCoordinates n := by
      rw [hsh]
      try rfl
    have hnum2 : number ([(3, n.factorization 3)] ++ (7, n.factorization 7) :: L2) = n := by
      rw [hcat]; exact hnum
    have hR := hB _ ha2
    unfold RangeClosed at hR
    have h := hR 7 (n.factorization 7) L2 (by norm_num) hfit (by simp [hlen])
      (by rw [hcat]; exact pcL) (by rw [hnum2]; exact hn) (by rw [hnum2]; exact ha)
      (by rw [hnum2]; exact hprim)
    rwa [hnum2] at h

noncomputable def fc {α : Type} (v : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun p _ => k p) (Nat.succ v)

noncomputable def fcList {α : Type} (l : List ℕ) (k : List ℕ → α) : α :=
  List.rec (motive := fun _ => (List ℕ → α) → α) (fun k => k [])
    (fun x _ ih k => fc x fun x1 => ih fun r => k (x1 :: r)) l k

def tb (m x : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m x) 1) 1

noncomputable def holesF (B u d P M bound : ℕ) (fuel : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun _ _ => false)
    (fun _ ih x qx =>
      bif Nat.ble bound x then true
      else bif (tb M x && (Nat.ble P qx && Nat.ble (Nat.succ (Nat.mul u qx)) B)) then false
      else fc (Nat.add x d) fun x1 => fc (Nat.sub qx 1) fun q1 => ih x1 q1)
    fuel

noncomputable def zoneF (B u s qz M bound : ℕ) (fuel : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun _ _ => false)
    (fun _ ih pw sig =>
      fc (Nat.mul u pw) fun n =>
        bif Nat.ble B n then true
        else fc (Nat.sub (Nat.mul s sig) (Nat.mul 2 n)) fun e =>
          bif (Nat.ble (Nat.succ e) bound && tb M e) then false
          else fc (Nat.mul pw qz) fun pw1 => fc (Nat.add sig pw1) fun sig1 => ih pw1 sig1)
    fuel

noncomputable def x1M (B u s P C G M bound : ℕ) : Bool :=
  fc (Nat.mul 2 u) fun u2 =>
  bif Nat.ble u2 s then false
  else
    fc (Nat.sub u2 s) fun d =>
    fc (Nat.sub s u) fun T =>
    fc (Nat.div s d) fun k =>
    fc (Nat.sub s (Nat.mul k d)) fun rho =>
    fc (Nat.div (Nat.sub u2 1) d) fun qa =>
    fc (Nat.div (Nat.sub B 1) u) fun qb =>
    fc (Nat.mul 2 C) fun c2 =>
    Nat.ble (Nat.add (Nat.mul (bif Nat.ble qa qb then qa else qb) G) c2) (Nat.succ T) &&
    (Nat.ble (Nat.add u c2) (Nat.succ (Nat.mul (Nat.succ P) T)) &&
    (holesF B u d P M bound (Nat.succ bound) rho k &&
    (Nat.beq rho 0 || (Nat.ble (Nat.add k 2) P ||
      (fc (Nat.succ k) fun qz => fc (Nat.mul qz qz) fun pw =>
        zoneF B u s qz M bound 80 pw (Nat.succ (Nat.add qz pw)))))))

noncomputable def x1F (B u s P C G : ℕ) (NS : List ℕ) : Bool :=
  fc (nsMask NS) fun M => x1M B u s P C G M (Nat.succ (Nat.log2 M))

noncomputable def sizeLiftF (B C2 G : ℕ) (rem : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
    (fun _ _ _ => true)
    (fun n ih base Tl P =>
      Nat.ble B (Nat.mul base
          (Nat.pow (Nat.succ (Nat.div (Nat.sub (Nat.succ Tl) C2) G)) (Nat.succ n))) &&
        (fc (Nat.mul base P) fun b1 => fc (Nat.mul Tl P) fun t1 => fc (Nat.add P 2) fun p1 =>
          ih b1 t1 p1))
    rem

noncomputable def invF (A : ℕ) (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (fun _ _ a0 _ _ => a0)
    (fun _ ih r0 r1 a0 a1 sg =>
      bif Nat.beq r1 0 then (bif Nat.beq sg 0 then a0 else Nat.sub A a0)
      else fc (Nat.mod r0 r1) fun r2 =>
        fc (Nat.add a0 (Nat.mul (Nat.div r0 r1) a1)) fun a2 =>
          fc (Nat.sub 1 sg) fun sg1 => ih r1 r2 a1 a2 sg1)
    fuel

noncomputable def xsHolesF (B u s : ℕ) (NS : List ℕ) : Bool :=
  fc (Nat.mul 2 u) fun u2 =>
  fc (Nat.gcd u2 s) fun g =>
  bif List.rec (motive := fun _ => Bool) true
      (fun x _ ih => bif Nat.beq (Nat.mod x g) 0 then false else ih) NS then true
  else
    fc (Nat.div s g) fun A =>
    fc (Nat.div u2 g) fun D =>
    fc (invF A 200 A (Nat.mod D A) 0 1 1) fun inv =>
      Nat.beq (Nat.mod (Nat.mul D inv) A) (Nat.mod 1 A) &&
        List.rec (motive := fun _ => Bool) true
          (fun x _ ih =>
            bif Nat.beq (Nat.mod x g) 0 then
              (Nat.ble B (Nat.mul u
                (Nat.mod (Nat.mul (Nat.sub A (Nat.mod (Nat.div x g) A)) inv) A)) && ih)
            else ih) NS

noncomputable def xsF (B u s P r C G : ℕ) (NS : List ℕ) : Bool :=
  fc (Nat.sub s u) fun T =>
  fc (Nat.mul 2 C) fun c2 =>
  Nat.ble (Nat.add u c2) (Nat.succ (Nat.mul (Nat.succ P) T)) &&
    (sizeLiftF B c2 G r u T P && xsHolesF B u s NS)

noncomputable def andB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false y x

noncomputable def divChainF (u : ℕ) (fin : ℕ → Bool) (l : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) fin
    (fun d _ ih lo =>
      andB (Nat.ble lo d) (andB (Nat.beq (Nat.mod u d) 0)
        (andB (Nat.ble (Nat.succ d) u) (ih (Nat.succ d))))) l

noncomputable def growChainF (C T : ℕ) (l : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool)
    (fun hi => andB (Nat.ble C hi) (andB (Nat.ble hi T) (Nat.ble (Nat.div T 2) hi)))
    (fun w _ ih b => andB (Nat.ble (Nat.add C w) (Nat.succ b)) (ih (Nat.add b w))) l

noncomputable def sumF : List ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => Nat.add d ih)

noncomputable def subsetBitsF : List ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ) 1 (fun w _ ih => Nat.lor ih (Nat.shiftLeft ih w))

noncomputable def coverOkF (u T : ℕ) (seed growth : List ℕ) (C hi G : ℕ) (NS : List ℕ) : Bool :=
  andB (divChainF u (divChainF u (fun _ => true) growth) seed 0)
  (fc (subsetBitsF seed) fun bits =>
    fc (Nat.sub (Nat.pow 2 (Nat.sub (Nat.succ hi) C)) 1) fun mask =>
    andB (Nat.beq (Nat.land (Nat.shiftRight bits C) mask) mask)
    (andB (growChainF C T growth hi)
    (andB (Nat.ble 1 C) (andB (Nat.ble 1 G) (andB (Nat.ble C u) (andB (Nat.ble (Nat.mul 2 C) T)
    (andB (denseBitsOk bits C G) (nsOk bits C NS))))))))

noncomputable def scaleF (p : ℕ) : List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun y _ ih => Nat.mul p y :: ih)

noncomputable def mergeMulF (p : ℕ) : List ℕ → List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ)
    (fun ys => scaleF p ys)
    (fun x xs ihx =>
      List.rec (motive := fun _ => List ℕ)
        (x :: xs)
        (fun y ys1 ihy =>
          Bool.rec (motive := fun _ => List ℕ)
            (Nat.mul p y :: ihy)
            (x :: ihx (y :: ys1))
            (Nat.ble x (Nat.mul p y))))

noncomputable def powMergeF (p : ℕ) (R : List ℕ) (e : ℕ) : ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → List ℕ)
    (fun _ acc => acc)
    (fun _ ih pw acc => ih (Nat.mul pw p) (mergeMulF pw acc R))
    e

noncomputable def sortedDivsF (fs : Coordinates) : List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ) (fun acc => acc)
    (fun pe _ ih acc => ih (powMergeF pe.1 acc pe.2 pe.1 acc)) fs [1]

noncomputable def splitK {α : Type} (u : ℕ) (l : List ℕ) : ℕ → (List ℕ → List ℕ → α) → α :=
  List.rec (motive := fun _ => ℕ → (List ℕ → List ℕ → α) → α)
    (fun _ k => k [] [])
    (fun d t ih room k =>
      Bool.rec (motive := fun _ => α) (k [] (d :: t))
        (ih (Nat.sub room d) fun sd rest => k (d :: sd) rest)
        (andB (Nat.ble d room) (Nat.ble (Nat.succ d) u))) l

noncomputable def growAscF (u C target : ℕ) (l : List ℕ) : ℕ → List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ)
    (fun _ => [])
    (fun d _ ih hi =>
      Bool.rec (motive := fun _ => List ℕ) [] (d :: ih (Nat.add hi d))
        (andB (Nat.ble (Nat.succ hi) target)
          (andB (Nat.ble (Nat.add C d) (Nat.succ hi)) (Nat.ble (Nat.succ d) u)))) l

noncomputable def log2F (m : ℕ) (n : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun r => r)
    (fun j ih r =>
      ih (Bool.rec (motive := fun _ => ℕ) (Nat.add r (Nat.pow 2 j)) r
        (Nat.beq (Nat.shiftRight m (Nat.add r (Nat.pow 2 j))) 0)))
    n

noncomputable def lowOfF (bits W : ℕ) : ℕ :=
  fc (Nat.sub (Nat.pow 2 (Nat.succ (Nat.div W 2))) 1) fun mask =>
  fc (Nat.xor mask (Nat.land mask bits)) fun missing =>
  Bool.rec (motive := fun _ => ℕ) (Nat.succ (log2F missing 14 0)) 0 (Nat.beq missing 0)

noncomputable def findGF (bits C : ℕ) (fuel : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun G _ => G)
    (fun _ ih G fold =>
      Bool.rec (motive := fun _ => ℕ)
        (ih (Nat.succ G) (Nat.lor fold (Nat.shiftRight bits G)))
        G
        (Nat.beq (Nat.land fold (Nat.sub (Nat.pow 2 (Nat.sub (Nat.succ C) G)) 1))
          (Nat.sub (Nat.pow 2 (Nat.sub (Nat.succ C) G)) 1)))
    fuel

noncomputable def nsScanF (m : ℕ) (n : ℕ) : List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => List ℕ → List ℕ)
    (fun acc => acc)
    (fun x ih acc => ih (Bool.rec (motive := fun _ => List ℕ) acc (x :: acc) (tb m x)))
    n

noncomputable def coverBuildF {α : Type} (K : ℕ) (fs : Coordinates) (u T : ℕ)
    (k : List ℕ → List ℕ → ℕ → ℕ → ℕ → List ℕ → α) : α :=
  splitK u (sortedDivsF fs) K fun seed rest =>
  fc (sumF seed) fun W =>
  fc (subsetBitsF seed) fun bits =>
  fc (lowOfF bits W) fun C =>
  fc (Nat.sub W C) fun hi =>
  k seed (growAscF u C (Nat.div T 2) rest hi) C hi (findGF bits C 64 1 bits)
    (nsScanF (Nat.xor (Nat.sub (Nat.pow 2 C) 1) (Nat.land (Nat.sub (Nat.pow 2 C) 1) bits)) C [])

noncomputable def mkCoverF (K : ℕ) (fs : Coordinates) (u s : ℕ) : Option CoverCtx :=
  fc (Nat.sub s u) fun T =>
  coverBuildF K fs u T fun seed growth C hi G NS =>
    bif coverOkF u T seed growth C hi G NS then
      fc G fun G1 => fcList NS fun NS1 => some ⟨C, G1, NS1⟩
    else none

noncomputable def ctxLeafF (B u s P : ℕ) (c : CoverCtx) : Bool :=
  x1F B u s P c.C c.G c.NS || xsF B u s P 1 c.C c.G c.NS

noncomputable def leafF (B K : ℕ) (fs : Coordinates) (u s P : ℕ) (cc : Option CoverCtx) : Bool :=
  Nat.ble (Nat.mul 2 u) s ||
    (Nat.ble (Nat.mul s P) (Nat.mul 2 (Nat.mul u (Nat.sub P 1))) ||
      (match cc with
       | some c => ctxLeafF B u s P c
       | none =>
         match mkCoverF K fs u s with
         | some c => ctxLeafF B u s P c
         | none => false))

noncomputable def tailsK {α : Type} (r : ℕ) : ℕ → (ℕ → ℕ → α) → α :=
  Nat.rec (motive := fun _ => ℕ → (ℕ → ℕ → α) → α)
    (fun _ k => k 1 1)
    (fun _ ih p k => ih (Nat.add p 2) fun tm td =>
      fc (Nat.mul p tm) fun tm1 => fc (Nat.mul (Nat.sub p 1) td) fun td1 => k tm1 td1)
    r

noncomputable def expLoopF (B : ℕ) (child : Coordinates → ℕ → ℕ → ℕ → Option CoverCtx → Bool)
    (fs : Coordinates) (s q q2 tm : ℕ) (cc : Option CoverCtx) (fuel : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
    (fun _ _ _ => false)
    (fun _ ih a u2 s2 =>
      Nat.ble B (Nat.mul u2 tm) ||
        (child (fs ++ [(q, a)]) u2 s2 q2 cc &&
          (fc (Nat.mul u2 q) fun u3 => fc (Nat.add (Nat.mul s2 q) s) fun s3 =>
            ih (Nat.succ a) u3 s3)))
    fuel

noncomputable def takeOkF (B : ℕ) (child : Coordinates → ℕ → ℕ → ℕ → Option CoverCtx → Bool)
    (fs : Coordinates) (u s T : ℕ) (cc : Option CoverCtx) (q q2 tm : ℕ) : Bool :=
  fc (Nat.mul u q) fun u2 => fc (Nat.mul s (Nat.succ q)) fun s2 =>
    match cc with
    | none => expLoopF B child fs s q q2 tm none 70 1 u2 s2
    | some c =>
      bif Nat.ble (Nat.add (Nat.mul q c.G) (Nat.mul 2 c.C)) (Nat.succ T) &&
          Nat.ble (Nat.add u (Nat.mul 2 c.C)) (Nat.succ (Nat.mul (Nat.succ q) T)) then
        expLoopF B child fs s q q2 tm (some c) 70 1 u2 s2
      else expLoopF B child fs s q q2 tm none 70 1 u2 s2

noncomputable def branchLoopF (B r1 skip : ℕ)
    (child : Coordinates → ℕ → ℕ → ℕ → Option CoverCtx → Bool)
    (fs : Coordinates) (u s T : ℕ) (cc : Option CoverCtx) (stop fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool)
    (fun _ => false)
    (fun _ ih q =>
      Nat.ble stop q ||
        (fc (Nat.add q 2) fun q2 =>
          bif tb skip q then ih q2
          else tailsK r1 q2 fun tm td =>
            Nat.ble B (Nat.mul u (Nat.mul q tm)) ||
            (Nat.ble (Nat.mul s (Nat.mul q tm))
                (Nat.mul 2 (Nat.mul u (Nat.mul (Nat.sub q 1) td))) ||
            (takeOkF B child fs u s T cc q q2 tm && ih q2))))
    fuel

noncomputable def thrF (u2 s : ℕ) : ℕ :=
  Nat.succ (Nat.mul 2 (Nat.div (Nat.succ (Nat.div s (Nat.sub u2 s))) 2))

noncomputable def ctxBranchF (B r1 skip : ℕ)
    (child : Coordinates → ℕ → ℕ → ℕ → Option CoverCtx → Bool)
    (fs : Coordinates) (u s T P1 : ℕ) (c : CoverCtx) : Bool :=
  xsF B u s P1 (Nat.succ r1) c.C c.G c.NS ||
    branchLoopF B r1 skip child fs u s T (some c) B 4000000 P1

noncomputable def nodeStepF (B K r1 skip : ℕ)
    (child : Coordinates → ℕ → ℕ → ℕ → Option CoverCtx → Bool)
    (fs : Coordinates) (u s P : ℕ) (cc : Option CoverCtx) : Bool :=
  fc (Nat.mul 2 u) fun u2 =>
  Nat.ble u2 s ||
    (fc (Nat.sub s u) fun T =>
     fc (thrF u2 s) fun t =>
     fc (bif Nat.ble P t then t else P) fun P1 =>
      tailsK (Nat.succ r1) P1 fun tm td =>
        Nat.ble B (Nat.mul u tm) ||
        (Nat.ble (Nat.mul s tm) (Nat.mul u2 td) ||
        (match cc with
         | some c => ctxBranchF B r1 skip child fs u s T P1 c
         | none =>
           match mkCoverF K fs u s with
           | some c => ctxBranchF B r1 skip child fs u s T P1 c
           | none => branchLoopF B r1 skip child fs u s T none B 4000000 P1)))

noncomputable def nodeF1 (B K : ℕ) := leafF B K
noncomputable def nodeF2 (B K skip : ℕ) := nodeStepF B K 1 skip (nodeF1 B K)
noncomputable def nodeF3 (B K skip : ℕ) := nodeStepF B K 2 skip (nodeF2 B K skip)
noncomputable def nodeF4 (B K skip : ℕ) := nodeStepF B K 3 skip (nodeF3 B K skip)
noncomputable def nodeF5 (B K skip : ℕ) := nodeStepF B K 4 skip (nodeF4 B K skip)

noncomputable def rangeStepF (B K r1 skip : ℕ)
    (child : Coordinates → ℕ → ℕ → ℕ → Option CoverCtx → Bool)
    (fs : Coordinates) (u s q0 stop : ℕ) : Bool :=
  fc (Nat.mul 2 u) fun u2 =>
  Nat.ble (Nat.succ s) u2 && (Nat.beq (Nat.mod q0 2) 1 && (Nat.ble 2 q0 &&
    (fc (Nat.sub s u) fun T =>
     fc (thrF u2 s) fun t =>
     fc (bif Nat.ble q0 t then t else q0) fun P1 =>
      match mkCoverF K fs u s with
      | some c => branchLoopF B r1 skip child fs u s T (some c) stop 4000000 P1
      | none => branchLoopF B r1 skip child fs u s T none stop 4000000 P1)))

noncomputable def rangeF (B K skip r : ℕ) (fs : Coordinates) (q0 stop : ℕ) : Bool :=
  fc (number fs) fun u => fc (divisorSum fs) fun s =>
    match r with
    | 2 => rangeStepF B K 1 skip (nodeF1 B K) fs u s q0 stop
    | 3 => rangeStepF B K 2 skip (nodeF2 B K skip) fs u s q0 stop
    | 4 => rangeStepF B K 3 skip (nodeF3 B K skip) fs u s q0 stop
    | 5 => rangeStepF B K 4 skip (nodeF4 B K skip) fs u s q0 stop
    | 6 => rangeStepF B K 5 skip (nodeF5 B K skip) fs u s q0 stop
    | _ => false

noncomputable def blocksF (B K lg : ℕ) (l : List (ℕ × Coordinates × ℕ × ℕ)) : Bool :=
  fc (sieveMask lg) fun skip =>
    List.rec (motive := fun _ => Bool) true
      (fun b _ ih => rangeF B K skip b.1 b.2.1 b.2.2.1 b.2.2.2 && ih) l

def BlocksClosed (B : ℕ) : List (ℕ × Coordinates × ℕ × ℕ) → Prop
  | [] => True
  | b :: l => RangeClosed B b.2.1 b.2.2.1 b.2.2.2 b.1 ∧ BlocksClosed B l

theorem fc_eq {α : Type} (v : ℕ) (k : ℕ → α) : fc v k = k v := by
  cases v <;> rfl

theorem fcList_eq {α : Type} (l : List ℕ) (k : List ℕ → α) : fcList l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih =>
    show fc x (fun x1 => fcList xs fun r => k (x1 :: r)) = k (x :: xs)
    rw [fc_eq]
    exact ih (fun r => k (x :: r))

theorem tb_eq (m x : ℕ) : tb m x = m.testBit x := by
  unfold tb
  show Nat.beq ((m >>> x) &&& 1) 1 = (1 &&& (m >>> x) != 0)
  rw [Nat.and_one_is_mod, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (m >>> x) with h | h <;> simp [h] <;> rfl

theorem nsMask_testBit_of_mem {NS : List ℕ} {x : ℕ} (h : x ∈ NS) :
    (nsMask NS).testBit x = true := by
  induction NS with
  | nil => simp at h
  | cons y ys ih =>
    simp only [nsMask, Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft,
      Nat.testBit_two_pow, decide_eq_true_eq]
    rcases List.mem_cons.mp h with h1 | h1
    · exact Or.inl h1.symm
    · exact Or.inr (ih h1)

theorem lt_succ_log2_of_testBit {m x : ℕ} (h : m.testBit x = true) :
    x < Nat.succ (Nat.log2 m) := by
  have h1 := Nat.ge_two_pow_of_testBit h
  have hpos : 0 < 2 ^ x := by positivity
  have hm : m ≠ 0 := by omega
  have h2 := (Nat.le_log2 hm).mpr h1
  show x < Nat.log2 m + 1
  omega

theorem fx1_holesF_succ (B u d P M bd n x qx : ℕ) :
    holesF B u d P M bd (n + 1) x qx =
      (bif Nat.ble bd x then true
       else bif (tb M x && (Nat.ble P qx && Nat.ble (Nat.succ (Nat.mul u qx)) B)) then false
       else holesF B u d P M bd n (Nat.add x d) (Nat.sub qx 1)) := by
  have h : holesF B u d P M bd (n + 1) x qx =
      (bif Nat.ble bd x then true
       else bif (tb M x && (Nat.ble P qx && Nat.ble (Nat.succ (Nat.mul u qx)) B)) then false
       else fc (Nat.add x d) fun x1 => fc (Nat.sub qx 1) fun q1 =>
         holesF B u d P M bd n x1 q1) := rfl
  rw [h]
  simp only [fc_eq]

theorem fx1_holes_loop (B u d P M bd : ℕ) : ∀ (fuel x qx : ℕ),
    holesF B u d P M bd fuel x qx = true → ∀ j : ℕ, x + j * d < bd →
    M.testBit (x + j * d) = true → P ≤ qx - j → u * (qx - j) < B → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro x qx h
    change false = true at h
    exact Bool.noConfusion h
  | succ n ih =>
    intro x qx h j hj hbit hP hB
    rw [fx1_holesF_succ] at h
    have hnb : Nat.ble bd x = false := by
      cases hb : Nat.ble bd x
      · rfl
      · have := Nat.le_of_ble_eq_true hb
        omega
    rw [hnb, cond_false] at h
    cases hc : (tb M x && (Nat.ble P qx && Nat.ble (Nat.succ (Nat.mul u qx)) B))
    · rw [hc, cond_false] at h
      rcases j with _ | j
      · exfalso
        simp only [Nat.zero_mul, Nat.add_zero, Nat.sub_zero] at hbit hP hB
        have hall : (tb M x && (Nat.ble P qx && Nat.ble (Nat.succ (Nat.mul u qx)) B)) = true := by
          simp only [Bool.and_eq_true]
          exact ⟨(tb_eq M x).trans hbit, Nat.ble_eq_true_of_le hP, Nat.ble_eq_true_of_le hB⟩
        rw [hc] at hall
        exact Bool.noConfusion hall
      · have e1 : x + d + j * d = x + (j + 1) * d := by ring
        have e2 : qx - 1 - j = qx - (j + 1) := by omega
        refine ih (x + d) (qx - 1) h j ?_ ?_ ?_ ?_
        · rw [e1]; exact hj
        · rw [e1]; exact hbit
        · rw [e2]; exact hP
        · rw [e2]; exact hB
    · rw [hc, cond_true] at h
      exact Bool.noConfusion h

theorem fx1_holesOk {B u s P M bound d k rho : ℕ} {NS : List ℕ}
    (hd0 : 0 < d) (hd : 2 * u - s = d) (hrho : rho < d) (hsk : d * k + rho = s)
    (hNS : ∀ x ∈ NS, x < bound ∧ M.testBit x = true)
    (hH : holesF B u d P M bound (bound + 1) rho k = true) :
    x1HolesOk B u s P NS = true := by
  unfold x1HolesOk
  rw [hd]
  simp only [List.all_eq_true]
  intro y hy
  cases hh : (decide (y ≤ s) && decide (d ∣ s - y) && decide (P ≤ (s - y) / d) &&
      decide (u * ((s - y) / d) < B))
  · rfl
  · exfalso
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    obtain ⟨⟨⟨ha, hb⟩, hc⟩, he⟩ := hh
    obtain ⟨m0, hm0⟩ := hb
    have hm : (s - y) / d = m0 := by
      rw [hm0]
      exact Nat.mul_div_cancel_left m0 hd0
    rw [hm] at hc he
    have hmk : m0 ≤ k := by
      by_contra hlt
      have hge : k + 1 ≤ m0 := by omega
      have h3 := Nat.mul_le_mul_left d hge
      rw [Nat.mul_add, Nat.mul_one] at h3
      omega
    obtain ⟨t, ht⟩ : ∃ t, k = m0 + t := ⟨k - m0, by omega⟩
    have hy' : y = rho + t * d := by
      have e1 : d * k = d * m0 + d * t := by rw [ht, Nat.mul_add]
      have e2 : d * t = t * d := Nat.mul_comm d t
      omega
    obtain ⟨hylt, hbit⟩ := hNS y hy
    have hkt : k - t = m0 := by omega
    refine fx1_holes_loop B u d P M bound (bound + 1) rho k hH t ?_ ?_ ?_ ?_
    · rw [← hy']; exact hylt
    · rw [← hy']; exact hbit
    · rw [hkt]; exact hc
    · rw [hkt]; exact he

theorem fx1_zoneF_succ (B u s qz M bound n pw sig : ℕ) :
    zoneF B u s qz M bound (n + 1) pw sig =
      (bif Nat.ble B (Nat.mul u pw) then true
       else bif (Nat.ble (Nat.succ (Nat.sub (Nat.mul s sig) (Nat.mul 2 (Nat.mul u pw)))) bound
          && tb M (Nat.sub (Nat.mul s sig) (Nat.mul 2 (Nat.mul u pw)))) then false
       else zoneF B u s qz M bound n (Nat.mul pw qz) (Nat.add sig (Nat.mul pw qz))) := by
  have h : zoneF B u s qz M bound (n + 1) pw sig =
      (fc (Nat.mul u pw) fun nn =>
        bif Nat.ble B nn then true
        else fc (Nat.sub (Nat.mul s sig) (Nat.mul 2 nn)) fun e =>
          bif (Nat.ble (Nat.succ e) bound && tb M e) then false
          else fc (Nat.mul pw qz) fun pw1 => fc (Nat.add sig pw1) fun sig1 =>
            zoneF B u s qz M bound n pw1 sig1) := rfl
  rw [h]
  simp only [fc_eq]

theorem fx1_zone {B u s qz M bound : ℕ} {NS : List ℕ}
    (hNS : ∀ x ∈ NS, x < bound ∧ M.testBit x = true) :
    ∀ (fuel b : ℕ), zoneF B u s qz M bound fuel (qz ^ b) (powerSum qz b) = true →
      zoneLoopOk B u s qz NS fuel b = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro b h
    change false = true at h
    exact Bool.noConfusion h
  | succ n ih =>
    intro b h
    rw [fx1_zoneF_succ] at h
    simp only [zoneLoopOk]
    by_cases hB : B ≤ u * qz ^ b
    · rw [if_pos hB]
    · rw [if_neg hB]
      have hnb : Nat.ble B (Nat.mul u (qz ^ b)) = false := by
        cases hb : Nat.ble B (Nat.mul u (qz ^ b))
        · rfl
        · exact absurd (Nat.le_of_ble_eq_true hb) hB
      rw [hnb, cond_false] at h
      cases hc : (Nat.ble (Nat.succ (Nat.sub (Nat.mul s (powerSum qz b))
          (Nat.mul 2 (Nat.mul u (qz ^ b))))) bound
          && tb M (Nat.sub (Nat.mul s (powerSum qz b)) (Nat.mul 2 (Nat.mul u (qz ^ b)))))
      · rw [hc, cond_false] at h
        have h2 : zoneLoopOk B u s qz NS n (b + 1) = true := by
          apply ih (b + 1)
          have e1 : qz ^ (b + 1) = qz ^ b * qz := pow_succ qz b
          have e2 : powerSum qz (b + 1) = powerSum qz b + qz ^ b * qz := by
            rw [← e1]
            first | rfl | simp [powerSum]
          rw [e1, e2]
          exact h
        have hn : ¬ (s * powerSum qz b - 2 * (u * qz ^ b)) ∈ NS := by
          intro hm
          obtain ⟨hlt, hbit⟩ := hNS _ hm
          have hall : (Nat.ble (Nat.succ (Nat.sub (Nat.mul s (powerSum qz b))
              (Nat.mul 2 (Nat.mul u (qz ^ b))))) bound
              && tb M (Nat.sub (Nat.mul s (powerSum qz b))
                (Nat.mul 2 (Nat.mul u (qz ^ b))))) = true := by
            simp only [Bool.and_eq_true]
            exact ⟨Nat.ble_eq_true_of_le hlt, (tb_eq M _).trans hbit⟩
          rw [hc] at hall
          exact Bool.noConfusion hall
        simp [hn, h2]
      · rw [hc, cond_true] at h
        exact Bool.noConfusion h

theorem fx1_cond_min (a b : ℕ) : (bif Nat.ble a b then a else b) = min a b := by
  by_cases h : a ≤ b
  · rw [Nat.ble_eq_true_of_le h, cond_true, min_eq_left h]
  · have hb : Nat.ble a b = false := by
      cases hb : Nat.ble a b
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hb) h
    rw [hb, cond_false, min_eq_right (by omega)]

theorem fx1_powerSum_two (q : ℕ) : powerSum q 2 = q + q * q + 1 := by
  simp [powerSum]
  try ring

theorem fx1_x1M_unfold (B u s P C G M bound d k rho : ℕ) (hd : d = 2 * u - s) (hk : k = s / d)
    (hrho : rho = s - k * d) :
    x1M B u s P C G M bound =
      (bif Nat.ble (2 * u) s then false else
        (Nat.ble ((bif Nat.ble ((2 * u - 1) / d) ((B - 1) / u) then (2 * u - 1) / d
            else (B - 1) / u) * G + 2 * C) (s - u + 1) &&
        (Nat.ble (u + 2 * C) ((P + 1) * (s - u) + 1) &&
        (holesF B u d P M bound (bound + 1) rho k &&
        (Nat.beq rho 0 || (Nat.ble (k + 2) P ||
          zoneF B u s (k + 1) M bound 80 ((k + 1) * (k + 1))
            ((k + 1) + (k + 1) * (k + 1) + 1))))))) := by
  subst hd
  subst hk
  subst hrho
  unfold x1M
  simp only [fc_eq]
  rfl

theorem x1M_imp {B u s P C G M bound : ℕ} {NS : List ℕ}
    (hNS : ∀ x ∈ NS, x < bound ∧ M.testBit x = true)
    (h : x1M B u s P C G M bound = true) : x1Ok B u s P C G NS = true := by
  obtain ⟨d, hd⟩ : ∃ d, d = 2 * u - s := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = s / d := ⟨_, rfl⟩
  obtain ⟨rho, hrho⟩ : ∃ rho, rho = s - k * d := ⟨_, rfl⟩
  rw [fx1_x1M_unfold B u s P C G M bound d k rho hd hk hrho] at h
  by_cases hs : 2 * u ≤ s
  · rw [Nat.ble_eq_true_of_le hs, cond_true] at h
    exact Bool.noConfusion h
  · have hs' : Nat.ble (2 * u) s = false := by
      cases hb : Nat.ble (2 * u) s
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hb) hs
    rw [hs', cond_false] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨hA, hB, hH, hD⟩ := h
    have hd0 : 0 < d := by omega
    have h1 : d * k + s % d = s := by
      rw [hk]
      exact Nat.div_add_mod s d
    have hr : rho = s % d := by
      have := Nat.mul_comm d k
      omega
    have hrd : rho < d := by
      rw [hr]
      exact Nat.mod_lt s hd0
    have hsk : d * k + rho = s := by omega
    have hHo := fx1_holesOk hd0 hd.symm hrd hsk hNS hH
    have hA' : min ((2 * u - 1) / d) ((B - 1) / u) * G + 2 * C ≤ s - u + 1 := by
      rw [← fx1_cond_min]
      exact Nat.le_of_ble_eq_true hA
    have hB' : u + 2 * C ≤ (P + 1) * (s - u) + 1 := Nat.le_of_ble_eq_true hB
    unfold x1Ok
    rw [← hd, ← hk]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨by omega, hA'⟩, hB'⟩, hHo⟩, ?_⟩
    rcases hD with h0 | h2 | h3
    · left
      left
      have h00 : rho = 0 := Nat.eq_of_beq_eq_true h0
      exact Nat.dvd_of_mod_eq_zero (by omega)
    · left
      right
      have := Nat.le_of_ble_eq_true h2
      omega
    · right
      have e1 : (k + 1) ^ 2 = (k + 1) * (k + 1) := Nat.pow_two _
      have hz : zoneLoopOk B u s (k + 1) NS 80 2 = true :=
        fx1_zone hNS 80 2 (by rw [e1, fx1_powerSum_two]; exact h3)
      exact hz

theorem x1F_imp {B u s P C G : ℕ} {NS : List ℕ} (h : x1F B u s P C G NS = true) :
    x1Ok B u s P C G NS = true := by
  simp only [x1F, fc_eq] at h
  exact x1M_imp (M := nsMask NS) (bound := Nat.succ (Nat.log2 (nsMask NS)))
    (fun x hx => ⟨lt_succ_log2_of_testBit (nsMask_testBit_of_mem hx),
      nsMask_testBit_of_mem hx⟩) h

theorem fxs_ble (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff]
  simp

theorem fxs_scan1 (g : ℕ) : ∀ (NS : List ℕ),
    List.rec (motive := fun _ => Bool) true
      (fun x _ ih => bif Nat.beq (Nat.mod x g) 0 then false else ih) NS = true ↔
    ∀ x ∈ NS, x % g ≠ 0 := by
  intro NS
  induction NS with
  | nil => exact ⟨fun _ x hx => by simp at hx, fun _ => rfl⟩
  | cons y t ih =>
    show (bif Nat.beq (Nat.mod y g) 0 then false else _) = true ↔ _
    by_cases hy : y % g = 0
    · have hb : Nat.beq (Nat.mod y g) 0 = true := by
        rw [Nat.beq_eq]; exact hy
      rw [hb]
      simp only [cond_true, Bool.false_eq_true, false_iff]
      intro hall
      exact hall y (by simp) hy
    · have hb : Nat.beq (Nat.mod y g) 0 = false :=
        Bool.eq_false_iff.2 (fun h => hy (by rw [Nat.beq_eq] at h; exact h))
      rw [hb]
      simp only [cond_false]
      refine ih.trans ?_
      constructor
      · intro h x hx
        rcases List.mem_cons.1 hx with hxy | hxt
        · rw [hxy]; exact hy
        · exact h x hxt
      · intro h x hx
        exact h x (List.mem_cons_of_mem _ hx)

theorem fxs_scan2 (B u g A inv : ℕ) : ∀ (NS : List ℕ),
    List.rec (motive := fun _ => Bool) true
      (fun x _ ih => bif Nat.beq (Nat.mod x g) 0 then
        (Nat.ble B (Nat.mul u (Nat.mod (Nat.mul (Nat.sub A (Nat.mod (Nat.div x g) A)) inv) A))
          && ih) else ih) NS = true →
    ∀ x ∈ NS, x % g = 0 → B ≤ u * (((A - (x / g) % A) * inv) % A) := by
  intro NS
  induction NS with
  | nil => intro _ x hx; simp at hx
  | cons y t ih =>
    intro h x hx hxg
    change (bif Nat.beq (Nat.mod y g) 0 then
      (Nat.ble B (Nat.mul u (Nat.mod (Nat.mul (Nat.sub A (Nat.mod (Nat.div y g) A)) inv) A))
        && _) else _) = true at h
    rcases List.mem_cons.1 hx with hxy | hxt
    · rw [hxy] at hxg ⊢
      have hb : Nat.beq (Nat.mod y g) 0 = true := by
        rw [Nat.beq_eq]; exact hxg
      rw [hb] at h
      simp only [cond_true, Bool.and_eq_true, Nat.ble_eq] at h
      exact h.1
    · by_cases hy : y % g = 0
      · have hb : Nat.beq (Nat.mod y g) 0 = true := by
          rw [Nat.beq_eq]; exact hy
        rw [hb] at h
        simp only [cond_true, Bool.and_eq_true, Nat.ble_eq] at h
        exact ih h.2 x hxt hxg
      · have hb : Nat.beq (Nat.mod y g) 0 = false :=
          Bool.eq_false_iff.2 (fun h => hy (by rw [Nat.beq_eq] at h; exact h))
        rw [hb] at h
        simp only [cond_false] at h
        exact ih h x hxt hxg

theorem fxs_core (B u g A D inv : ℕ) (NS : List ℕ)
    (h : (bif List.rec (motive := fun _ => Bool) true
        (fun x _ ih => bif Nat.beq (Nat.mod x g) 0 then false else ih) NS then true
      else Nat.beq (Nat.mod (Nat.mul D inv) A) (Nat.mod 1 A) &&
        List.rec (motive := fun _ => Bool) true
          (fun x _ ih => bif Nat.beq (Nat.mod x g) 0 then
            (Nat.ble B (Nat.mul u
              (Nat.mod (Nat.mul (Nat.sub A (Nat.mod (Nat.div x g) A)) inv) A)) && ih)
            else ih) NS) = true) :
    (∀ x ∈ NS, x % g ≠ 0) ∨
      ((D * inv) % A = 1 % A ∧
        ∀ x ∈ NS, x % g = 0 → B ≤ u * (((A - (x / g) % A) * inv) % A)) := by
  have key : ∀ (a b : Bool), (bif a then true else b) = true → a = true ∨ b = true := by
    decide
  rcases key _ _ h with h1 | h2
  · left
    exact (fxs_scan1 g NS).1 h1
  · right
    simp only [Bool.and_eq_true] at h2
    obtain ⟨h3, h4⟩ := h2
    exact ⟨Nat.eq_of_beq_eq_true h3, fxs_scan2 B u g A inv NS h4⟩

theorem fxs_holes (B u s : ℕ) (NS : List ℕ) (h : xsHolesF B u s NS = true) :
    (∀ x ∈ NS, ¬ Nat.gcd (2 * u) s ∣ x) ∨
    ∃ inv : ℕ, (2 * u / Nat.gcd (2 * u) s * inv) % (s / Nat.gcd (2 * u) s)
        = 1 % (s / Nat.gcd (2 * u) s) ∧
      ∀ x ∈ NS, Nat.gcd (2 * u) s ∣ x →
        B ≤ u * (((s / Nat.gcd (2 * u) s - (x / Nat.gcd (2 * u) s) % (s / Nat.gcd (2 * u) s))
          * inv) % (s / Nat.gcd (2 * u) s)) := by
  unfold xsHolesF at h
  simp only [fc_eq] at h
  rcases fxs_core B u _ _ _ _ NS h with h1 | ⟨h2, h3⟩
  · left
    intro x hx hd
    exact h1 x hx (Nat.mod_eq_zero_of_dvd hd)
  · right
    exact ⟨_, h2, fun x hx hd => h3 x hx (Nat.mod_eq_zero_of_dvd hd)⟩

theorem sizeLiftF_eq (B C G : ℕ) : ∀ (r base Tl P : ℕ),
    sizeLiftF B (2 * C) G r base Tl P = sizeLiftOk B C G base Tl P r := by
  intro r
  induction r with
  | zero => intro base Tl P; rfl
  | succ n ih =>
    intro base Tl P
    show (Nat.ble B (Nat.mul base
          (Nat.pow (Nat.succ (Nat.div (Nat.sub (Nat.succ Tl) (2 * C)) G)) (Nat.succ n))) &&
        (fc (Nat.mul base P) fun b1 => fc (Nat.mul Tl P) fun t1 => fc (Nat.add P 2) fun p1 =>
          sizeLiftF B (2 * C) G n b1 t1 p1)) = sizeLiftOk B C G base Tl P (n + 1)
    simp only [fc_eq, ih, fxs_ble, sizeLiftOk] <;> rfl

theorem fxs_xsF_unfold (B u s P r C G : ℕ) (NS : List ℕ) :
    xsF B u s P r C G NS = (decide (u + 2 * C ≤ (P + 1) * (s - u) + 1) &&
      (sizeLiftOk B C G u (s - u) P r && xsHolesF B u s NS)) := by
  unfold xsF
  simp only [fc_eq]
  change (Nat.ble (u + 2 * C) ((P + 1) * (s - u) + 1) &&
    (sizeLiftF B (2 * C) G r u (s - u) P && xsHolesF B u s NS)) = _
  rw [sizeLiftF_eq, fxs_ble]

theorem xsF_sound {B u s P C G : ℕ} {NS : List ℕ} {ys : Coordinates}
    (hs : ∑ d ∈ u.divisors, d = s) (hinv : CoverInv u C G NS)
    (hok : xsF B u s P ys.length C G NS = true)
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hcop : u.Coprime (number ys))
    (hlt : u * number ys < B) (hA : (u * number ys).Abundant) :
    (u * number ys).Pseudoperfect := by
  have hu : 0 < u := lt_of_lt_of_le hinv.1 hinv.2.2.1
  have hT : ∑ d ∈ u.properDivisors, d = s - u := by
    have := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
    omega
  have hspos : 0 < s := by
    have := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
    omega
  rw [fxs_xsF_unfold] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hA2, hlift, hholes⟩ := hok
  rw [← hT] at hA2 hlift
  have hc := fxs_holes B u s NS hholes
  have hinvn := coverInv_tail_of_sizeLiftOk hinv hv htail hcop hlt hA2 hlift
  apply pseudoperfect_of_coverInv hinvn hA
  intro hE
  have hsig : ∑ d ∈ (u * number ys).divisors, d
      = s * ∑ d ∈ (number ys).divisors, d := by
    rw [Nat.Coprime.sum_divisors_mul hcop, hs]
  rw [hsig] at hE
  have hlt2 : 2 * (u * number ys) < s * ∑ d ∈ (number ys).divisors, d := by
    have h1 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * number ys)
    unfold Nat.Abundant at hA
    rw [hsig] at h1
    omega
  generalize hw : number ys = w at *
  generalize hsw : ∑ d ∈ w.divisors, d = sw at *
  generalize hEd : s * sw - 2 * (u * w) = E at *
  have heq : s * sw = 2 * u * w + E := by
    rw [mul_assoc, ← hEd]
    exact (Nat.add_sub_of_le hlt2.le).symm
  have hg1 : Nat.gcd (2 * u) s ∣ 2 * u * w :=
    Dvd.dvd.mul_right (Nat.gcd_dvd_left _ _) w
  have hg2 : Nat.gcd (2 * u) s ∣ s * sw :=
    Dvd.dvd.mul_right (Nat.gcd_dvd_right _ _) sw
  rw [heq] at hg2
  have hgE : Nat.gcd (2 * u) s ∣ E := (Nat.dvd_add_right hg1).mp hg2
  have hgpos : 0 < Nat.gcd (2 * u) s := Nat.gcd_pos_of_pos_right _ hspos
  rcases hc with h | ⟨inv, hinvc, hall⟩
  · exact absurd hgE (h E hE)
  · have hB := hall E hE hgE
    have hsA : s = Nat.gcd (2 * u) s * (s / Nat.gcd (2 * u) s) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
    have hDA : 2 * u = Nat.gcd (2 * u) s * (2 * u / Nat.gcd (2 * u) s) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    have heq' : s * sw = 2 * u * w + Nat.gcd (2 * u) s * (E / Nat.gcd (2 * u) s) := by
      rw [Nat.mul_div_cancel' hgE]
      exact heq
    have := hole_excluded_of_inverse hgpos hsA hDA hinvc heq' hB
    omega

theorem blocksClosed_head {B r : ℕ} {fs : Coordinates} {q0 stop : ℕ}
    {l : List (ℕ × Coordinates × ℕ × ℕ)} (h : BlocksClosed B ((r, fs, q0, stop) :: l)) :
    RangeClosed B fs q0 stop r := by
  unfold BlocksClosed at h
  exact h.1

theorem blocksClosed_tail {B : ℕ} {b : ℕ × Coordinates × ℕ × ℕ}
    {l : List (ℕ × Coordinates × ℕ × ℕ)} (h : BlocksClosed B (b :: l)) :
    BlocksClosed B l := by
  unfold BlocksClosed at h
  exact h.2

theorem nodeClosed_exp_cons {B : ℕ} {fs : Coordinates} {q E P r : ℕ}
    (h0 : NodeClosed B (fs ++ [(q, E)]) P r)
    (h : ∀ e, E + 1 ≤ e → NodeClosed B (fs ++ [(q, e)]) P r) :
    ∀ e, E ≤ e → NodeClosed B (fs ++ [(q, e)]) P r :=
  forall_ge_cons (Q := fun e => NodeClosed B (fs ++ [(q, e)]) P r) h0 h

theorem rangeClosed_exp_cons {B : ℕ} {fs : Coordinates} {p E P stop r : ℕ}
    (h0 : RangeClosed B (fs ++ [(p, E)]) P stop r)
    (h : ∀ e, E + 1 ≤ e → RangeClosed B (fs ++ [(p, e)]) P stop r) :
    ∀ e, E ≤ e → RangeClosed B (fs ++ [(p, e)]) P stop r :=
  forall_ge_cons (Q := fun e => RangeClosed B (fs ++ [(p, e)]) P stop r) h0 h

theorem nodeClosed_of_block {B : ℕ} {fs : Coordinates} {P r : ℕ}
    (h : RangeClosed B fs P B (r + 1)) : NodeClosed B fs P (r + 1) :=
  nodeClosed_of_rangeClosed (Nat.succ_pos _) h

theorem fcover_ble_iff (a b : ℕ) : Nat.ble a b = true ↔ a ≤ b :=
  ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

theorem fcover_beq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => by rw [h]; exact Nat.beq_refl _⟩

theorem andB_eq (x y : Bool) : andB x y = (x && y) := by
  cases x <;> rfl

theorem subsetBitsF_eq (l : List ℕ) : subsetBitsF l = subsetBits l := by
  induction l with
  | nil => rfl
  | cons w ws ih =>
    show Nat.lor (subsetBitsF ws) (Nat.shiftLeft (subsetBitsF ws) w) = bitsStep (subsetBits ws) w
    rw [ih]
    rfl

theorem fcover_divChain_nil (u : ℕ) (fin : ℕ → Bool) (lo : ℕ) :
    divChainF u fin [] lo = fin lo :=
  rfl

theorem fcover_divChain_cons (u : ℕ) (fin : ℕ → Bool) (d lo : ℕ) (l : List ℕ) :
    divChainF u fin (d :: l) lo =
      andB (Nat.ble lo d) (andB (Nat.beq (Nat.mod u d) 0)
        (andB (Nat.ble (Nat.succ d) u) (divChainF u fin l (Nat.succ d)))) :=
  rfl

theorem divChainF_append (u : ℕ) (fin : ℕ → Bool) : ∀ (l1 l2 : List ℕ) (lo : ℕ),
    divChainF u (divChainF u fin l2) l1 lo = divChainF u fin (l1 ++ l2) lo := by
  intro l1
  induction l1 with
  | nil => intro l2 lo; rfl
  | cons d l1 ih =>
    intro l2 lo
    have e : (d :: l1) ++ l2 = d :: (l1 ++ l2) := rfl
    rw [e, fcover_divChain_cons, fcover_divChain_cons, ih]

theorem divChainF_spec {u : ℕ} : ∀ (l : List ℕ) (lo : ℕ),
    divChainF u (fun _ => true) l lo = true →
    tightlySorted l = true ∧ ∀ d ∈ l, lo ≤ d ∧ d ∣ u ∧ d < u := by
  intro l
  induction l with
  | nil =>
    intro lo _
    exact ⟨rfl, fun d hd => by simp at hd⟩
  | cons d l ih =>
    intro lo h
    rw [fcover_divChain_cons] at h
    simp only [andB_eq, Bool.and_eq_true, fcover_ble_iff, fcover_beq_iff] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨hts, hall⟩ := ih (Nat.succ d) h4
    refine ⟨?_, ?_⟩
    · cases l with
      | nil => rfl
      | cons e t =>
        have he := (hall e (by simp)).1
        simp only [tightlySorted, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by omega, hts⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨h1, Nat.dvd_of_mod_eq_zero h2, by omega⟩
      · have := hall x hx
        exact ⟨by omega, this.2⟩

theorem fcover_grow_cons (C T w b : ℕ) (l : List ℕ) :
    growChainF C T (w :: l) b =
      andB (Nat.ble (Nat.add C w) (Nat.succ b)) (growChainF C T l (Nat.add b w)) :=
  rfl

theorem fcover_grow_nil (C T hi : ℕ) :
    growChainF C T [] hi =
      andB (Nat.ble C hi) (andB (Nat.ble hi T) (Nat.ble (Nat.div T 2) hi)) :=
  rfl

theorem fcover_grow : ∀ (C T : ℕ) (l : List ℕ) (b : ℕ), growChainF C T l b = true →
    growIntervalOk C b l = true ∧ C ≤ b + l.sum ∧ b + l.sum ≤ T ∧ T / 2 ≤ b + l.sum := by
  intro C T l
  induction l with
  | nil =>
    intro b h
    rw [fcover_grow_nil] at h
    simp only [andB_eq, Bool.and_eq_true, fcover_ble_iff] at h
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨rfl, by simpa using h1, by simpa using h2,
      by simp only [List.sum_nil, Nat.add_zero]; exact h3⟩
  | cons w l ih =>
    intro b h
    rw [fcover_grow_cons] at h
    simp only [andB_eq, Bool.and_eq_true, fcover_ble_iff] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨g1, g2, g3, g4⟩ := ih (b + w) h2
    have hs : (w :: l).sum = w + l.sum := List.sum_cons
    have hg : growIntervalOk C b (w :: l) = (decide (C + w ≤ b + 1) && growIntervalOk C (b + w) l) :=
      rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hg, g1]; simpa using h1
    · rw [hs]; omega
    · rw [hs]; omega
    · rw [hs]; omega

theorem coverOkF_imp {u T : ℕ} {seed growth : List ℕ} {C hi G : ℕ} {NS : List ℕ}
    (h : coverOkF u T seed growth C hi G NS = true) :
    coverCtxOk3 u T ⟨seed, growth, C, hi⟩ G NS = true := by
  unfold coverOkF at h
  simp only [andB_eq, fc_eq, subsetBitsF_eq, Bool.and_eq_true, fcover_ble_iff,
    fcover_beq_iff] at h
  obtain ⟨hd, hbit, hg, h1, h2, h3, h4, hdense, hns⟩ := h
  rw [divChainF_append] at hd
  obtain ⟨hts, hall⟩ := divChainF_spec _ _ hd
  obtain ⟨g1, g2, g3, g4⟩ := fcover_grow C T growth hi hg
  have hdl : divisorListOk u (seed ++ growth) = true := by
    simp only [divisorListOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨hts, fun d hd => ⟨(hall d hd).2.1, (hall d hd).2.2⟩⟩
  have hbi : bitIntervalOk seed C hi = true := by
    simp only [bitIntervalOk, decide_eq_true_eq]
    exact hbit
  simp only [coverCtxOk3, CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨hdl, hbi⟩, g1⟩, ⟨g2, g3, g4⟩⟩, ⟨h1, h2, h3, h4⟩⟩, hdense⟩, hns⟩

theorem fcover_splitK_spec {α : Type} (u : ℕ) (l : List ℕ) :
    ∀ (room : ℕ) (k : List ℕ → List ℕ → α), ∃ sd rest, splitK u l room k = k sd rest := by
  induction l with
  | nil => intro room k; exact ⟨[], [], rfl⟩
  | cons d t ih =>
    intro room k
    have e : splitK u (d :: t) room k =
        Bool.rec (motive := fun _ => α) (k [] (d :: t))
          (splitK u t (Nat.sub room d) fun sd rest => k (d :: sd) rest)
          (andB (Nat.ble d room) (Nat.ble (Nat.succ d) u)) := rfl
    rw [e]
    cases hc : andB (Nat.ble d room) (Nat.ble (Nat.succ d) u)
    · exact ⟨[], d :: t, rfl⟩
    · obtain ⟨sd, rest, h⟩ := ih (Nat.sub room d) (fun sd rest => k (d :: sd) rest)
      exact ⟨d :: sd, rest, h⟩

theorem fcover_coverBuild_spec {α : Type} (K : ℕ) (fs : Coordinates) (u T : ℕ)
    (k : List ℕ → List ℕ → ℕ → ℕ → ℕ → List ℕ → α) :
    ∃ seed growth C hi G NS, coverBuildF K fs u T k = k seed growth C hi G NS := by
  unfold coverBuildF
  obtain ⟨sd, rest, h⟩ := fcover_splitK_spec u (sortedDivsF fs) K
    (fun seed rest =>
      fc (sumF seed) fun W =>
      fc (subsetBitsF seed) fun bits =>
      fc (lowOfF bits W) fun C =>
      fc (Nat.sub W C) fun hi =>
      k seed (growAscF u C (Nat.div T 2) rest hi) C hi (findGF bits C 64 1 bits)
        (nsScanF (Nat.xor (Nat.sub (Nat.pow 2 C) 1) (Nat.land (Nat.sub (Nat.pow 2 C) 1) bits))
          C []))
  rw [h]
  simp only [fc_eq]
  exact ⟨_, _, _, _, _, _, rfl⟩

theorem mkCoverF_sound {K : ℕ} {fs : Coordinates} {u s : ℕ} {c : CoverCtx}
    (hv : PrimeCoordinates fs) (hu : number fs = u) (hs : divisorSum fs = s)
    (h : mkCoverF K fs u s = some c) : CoverInv u c.C c.G c.NS := by
  unfold mkCoverF at h
  rw [fc_eq] at h
  obtain ⟨seed, growth, C, hi, G, NS, hb⟩ := fcover_coverBuild_spec K fs u (s - u)
    (fun (seed growth : List ℕ) (C hi G : ℕ) (NS : List ℕ) =>
      bif coverOkF u (s - u) seed growth C hi G NS then
        fc G fun G1 => fcList NS fun NS1 => (some ⟨C, G1, NS1⟩ : Option CoverCtx)
      else none)
  have h' : coverBuildF K fs u (s - u)
      (fun (seed growth : List ℕ) (C hi G : ℕ) (NS : List ℕ) =>
        bif coverOkF u (s - u) seed growth C hi G NS then
          fc G fun G1 => fcList NS fun NS1 => (some ⟨C, G1, NS1⟩ : Option CoverCtx)
        else none) = some c := h
  rw [hb] at h'
  cases hc : coverOkF u (s - u) seed growth C hi G NS
  · rw [hc] at h'
    simp only [cond_false] at h'
    cases h'
  · rw [hc] at h'
    simp only [cond_true, fc_eq, fcList_eq] at h'
    have hc' := Option.some.inj h'
    subst hc'
    exact coverInv_of_coverCtxOk3 hv hu (by rw [hs]) (data := ⟨seed, growth, C, hi⟩)
      (coverOkF_imp hc)

theorem fleaf_ble (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff]
  simp only [Nat.ble_eq, decide_eq_true_eq]

@[simp] theorem fleaf_tmin_succ (q r : ℕ) :
    tailMinimum q (r + 1) = q * tailMinimum (q + 2) r := rfl

@[simp] theorem fleaf_tden_succ (q r : ℕ) :
    tailDen q (r + 1) = (q - 1) * tailDen (q + 2) r := rfl

theorem fleaf_tnum_succ (q r : ℕ) :
    tailNum q (r + 1) = q * tailNum (q + 2) r := rfl

theorem tailNum_eq_tailMinimum (p r : ℕ) : tailNum p r = tailMinimum p r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih =>
    rw [fleaf_tnum_succ, fleaf_tmin_succ, ih]

theorem tailsK_eq {α : Type} : ∀ (r p : ℕ) (k : ℕ → ℕ → α),
    tailsK r p k = k (tailMinimum p r) (tailDen p r) := by
  intro r
  induction r with
  | zero => intro p k; rfl
  | succ r ih =>
    intro p k
    have e : tailsK (r + 1) p k = tailsK r (p + 2)
        (fun tm td => fc (p * tm) fun tm1 => fc ((p - 1) * td) fun td1 => k tm1 td1) := rfl
    rw [e, ih]
    simp only [fc_eq, fleaf_tmin_succ, fleaf_tden_succ]

theorem thrF_eq (u s : ℕ) : thrF (2 * u) s = thr u s := Eq.trans rfl rfl

theorem fleaf_ctxLeaf_sound {B u s P : ℕ} {c : CoverCtx} {fs : Coordinates}
    (hu : number fs = u) (hs : divisorSum fs = s) (hP : 1 < P)
    (hinv : PrimeCoordinates fs → CoverInv u c.C c.G c.NS)
    (h : ctxLeafF B u s P c = true) : NodeClosed B fs P 1 := by
  intro ys hfit hlen hv hlt hA hprim
  rcases ys with _ | ⟨⟨q, b⟩, _ | ⟨y2, ys⟩⟩
  · simp at hlen
  · obtain ⟨hPq, hq2, hq, hodd, hb, -⟩ := hfit
    have hfs := primeCoordinates_left hv
    have hqu : ¬ q ∣ u := by rw [← hu]; exact leaf_not_dvd hq hv
    have hnum : number (fs ++ [(q, b)]) = u * number [(q, b)] := by
      rw [number_append, hu]
    have hnum1 : number (fs ++ [(q, b)]) = u * q ^ b := by
      rw [hnum, leaf_number1]
    have hsum : ∑ d ∈ u.divisors, d = s := by
      rw [← hu, ← divisorSum_eq hfs]; exact hs
    simp only [ctxLeafF, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [hnum1] at hlt hA hprim ⊢
      exact x1_sound hsum (hinv hfs) (x1F_imp h) hq hPq hb hqu hlt hA hprim
    · rw [hnum] at hlt hA hprim ⊢
      have hcop : u.Coprime (number [(q, b)]) := by
        rw [leaf_number1]
        exact Nat.Coprime.pow_right b ((Nat.Prime.coprime_iff_not_dvd hq).2 hqu).symm
      have hv1 : PrimeCoordinates [(q, b)] := ⟨by simp [hq], by simp⟩
      exact xsF_sound (ys := [(q, b)]) hsum (hinv hfs) h hv1
        ⟨hPq, hq2, hq, hodd, hb, trivial⟩ hcop hlt hA
  · simp at hlen

theorem leafF_sound (B K : ℕ) : ChildSound B 1 (leafF B K) := by
  intro fs u s P cc hu hs hP hodd hcc h
  have e1 : tailNum P 1 = P := by
    rw [fleaf_tnum_succ]; simp [tailNum]
  have e2 : tailDen P 1 = P - 1 := by
    rw [fleaf_tden_succ]; simp [tailDen]
  unfold leafF at h
  simp only [Bool.or_eq_true, Nat.ble_eq] at h
  rcases h with h | h | h
  · exact nodeClosed_of_nondeficient (by norm_num) (by rw [hu, hs]; exact h)
  · refine nodeClosed_of_upper hP ?_
    rw [hu, hs, e1, e2]
    exact h
  · cases cc with
    | some c =>
      have h' : ctxLeafF B u s P c = true := h
      exact fleaf_ctxLeaf_sound hu hs hP (fun hv => hcc hv) h'
    | none =>
      have h' : (match mkCoverF K fs u s with
          | some c => ctxLeafF B u s P c
          | none => false) = true := h
      rcases hm : mkCoverF K fs u s with _ | c
      · rw [hm] at h'
        simp at h'
      · rw [hm] at h'
        exact fleaf_ctxLeaf_sound hu hs hP (fun hv => mkCoverF_sound hv hu hs hm) h'

theorem expLoopF_eq (B : ℕ) (child : Coordinates → ℕ → ℕ → ℕ → Option CoverCtx → Bool)
    (fs : Coordinates) (s q tm : ℕ) (cc : Option CoverCtx) : ∀ (fuel a u2 s2 : ℕ),
    expLoopF B child fs s q (q + 2) tm cc fuel a u2 s2 =
      expLoop B child fs s q tm cc fuel a u2 s2 := by
  intro fuel
  induction fuel with
  | zero => intro a u2 s2; rfl
  | succ fuel ih =>
    intro a u2 s2
    have e1 : expLoopF B child fs s q (q + 2) tm cc (fuel + 1) a u2 s2 =
        (Nat.ble B (u2 * tm) ||
          (child (fs ++ [(q, a)]) u2 s2 (q + 2) cc &&
            (fc (u2 * q) fun u3 => fc (s2 * q + s) fun s3 =>
              expLoopF B child fs s q (q + 2) tm cc fuel (a + 1) u3 s3))) := rfl
    have e2 : expLoop B child fs s q tm cc (fuel + 1) a u2 s2 =
        (decide (B ≤ u2 * tm) ||
          (child (fs ++ [(q, a)]) u2 s2 (q + 2) cc &&
            force (a + 1) fun a1 => force (u2 * q) fun u3 => force (s2 * q + s) fun s3 =>
              expLoop B child fs s q tm cc fuel a1 u3 s3)) := rfl
    rw [e1, e2]
    simp only [fc_eq, force_eq, ih, fleaf_ble]

theorem takeOkF_eq (B r1 : ℕ) (child : Coordinates → ℕ → ℕ → ℕ → Option CoverCtx → Bool)
    (fs : Coordinates) (u s : ℕ) (cc : Option CoverCtx) (q : ℕ) :
    takeOkF B child fs u s (s - u) cc q (q + 2) (tailMinimum (q + 2) r1) =
      takeOk B r1 child fs u s cc q := by
  cases cc with
  | none =>
    simp only [takeOkF, takeOk, fc_eq, force_eq, expLoopF_eq]
    rfl
  | some c =>
    simp only [takeOkF, takeOk, fc_eq, force_eq, liftOk, fleaf_ble, expLoopF_eq]
    rfl

theorem branchLoopF_eq (B r1 skip : ℕ)
    (child : Coordinates → ℕ → ℕ → ℕ → Option CoverCtx → Bool)
    (fs : Coordinates) (u s : ℕ) (cc : Option CoverCtx) (stop : ℕ) : ∀ (fuel q : ℕ),
    branchLoopF B r1 skip child fs u s (s - u) cc stop fuel q =
      branchLoop B r1 skip child fs u s cc stop fuel q := by
  intro fuel
  induction fuel with
  | zero => intro q; rfl
  | succ fuel ih =>
    intro q
    rw [engine_branchLoop_succ]
    have e1 : branchLoopF B r1 skip child fs u s (s - u) cc stop (fuel + 1) q =
        (Nat.ble stop q ||
          (fc (q + 2) fun q2 =>
            bif tb skip q then branchLoopF B r1 skip child fs u s (s - u) cc stop fuel q2
            else tailsK r1 q2 fun tm td =>
              Nat.ble B (u * (q * tm)) ||
              (Nat.ble (s * (q * tm)) (2 * (u * ((q - 1) * td))) ||
              (takeOkF B child fs u s (s - u) cc q q2 tm &&
                branchLoopF B r1 skip child fs u s (s - u) cc stop fuel q2)))) := rfl
    rw [e1]
    simp only [fc_eq, tailsK_eq, tb_eq, ih, takeOkF_eq, fleaf_ble, tailNum_eq_tailMinimum,
      fleaf_tmin_succ, fleaf_tden_succ, Bool.or_assoc]
    rfl

theorem fengine_ble (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  apply Bool.eq_iff_iff.mpr
  simp

theorem fengine_beq (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  apply Bool.eq_iff_iff.mpr
  simp

theorem fengine_cond_max (P t : ℕ) : cond (decide (P ≤ t)) t P = max P t := by
  by_cases hh : P ≤ t <;> simp [Nat.max_def, hh]

theorem fengine_branch_sound {B r1 skip : ℕ}
    {child : Coordinates → ℕ → ℕ → ℕ → Option CoverCtx → Bool}
    (hchild : ChildSound B r1 child) (hskip : ∀ q, skip.testBit q = true → ¬ q.Prime)
    {fs : Coordinates} {u s : ℕ} {cc : Option CoverCtx} {stop fuel q0 : ℕ}
    (hu : number fs = u) (hs : divisorSum fs = s) (hodd : Odd q0) (hq0 : 1 < q0)
    (hcc : PrimeCoordinates fs → CtxValid u cc)
    (h : branchLoopF B r1 skip child fs u s (s - u) cc stop fuel q0 = true) :
    RangeClosed B fs q0 stop (r1 + 1) := by
  apply branchLoop_sound hchild hskip hu hs hodd hq0 hcc
  rw [← branchLoopF_eq B r1 skip child fs u s cc stop fuel q0]
  exact h

theorem fengine_ctxBranch {B r1 skip : ℕ}
    {child : Coordinates → ℕ → ℕ → ℕ → Option CoverCtx → Bool}
    (hchild : ChildSound B r1 child) (hskip : ∀ q, skip.testBit q = true → ¬ q.Prime)
    {fs : Coordinates} {u s P1 : ℕ} {c : CoverCtx}
    (hu : number fs = u) (hs : divisorSum fs = s) (hP1 : 1 < P1) (hodd : Odd P1)
    (hcc : PrimeCoordinates fs → CoverInv u c.C c.G c.NS)
    (h : ctxBranchF B r1 skip child fs u s (s - u) P1 c = true) :
    NodeClosed B fs P1 (r1 + 1) := by
  unfold ctxBranchF at h
  simp only [Bool.or_eq_true] at h
  rcases h with hx | hb
  · intro ys hfit hlen hpc hlt hab hprim
    have hv := primeCoordinates_left hpc
    have hinv : CoverInv u c.C c.G c.NS := hcc hv
    have hys : PrimeCoordinates ys :=
      ⟨fun x hx => hpc.1 x (List.mem_append_right _ hx),
        (List.pairwise_append.mp hpc.2).2.1⟩
    have hcop : u.Coprime (number ys) := by
      have key : ∀ x ∈ fs, (x.1 ^ x.2).Coprime (number ys) := by
        intro x hx
        apply Nat.Coprime.pow_left
        apply coprime_coordinateProduct (hv.1 x hx) hys.1
        intro y hy heq
        have := (List.pairwise_append.mp hpc.2).2.2 x hx y hy
        omega
      rw [← hu]
      show (List.prod (fs.map fun x : ℕ × ℕ => x.1 ^ x.2)).Coprime _
      apply Nat.coprime_list_prod_left_iff.mpr
      intro w hw
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
      exact key x hx
    have hsum : ∑ d ∈ u.divisors, d = s := by
      rw [← hu, ← hs]
      exact (divisorSum_eq hv).symm
    have hok : xsF B u s P1 ys.length c.C c.G c.NS = true := by
      rw [hlen]
      exact hx
    have hlt' : u * number ys < B := by
      rw [number_append, hu] at hlt
      exact hlt
    have hab' : (u * number ys).Abundant := by
      rw [number_append, hu] at hab
      exact hab
    have := xsF_sound hsum hinv hok hys hfit hcop hlt' hab'
    rw [number_append, hu]
    exact this
  · exact nodeClosed_of_rangeClosed (Nat.succ_pos _)
      (fengine_branch_sound (cc := some c) hchild hskip hu hs hodd hP1 hcc hb)

theorem nodeStepF_sound {B K r1 skip : ℕ}
    {child : Coordinates → ℕ → ℕ → ℕ → Option CoverCtx → Bool} (hr1 : 0 < r1)
    (hchild : ChildSound B r1 child) (hskip : ∀ q, skip.testBit q = true → ¬ q.Prime) :
    ChildSound B (r1 + 1) (nodeStepF B K r1 skip child) := by
  intro fs u s P cc hu hs hP hPodd hcc h
  subst hu hs
  unfold nodeStepF at h
  simp only [fc_eq, tailsK_eq, thrF_eq, fengine_ble, fengine_cond_max, Nat.mul_eq,
    Nat.sub_eq, Nat.succ_eq_add_one, Bool.or_eq_true, decide_eq_true_eq] at h
  by_cases hnd : 2 * number fs ≤ divisorSum fs
  · exact nodeClosed_of_nondeficient (Nat.succ_pos _) hnd
  · have hdef : divisorSum fs < 2 * number fs := by omega
    have hodd1 : Odd (max P (thr (number fs) (divisorSum fs))) :=
      engine_odd_max hPodd (thr_odd _ _)
    have hgt1 : 1 < max P (thr (number fs) (divisorSum fs)) :=
      lt_of_lt_of_le hP (le_max_left _ _)
    have key : NodeClosed B fs (max P (thr (number fs) (divisorSum fs))) (r1 + 1) := by
      generalize max P (thr (number fs) (divisorSum fs)) = P1 at h hodd1 hgt1 ⊢
      rcases h with h | h | h | h
      · exact absurd h hnd
      · exact nodeClosed_of_size h
      · refine nodeClosed_of_upper hgt1 ?_
        rw [tailNum_eq_tailMinimum, ← Nat.mul_assoc]
        exact h
      · cases cc with
        | some c =>
          have h' : ctxBranchF B r1 skip child fs (number fs) (divisorSum fs)
              (divisorSum fs - number fs) P1 c = true := h
          exact fengine_ctxBranch hchild hskip rfl rfl hgt1 hodd1 hcc h'
        | none =>
          cases hm : mkCoverF K fs (number fs) (divisorSum fs) with
          | none =>
            rw [hm] at h
            have h' : branchLoopF B r1 skip child fs (number fs) (divisorSum fs)
                (divisorSum fs - number fs) none B 4000000 P1 = true := h
            exact nodeClosed_of_rangeClosed (Nat.succ_pos _)
              (fengine_branch_sound (cc := none) hchild hskip rfl rfl hodd1 hgt1
                (fun _ => True.intro) h')
          | some c =>
            rw [hm] at h
            have h' : ctxBranchF B r1 skip child fs (number fs) (divisorSum fs)
                (divisorSum fs - number fs) P1 c = true := h
            exact fengine_ctxBranch hchild hskip rfl rfl hgt1 hodd1
              (fun hv => mkCoverF_sound hv rfl rfl hm) h'
    exact nodeClosed_of_jump (by omega) hdef key

theorem rangeStepF_sound {B K r1 skip : ℕ}
    {child : Coordinates → ℕ → ℕ → ℕ → Option CoverCtx → Bool} (hr1 : 0 < r1)
    (hchild : ChildSound B r1 child) (hskip : ∀ q, skip.testBit q = true → ¬ q.Prime)
    {fs : Coordinates} {u s q0 stop : ℕ} (hu : number fs = u) (hs : divisorSum fs = s)
    (h : rangeStepF B K r1 skip child fs u s q0 stop = true) :
    RangeClosed B fs q0 stop (r1 + 1) := by
  subst hu hs
  unfold rangeStepF at h
  simp only [fc_eq, thrF_eq, fengine_ble, fengine_beq, fengine_cond_max, Nat.mul_eq,
    Nat.sub_eq, Nat.succ_eq_add_one, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hdef, hq, hq1, h⟩ := h
  have hq' : q0 % 2 = 1 := hq
  have hq1' : 1 < q0 := by omega
  have hodd1 : Odd (max q0 (thr (number fs) (divisorSum fs))) :=
    engine_odd_max (Nat.odd_iff.mpr hq') (thr_odd _ _)
  have hgt1 : 1 < max q0 (thr (number fs) (divisorSum fs)) :=
    lt_of_lt_of_le hq1' (le_max_left _ _)
  apply rangeClosed_of_jump (by omega) (by omega : divisorSum fs < 2 * number fs)
  cases hm : mkCoverF K fs (number fs) (divisorSum fs) with
  | none =>
    rw [hm] at h
    have h' : branchLoopF B r1 skip child fs (number fs) (divisorSum fs)
        (divisorSum fs - number fs) none stop 4000000
        (max q0 (thr (number fs) (divisorSum fs))) = true := h
    exact fengine_branch_sound (cc := none) hchild hskip rfl rfl hodd1 hgt1
      (fun _ => True.intro) h'
  | some c =>
    rw [hm] at h
    have h' : branchLoopF B r1 skip child fs (number fs) (divisorSum fs)
        (divisorSum fs - number fs) (some c) stop 4000000
        (max q0 (thr (number fs) (divisorSum fs))) = true := h
    exact fengine_branch_sound (cc := some c) hchild hskip rfl rfl hodd1 hgt1
      (fun hv => mkCoverF_sound hv rfl rfl hm) h'

theorem rangeF_sound {B K lg r : ℕ} {fs : Coordinates} {q0 stop : ℕ}
    (h : rangeF B K (sieveMask lg) r fs q0 stop = true) : RangeClosed B fs q0 stop r := by
  unfold rangeF at h
  simp only [fc_eq] at h
  generalize hsk : sieveMask lg = skip at h
  have hskip : ∀ q, skip.testBit q = true → ¬ q.Prime := by
    rw [← hsk]
    exact fun q hq => sieveMask_sound hq
  have c1 : ChildSound B 1 (nodeF1 B K) := leafF_sound B K
  have c2 : ChildSound B 2 (nodeF2 B K skip) := nodeStepF_sound (by norm_num) c1 hskip
  have c3 : ChildSound B 3 (nodeF3 B K skip) := nodeStepF_sound (by norm_num) c2 hskip
  have c4 : ChildSound B 4 (nodeF4 B K skip) := nodeStepF_sound (by norm_num) c3 hskip
  have c5 : ChildSound B 5 (nodeF5 B K skip) := nodeStepF_sound (by norm_num) c4 hskip
  rcases r with _ | _ | _ | _ | _ | _ | _ | r
  · cases h
  · cases h
  · exact rangeStepF_sound (r1 := 1) (by norm_num) c1 hskip rfl rfl h
  · exact rangeStepF_sound (r1 := 2) (by norm_num) c2 hskip rfl rfl h
  · exact rangeStepF_sound (r1 := 3) (by norm_num) c3 hskip rfl rfl h
  · exact rangeStepF_sound (r1 := 4) (by norm_num) c4 hskip rfl rfl h
  · exact rangeStepF_sound (r1 := 5) (by norm_num) c5 hskip rfl rfl h
  · cases h

theorem fengine_blocks (B K lg : ℕ) (l : List (ℕ × Coordinates × ℕ × ℕ))
    (h : List.rec (motive := fun _ => Bool) true
      (fun b _ ih => rangeF B K (sieveMask lg) b.1 b.2.1 b.2.2.1 b.2.2.2 && ih) l = true) :
    BlocksClosed B l := by
  induction l with
  | nil => exact True.intro
  | cons b l ih =>
    have h' : (rangeF B K (sieveMask lg) b.1 b.2.1 b.2.2.1 b.2.2.2 &&
        List.rec (motive := fun _ => Bool) true
          (fun b _ ih => rangeF B K (sieveMask lg) b.1 b.2.1 b.2.2.1 b.2.2.2 && ih) l)
        = true := h
    rw [Bool.and_eq_true] at h'
    exact ⟨rangeF_sound h'.1, ih h'.2⟩

theorem blocksF_sound {B K lg : ℕ} {l : List (ℕ × Coordinates × ℕ × ℕ)}
    (h : blocksF B K lg l = true) : BlocksClosed B l := by
  unfold blocksF at h
  rw [fc_eq] at h
  exact fengine_blocks B K lg l h

theorem k7_apply {n : ℕ} {fs : Coordinates} {P stop r q e : ℕ} {ys : Coordinates}
    (hn : n < 10 ^ 21) (ha : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hn0 : n ≠ 0) (hcat : fs ++ (q, e) :: ys = primeCoordinates n)
    (hfit : TailFits P ((q, e) :: ys)) (hlen : ((q, e) :: ys).length = r) (hq : q < stop)
    (hR : RangeClosed (10 ^ 21) fs P stop r) : n.Pseudoperfect := by
  have pcL : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise n⟩
  have hnum : number (primeCoordinates n) = n := by
    unfold number
    exact primeCoordinates_prod hn0
  have hnum2 : number (fs ++ (q, e) :: ys) = n := by
    rw [hcat]; exact hnum
  unfold RangeClosed at hR
  have h := hR q e ys hq hfit hlen (by rw [hcat]; exact pcL) (by rw [hnum2]; exact hn)
    (by rw [hnum2]; exact ha) (by rw [hnum2]; exact hprim)
  rwa [hnum2] at h

theorem sevenRoot {n : ℕ} (hn : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) (hc : n.primeFactors.card = 7)
    (h3 : 3 ∣ n)
    (hR : RangeClosed (10 ^ 21) [(3, n.factorization 3)] 5 (10 ^ 21) 6) : n.Pseudoperfect := by
  have hn0 : n ≠ 0 := ho.pos.ne'
  obtain ⟨L, hsh, h5L⟩ := primeCoordinates_three ho h3
  have hpair := primeCoordinates_pairwise n
  rw [hsh] at hpair
  have hpair1 := (List.pairwise_cons.mp hpair).2
  have hlen : L.length = 6 := by
    have h := primeCoordinates_length n
    rw [hc, hsh] at h
    simp at h
    omega
  have hsub : ∀ x ∈ L, x ∈ primeCoordinates n := fun x hx => by
    rw [hsh]
    exact List.mem_cons_of_mem _ hx
  have hfit : TailFits 5 L := decode_tailFits ho L 5 hpair1 hsub h5L
  cases L with
  | nil => simp at hlen
  | cons x L' =>
    obtain ⟨q, e⟩ := x
    have hqm := mem_primeCoordinates.mp (hsub (q, e) (by simp))
    have hqn : q ∣ n := Nat.dvd_of_mem_primeFactors hqm.1
    have hq : q < 10 ^ 21 := lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hqn) hn
    exact k7_apply hn ha hprim hn0 (by rw [hsh]; try rfl) hfit hlen hq hR

private abbrev CaseBound : ℕ := 10^21
private abbrev CaseRange := RangeClosed CaseBound
private abbrev CaseNode := NodeClosed CaseBound
private abbrev Block := ℕ × Coordinates × ℕ × ℕ
private abbrev BlockMeaning (b : Block) := CaseRange b.2.1 b.2.2.1 b.2.2.2 b.1

private def blockAt : List Block → ℕ → Block
  | [], _ => (0, [], 0, 0)
  | b :: _, 0 => b
  | _ :: bs, i+1 => blockAt bs i

private theorem emptyBlock : CaseRange [] 0 0 0 := by
  intro q e ys h
  exact (Nat.not_lt_zero q h).elim

private theorem getRange : ∀ (bs : List Block) (i : ℕ),
    BlocksClosed CaseBound bs → BlockMeaning (blockAt bs i)
  | [], _, _ => emptyBlock
  | (r,fs,p,z) :: _, 0, h => blocksClosed_head h
  | _ :: bs, i+1, h => getRange bs i (blocksClosed_tail h)

private theorem useBlock {bs : List Block} (h : BlocksClosed CaseBound bs) (i : ℕ) :
    BlockMeaning (blockAt bs i) := getRange bs i h

private theorem joinRanges {fs : Coordinates} {p stop r : ℕ} (mid : ℕ)
    (left : CaseRange fs p mid r) (right : CaseRange fs mid stop r) :
    CaseRange fs p stop r := rangeClosed_append left right

private theorem primeRange {fs : Coordinates} {q r : ℕ}
    (odd : Odd q)
    (cases : ∀ e, 1 ≤ e → CaseNode (fs ++ [(q,e)]) (q+2) r) :
    CaseRange fs q (q+2) (r+1) :=
  rangeClosed_single (fs := fs) (q := q) (r := r) odd cases

private theorem countExponent {fs : Coordinates} {q E P r : ℕ}
    (here : CaseRange (fs ++ [(q,E)]) P (10^21) (r+1))
    (tail : ∀ e, E+1 ≤ e → CaseNode (fs ++ [(q,e)]) P (r+1)) :
    ∀ e, E ≤ e → CaseNode (fs ++ [(q,e)]) P (r+1) :=
  nodeClosed_exp_cons (fs := fs) (q := q) (E := E) (P := P) (r := r+1)
    (nodeClosed_of_block (r := r) here) tail

private theorem endExponents {fs : Coordinates} {q E P r : ℕ}
    (positive : 0 < q) (large : 10^21 ≤ number fs * q^E * tailMinimum P r) :
    ∀ e, E ≤ e → CaseNode (fs ++ [(q,e)]) P r :=
  nodeClosed_exp_of_size (fs := fs) (q := q) (E := E) (P := P) (r := r) positive large


private theorem addE {fs : Coordinates} {q P r : ℕ} (E : ℕ)
    (here : CaseNode (fs ++ [(q,E)]) P r)
    (tail : ∀ e, E+1 ≤ e → CaseNode (fs ++ [(q,e)]) P r) :
    ∀ e, E ≤ e → CaseNode (fs ++ [(q,e)]) P r :=
  nodeClosed_exp_cons (fs := fs) (q := q) (E := E) (P := P) (r := r) here tail

private theorem lastPrime {fs : Coordinates} {p K : ℕ} (hp : 1 < p) (ho : Odd p)
    (h : leafF CaseBound K fs (number fs) (divisorSum fs) p none = true) :
    CaseNode fs p 1 :=
  leafF_sound CaseBound K fs (number fs) (divisorSum fs) p none rfl rfl hp ho (fun _ => True.intro) h

private theorem rootExponent (e : ℕ) (here : CaseRange [(3,e)] 5 CaseBound 6)
    (tail : ∀ f, e+1 ≤ f → CaseRange [(3,f)] 5 CaseBound 6) :
    ∀ f, e ≤ f → CaseRange [(3,f)] 5 CaseBound 6 :=
  rangeClosed_exp_cons (fs := []) (p := 3) (E := e) (P := 5) (stop := CaseBound) (r := 6) here tail


private abbrev pf0 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(7,v / 1024)]
private abbrev pf1 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(7,(v / 1024) % 32),(11,v / 32768)]
private abbrev pf2 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(7,(v / 1024) % 32),(13,v / 32768)]
private abbrev pf3 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(7,(v / 1024) % 32),(17,v / 32768)]
private abbrev pf4 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,v / 32)]
private abbrev pf5 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(11,v / 1024)]
private abbrev pf6 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(7,(v / 1024) % 32),(19,v / 32768)]
private abbrev pf7 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(7,(v / 1024) % 32),(19,(v / 32768) % 32),(181,v / 1048576)]
private abbrev pf8 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(7,(v / 1024) % 32),(23,v / 32768)]
private abbrev pf9 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(7,(v / 1024) % 32),(29,v / 32768)]
private abbrev pf10 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(7,(v / 1024) % 32),(31,v / 32768)]
private abbrev pf11 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(11,(v / 1024) % 32),(13,v / 32768)]
private abbrev pf12 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,v / 1024)]
private abbrev pf13 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(7,(v / 1024) % 32),(23,(v / 32768) % 32),(211,v / 1048576)]
private abbrev pf14 (v : ℕ) : Coordinates := [(3,(v) % 32),(7,v / 32)]
private abbrev pf15 (v : ℕ) : Coordinates := [(3,v)]
private abbrev pf16 (v : ℕ) : Coordinates := [(3,(v) % 32),(7,(v / 32) % 32),(11,v / 1024)]
private abbrev pf17 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(7,(v / 1024) % 32),(131,v / 32768)]
private abbrev pf18 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(7,(v / 1024) % 32),(137,v / 32768)]
private abbrev pf19 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(7,(v / 1024) % 32),(139,v / 32768)]
private abbrev pf20 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(7,(v / 1024) % 32),(149,v / 32768)]
private abbrev pf21 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(7,(v / 1024) % 32),(151,v / 32768)]
private abbrev pf22 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(7,(v / 1024) % 32),(157,v / 32768)]
private abbrev pf23 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(7,(v / 1024) % 32),(157,(v / 32768) % 32),(311,v / 1048576)]
private abbrev pf24 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(7,(v / 1024) % 32),(163,v / 32768)]
private abbrev pf25 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(7,(v / 1024) % 32),(167,v / 32768)]
private abbrev pf26 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(7,(v / 1024) % 32),(173,v / 32768)]
private abbrev pf27 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(7,(v / 1024) % 32),(173,(v / 32768) % 32),(263,v / 1048576)]
private abbrev pf28 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(7,(v / 1024) % 32),(179,v / 32768)]
private abbrev pf29 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(7,(v / 1024) % 32),(179,(v / 32768) % 32),(251,v / 1048576)]
private abbrev pf30 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(7,(v / 1024) % 32),(181,v / 32768)]
private abbrev pf31 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(7,(v / 1024) % 32),(191,v / 32768)]
private abbrev pf32 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(7,(v / 1024) % 32),(193,v / 32768)]
private abbrev pf33 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(7,(v / 1024) % 32),(193,(v / 32768) % 32),(227,v / 1048576)]
private abbrev pf34 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(7,(v / 1024) % 32),(197,v / 32768)]
private abbrev pf35 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(7,(v / 1024) % 32),(199,v / 32768)]
private abbrev pf36 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(7,(v / 1024) % 32),(211,v / 32768)]
private abbrev pf37 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(7,(v / 1024) % 32),(223,v / 32768)]
private abbrev pf38 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(7,(v / 1024) % 32),(227,v / 32768)]
private abbrev pf39 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(7,(v / 1024) % 32),(229,v / 32768)]
private abbrev pf40 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(7,(v / 1024) % 32),(233,v / 32768)]
private abbrev pf41 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(11,(v / 1024) % 32),(19,v / 32768)]
private abbrev pf42 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(11,(v / 1024) % 32),(23,v / 32768)]
private abbrev pf43 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(17,v / 32768)]
private abbrev pf44 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(19,v / 32768)]
private abbrev pf45 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(17,v / 1024)]
private abbrev pf46 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(11,(v / 1024) % 32),(53,v / 32768)]
private abbrev pf47 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(11,(v / 1024) % 32),(67,v / 32768)]
private abbrev pf48 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(11,(v / 1024) % 32),(67,(v / 32768) % 32),(1087,v / 1048576)]
private abbrev pf49 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(11,(v / 1024) % 32),(67,(v / 32768) % 32),(1093,v / 1048576)]
private abbrev pf50 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(11,(v / 1024) % 32),(71,v / 32768)]
private abbrev pf51 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(11,(v / 1024) % 32),(71,(v / 32768) % 32),(643,v / 1048576)]
private abbrev pf52 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(11,(v / 1024) % 32),(73,v / 32768)]
private abbrev pf53 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(31,v / 32768)]
private abbrev pf54 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(17,(v / 1024) % 32),(23,v / 32768)]
private abbrev pf55 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(17,(v / 1024) % 32),(23,(v / 32768) % 32),(181,v / 1048576)]
private abbrev pf56 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(19,v / 1024)]
private abbrev pf57 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(23,v / 1024)]
private abbrev pf58 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(11,(v / 1024) % 32),(151,v / 32768)]
private abbrev pf59 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(11,(v / 1024) % 32),(157,v / 32768)]
private abbrev pf60 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(11,(v / 1024) % 32),(163,v / 32768)]
private abbrev pf61 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(11,(v / 1024) % 32),(163,(v / 32768) % 32),(523,v / 1048576)]
private abbrev pf62 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(11,(v / 1024) % 32),(181,v / 32768)]
private abbrev pf63 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(11,(v / 1024) % 32),(181,(v / 32768) % 32),(397,v / 1048576)]
private abbrev pf64 (v : ℕ) : Coordinates := [(3,(v) % 32),(7,(v / 32) % 32),(11,(v / 1024) % 32),(13,v / 32768)]
private abbrev pf65 (v : ℕ) : Coordinates := [(3,(v) % 32),(7,(v / 32) % 32),(13,v / 1024)]
private abbrev pf66 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(11,(v / 1024) % 32),(37,v / 32768)]
private abbrev pf67 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(11,(v / 1024) % 32),(41,v / 32768)]
private abbrev pf68 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(11,(v / 1024) % 32),(43,v / 32768)]
private abbrev pf69 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(11,(v / 1024) % 32),(47,v / 32768)]
private abbrev pf70 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(17,(v / 1024) % 32),(19,v / 32768)]
private abbrev pf71 (v : ℕ) : Coordinates := [(3,(v) % 32),(7,(v / 32) % 32),(17,v / 1024)]
private abbrev pf72 (v : ℕ) : Coordinates := [(3,(v) % 32),(7,(v / 32) % 32),(13,(v / 1024) % 32),(17,v / 32768)]
private abbrev pf73 (v : ℕ) : Coordinates := [(3,(v) % 32),(11,v / 32)]
private abbrev pf74 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(397,v / 32768)]
private abbrev pf75 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(421,v / 32768)]
private abbrev pf76 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(421,(v / 32768) % 32),(4933,v / 1048576)]
private abbrev pf77 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(421,(v / 32768) % 32),(4993,v / 1048576)]
private abbrev pf78 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(421,(v / 32768) % 32),(5011,v / 1048576)]
private abbrev pf79 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(421,(v / 32768) % 32),(5107,v / 1048576)]
private abbrev pf80 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(421,(v / 32768) % 32),(5167,v / 1048576)]
private abbrev pf81 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(421,(v / 32768) % 32),(5227,v / 1048576)]
private abbrev pf82 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(421,(v / 32768) % 32),(5281,v / 1048576)]
private abbrev pf83 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(433,v / 32768)]
private abbrev pf84 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(433,(v / 32768) % 32),(3673,v / 1048576)]
private abbrev pf85 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(433,(v / 32768) % 32),(3727,v / 1048576)]
private abbrev pf86 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(433,(v / 32768) % 32),(3733,v / 1048576)]
private abbrev pf87 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(433,(v / 32768) % 32),(3931,v / 1048576)]
private abbrev pf88 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(457,v / 32768)]
private abbrev pf89 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(457,(v / 32768) % 32),(2551,v / 1048576)]
private abbrev pf90 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(457,(v / 32768) % 32),(2557,v / 1048576)]
private abbrev pf91 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(457,(v / 32768) % 32),(2593,v / 1048576)]
private abbrev pf92 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(457,(v / 32768) % 32),(2617,v / 1048576)]
private abbrev pf93 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(457,(v / 32768) % 32),(2647,v / 1048576)]
private abbrev pf94 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(463,v / 32768)]
private abbrev pf95 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(463,(v / 32768) % 32),(2371,v / 1048576)]
private abbrev pf96 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(463,(v / 32768) % 32),(2377,v / 1048576)]
private abbrev pf97 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(463,(v / 32768) % 32),(2383,v / 1048576)]
private abbrev pf98 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(463,(v / 32768) % 32),(2437,v / 1048576)]
private abbrev pf99 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(463,(v / 32768) % 32),(2467,v / 1048576)]
private abbrev pf100 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(463,(v / 32768) % 32),(2473,v / 1048576)]
private abbrev pf101 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(487,v / 32768)]
private abbrev pf102 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(487,(v / 32768) % 32),(1933,v / 1048576)]
private abbrev pf103 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(487,(v / 32768) % 32),(1951,v / 1048576)]
private abbrev pf104 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(523,v / 32768)]
private abbrev pf105 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(523,(v / 32768) % 32),(1531,v / 1048576)]
private abbrev pf106 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(541,v / 32768)]
private abbrev pf107 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(541,(v / 32768) % 32),(1381,v / 1048576)]
private abbrev pf108 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(547,v / 32768)]
private abbrev pf109 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(547,(v / 32768) % 32),(1327,v / 1048576)]
private abbrev pf110 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(577,v / 32768)]
private abbrev pf111 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(577,(v / 32768) % 32),(1201,v / 1048576)]
private abbrev pf112 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(601,v / 32768)]
private abbrev pf113 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(601,(v / 32768) % 32),(1093,v / 1048576)]
private abbrev pf114 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(607,v / 32768)]
private abbrev pf115 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(607,(v / 32768) % 32),(1087,v / 1048576)]
private abbrev pf116 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(613,v / 32768)]
private abbrev pf117 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(613,(v / 32768) % 32),(1051,v / 1048576)]
private abbrev pf118 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(613,(v / 32768) % 32),(1063,v / 1048576)]
private abbrev pf119 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(631,v / 32768)]
private abbrev pf120 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(631,(v / 32768) % 32),(1021,v / 1048576)]
private abbrev pf121 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(643,v / 32768)]
private abbrev pf122 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(643,(v / 32768) % 32),(991,v / 1048576)]
private abbrev pf123 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(661,v / 32768)]
private abbrev pf124 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(661,(v / 32768) % 32),(937,v / 1048576)]
private abbrev pf125 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(673,v / 32768)]
private abbrev pf126 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(691,v / 32768)]
private abbrev pf127 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(733,v / 32768)]
private abbrev pf128 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(733,(v / 32768) % 32),(823,v / 1048576)]
private abbrev pf129 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(751,v / 32768)]
private abbrev pf130 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(751,(v / 32768) % 32),(811,v / 1048576)]
private abbrev pf131 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(757,v / 32768)]
private abbrev pf132 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(787,v / 32768)]
private abbrev pf133 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(811,v / 32768)]
private abbrev pf134 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(823,v / 32768)]
private abbrev pf135 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(853,v / 32768)]
private abbrev pf136 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(877,v / 32768)]
private abbrev pf137 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(907,v / 32768)]
private abbrev pf138 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(937,v / 32768)]
private abbrev pf139 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(967,v / 32768)]
private abbrev pf140 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(13,(v / 1024) % 32),(991,v / 32768)]
private abbrev pf141 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(17,(v / 1024) % 32),(103,v / 32768)]
private abbrev pf142 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(17,(v / 1024) % 32),(103,(v / 32768) % 32),(151,v / 1048576)]
private abbrev pf143 (v : ℕ) : Coordinates := [(3,(v) % 32),(5,(v / 32) % 32),(29,v / 1024)]

private abbrev R := CaseRange
private abbrev N := CaseNode
private abbrev Z := CaseBound

private theorem U {bs : List Block} (h : BlocksClosed Z bs) (i : ℕ) :
    BlockMeaning (blockAt bs i) := useBlock h i

private theorem J {fs : Coordinates} {p stop r : ℕ} (mid : ℕ)
    (a : R fs p mid r) (b : R fs mid stop r) : R fs p stop r := joinRanges mid a b

private theorem liftRange {fs : Coordinates} {p : ℕ} (r : ℕ)
    (h : R fs p Z (r+1)) : N fs p (r+1) := nodeClosed_of_block (r := r) h

private theorem finishP (fs : Coordinates) (q E r : ℕ)
    (h : Z ≤ number fs * (q+1)^E * tailMinimum (q+3) r) :
    ∀ e, E ≤ e → N (fs ++ [(q+1,e)]) (q+3) r :=
  endExponents (Nat.zero_lt_succ _) h

private theorem takeP (fs : Coordinates) (k r : ℕ)
    (h : ∀ e, 1 ≤ e → N (fs ++ [(2*k+1,e)]) (2*k+3) r) :
    R fs (2*k+1) (2*k+3) (r+1) :=
  primeRange (by exact ⟨k, rfl⟩) h

local macro "batch8 " id:ident rows:term : command =>
  `(private theorem $id : BlocksClosed CaseBound $rows :=
      blocksF_sound (K := 8192) (lg := 16) (by decide +kernel))

local macro "batch16 " id:ident rows:term : command =>
  `(private theorem $id : BlocksClosed CaseBound $rows :=
      blocksF_sound (K := 16384) (lg := 16) (by decide +kernel))
batch8 b0 [(4,pf0 1057,9,11),(3,pf1 33825,13,385),(3,pf1 33825,385,401)]
batch8 b1 [(3,pf1 33825,401,417)]
batch8 b2 [(3,pf1 33825,417,449)]
batch8 b3 [(3,pf1 33825,449,513)]
batch8 b4 [(3,pf1 33825,513,641)]
batch8 b5 [(3,pf1 33825,641,769)]
batch8 b6 [(3,pf1 33825,769,897),(3,pf1 33825,897,Z)]
batch8 b7 [(3,pf2 33825,15,Z)]
batch8 b8 [(3,pf2 66593,15,Z)]
batch8 b9 [(3,pf2 99361,15,Z),(3,pf2 132129,15,Z),(3,pf2 164897,15,Z),(3,pf2 197665,15,Z),(3,pf2 230433,15,Z),(3,pf2 263201,15,Z),(3,pf2 295969,15,Z),(3,pf2 328737,15,Z),(3,pf2 361505,15,Z),(3,pf2 394273,15,Z),(3,pf2 427041,15,Z),(4,pf0 1057,15,17)]
batch8 b10 [(4,pf0 1057,17,19)]
batch8 b11 [(4,pf0 1057,19,21)]
batch8 b12 [(4,pf0 1057,21,Z),(4,pf0 2081,9,15),(4,pf0 2081,15,17)]
batch8 b13 [(3,pf3 34849,19,Z),(3,pf3 67617,19,Z),(3,pf3 100385,19,Z),(3,pf3 133153,19,Z)]
batch8 b14 [(3,pf3 165921,19,Z),(3,pf3 198689,19,Z),(3,pf3 231457,19,Z),(3,pf3 264225,19,Z),(3,pf3 296993,19,Z),(3,pf3 329761,19,Z),(3,pf3 362529,19,Z),(4,pf0 2081,19,21),(4,pf0 2081,21,23)]
batch8 b15 [(4,pf0 2081,23,25),(4,pf0 2081,25,Z),(4,pf0 3105,9,15),(4,pf0 3105,15,17)]
batch8 b16 [(4,pf0 3105,17,19),(4,pf0 3105,19,21),(4,pf0 3105,21,23)]
batch8 b17 [(4,pf0 3105,23,25),(4,pf0 3105,25,Z),(4,pf0 4129,9,15),(4,pf0 4129,15,17)]
batch8 b18 [(4,pf0 4129,17,19),(4,pf0 4129,19,Z)]
batch8 b19 [(4,pf0 5153,9,Z),(4,pf0 6177,9,Z),(4,pf0 7201,9,Z),(4,pf0 8225,9,Z),(4,pf0 9249,9,Z),(4,pf0 10273,9,Z),(4,pf0 11297,9,Z),(4,pf0 12321,9,Z),(4,pf0 13345,9,Z),(4,pf0 14369,9,Z),(4,pf0 15393,9,Z),(4,pf0 16417,9,Z),(4,pf0 17441,9,Z),(4,pf0 18465,9,Z),(5,pf4 33,9,11)]
batch8 b20 [(4,pf5 1057,13,Z)]
batch8 b21 [(4,pf5 2081,13,Z),(4,pf5 3105,13,Z)]
batch8 b22 [(4,pf5 4129,13,Z),(4,pf5 5153,13,Z),(4,pf5 6177,13,Z),(4,pf5 7201,13,Z),(4,pf5 8225,13,Z),(4,pf5 9249,13,Z),(4,pf5 10273,13,Z),(4,pf5 11297,13,Z),(4,pf5 12321,13,Z),(4,pf5 13345,13,Z),(4,pf5 14369,13,Z),(5,pf4 33,13,Z),(4,pf0 1089,9,19),(3,pf6 33857,21,181),(2,pf7 1082433,183,51585),(2,pf7 1082433,51585,59777)]
batch8 b23 [(2,pf7 1082433,59777,67969)]
batch8 b24 [(2,pf7 1082433,67969,76161)]
batch8 b25 [(2,pf7 1082433,76161,84353)]
batch8 b26 [(2,pf7 1082433,84353,92545),(2,pf7 1082433,92545,Z),(3,pf6 33857,183,185),(3,pf6 33857,185,189)]
batch8 b27 [(3,pf6 33857,189,197),(3,pf6 33857,197,213),(3,pf6 33857,213,245),(3,pf6 33857,245,309)]
batch8 b28 [(3,pf6 33857,309,437),(3,pf6 33857,437,693),(3,pf6 33857,693,Z),(3,pf6 66625,21,Z),(3,pf6 99393,21,Z),(3,pf6 132161,21,363)]
batch8 b29 [(3,pf6 132161,363,619)]
batch8 b30 [(3,pf6 132161,619,875),(3,pf6 132161,875,Z),(3,pf6 164929,21,Z),(3,pf6 197697,21,Z),(3,pf6 230465,21,Z),(3,pf6 263233,21,Z),(3,pf6 296001,21,Z),(3,pf6 328769,21,Z),(3,pf6 361537,21,Z),(4,pf0 1089,21,23),(3,pf8 33857,25,Z)]
batch8 b31 [(3,pf8 66625,25,Z),(3,pf8 99393,25,Z),(3,pf8 132161,25,Z),(3,pf8 164929,25,Z),(3,pf8 197697,25,Z),(3,pf8 230465,25,Z),(3,pf8 263233,25,Z),(3,pf8 296001,25,Z),(3,pf8 328769,25,Z),(4,pf0 1089,25,27),(4,pf0 1089,27,29)]
batch8 b32 [(4,pf0 1089,29,31)]
batch8 b33 [(4,pf0 1089,31,33)]
batch8 b34 [(4,pf0 1089,33,Z),(4,pf0 2113,9,27),(4,pf0 2113,27,29),(3,pf9 34881,31,193)]
batch8 b35 [(3,pf9 34881,193,321)]
batch8 b36 [(3,pf9 34881,321,449),(3,pf9 34881,449,705),(3,pf9 34881,705,Z),(3,pf9 67649,31,Z),(3,pf9 100417,31,Z),(3,pf9 133185,31,Z),(3,pf9 165953,31,Z),(3,pf9 198721,31,Z),(3,pf9 231489,31,Z),(3,pf9 264257,31,Z),(3,pf10 34881,33,137)]
batch8 b37 [(3,pf10 34881,137,201),(3,pf10 34881,201,265)]
batch8 b38 [(3,pf10 34881,265,393),(3,pf10 34881,393,649),(3,pf10 34881,649,Z),(3,pf10 67649,33,Z),(3,pf10 100417,33,Z),(3,pf10 133185,33,Z),(3,pf10 165953,33,Z),(3,pf10 198721,33,Z),(3,pf10 231489,33,Z),(3,pf10 264257,33,Z),(4,pf0 2113,33,35),(4,pf0 2113,35,37),(4,pf0 2113,37,39),(4,pf0 2113,39,41)]
batch8 b39 [(4,pf0 2113,41,43),(4,pf0 2113,43,45)]
batch8 b40 [(4,pf0 2113,45,Z),(4,pf0 3137,9,27),(4,pf0 3137,27,29),(4,pf0 3137,29,31),(4,pf0 3137,31,33),(4,pf0 3137,33,35),(4,pf0 3137,35,37)]
batch8 b41 [(4,pf0 3137,37,39),(4,pf0 3137,39,41),(4,pf0 3137,41,43),(4,pf0 3137,43,45),(4,pf0 3137,45,47),(4,pf0 3137,47,49)]
batch8 b42 [(4,pf0 3137,49,Z)]
batch8 b43 [(4,pf0 4161,9,Z),(4,pf0 5185,9,Z)]
batch8 b44 [(4,pf0 6209,9,Z),(4,pf0 7233,9,Z),(4,pf0 8257,9,Z),(4,pf0 9281,9,Z),(4,pf0 10305,9,Z),(4,pf0 11329,9,Z),(4,pf0 12353,9,Z),(4,pf0 13377,9,Z),(4,pf0 14401,9,Z),(4,pf0 15425,9,Z),(4,pf0 16449,9,Z),(4,pf0 17473,9,Z),(5,pf4 65,9,11),(4,pf5 1089,13,15)]
batch8 b45 [(4,pf5 1089,15,Z)]
batch8 b46 [(3,pf11 34881,15,Z),(3,pf11 67649,15,Z),(3,pf11 100417,15,Z),(3,pf11 133185,15,Z),(3,pf11 165953,15,Z),(3,pf11 198721,15,Z),(3,pf11 231489,15,Z),(3,pf11 264257,15,Z),(3,pf11 297025,15,Z),(3,pf11 329793,15,Z),(3,pf11 362561,15,Z)]
batch8 b47 [(4,pf5 2113,15,Z)]
batch8 b48 [(4,pf5 3137,13,Z),(4,pf5 4161,13,Z),(4,pf5 5185,13,Z),(4,pf5 6209,13,Z),(4,pf5 7233,13,Z),(4,pf5 8257,13,Z),(4,pf5 9281,13,Z),(4,pf5 10305,13,Z),(4,pf5 11329,13,Z),(4,pf5 12353,13,Z),(4,pf5 13377,13,Z)]
batch8 b49 [(4,pf12 1089,15,Z)]
batch8 b50 [(4,pf12 2113,15,Z),(4,pf12 3137,15,Z),(4,pf12 4161,15,Z),(4,pf12 5185,15,Z),(4,pf12 6209,15,Z),(4,pf12 7233,15,Z),(4,pf12 8257,15,Z),(4,pf12 9281,15,Z),(4,pf12 10305,15,Z),(4,pf12 11329,15,Z),(4,pf12 12353,15,Z)]
batch8 b51 [(5,pf4 65,15,Z),(4,pf0 1121,9,21),(4,pf0 1121,21,23)]
batch8 b52 [(3,pf8 33889,25,Z),(3,pf8 66657,25,Z),(3,pf8 99425,25,Z),(3,pf8 132193,25,Z),(3,pf8 164961,25,Z),(3,pf8 197729,25,Z),(3,pf8 230497,25,Z),(3,pf8 263265,25,Z),(3,pf8 296033,25,Z),(4,pf0 1121,25,27),(4,pf0 1121,27,29)]
batch8 b53 [(4,pf0 1121,29,31),(4,pf0 1121,31,33),(4,pf0 1121,33,35),(4,pf0 1121,35,37)]
batch8 b54 [(4,pf0 1121,37,39)]
batch8 b55 [(4,pf0 1121,39,Z),(4,pf0 2145,9,31),(4,pf0 2145,31,33),(4,pf0 2145,33,35),(4,pf0 2145,35,37),(4,pf0 2145,37,39),(4,pf0 2145,39,41)]
batch8 b56 [(4,pf0 2145,41,43),(4,pf0 2145,43,45),(4,pf0 2145,45,47),(4,pf0 2145,47,49),(4,pf0 2145,49,51),(4,pf0 2145,51,53)]
batch8 b57 [(4,pf0 2145,53,55),(4,pf0 2145,55,57),(4,pf0 2145,57,59),(4,pf0 2145,59,61)]
batch8 b58 [(4,pf0 2145,61,Z),(4,pf0 3169,9,Z),(4,pf0 4193,9,Z),(4,pf0 5217,9,Z),(4,pf0 6241,9,Z),(4,pf0 7265,9,Z),(4,pf0 8289,9,Z),(4,pf0 9313,9,Z),(4,pf0 10337,9,Z),(4,pf0 11361,9,Z),(4,pf0 12385,9,Z),(4,pf0 13409,9,Z),(4,pf0 14433,9,Z),(4,pf0 15457,9,Z),(4,pf0 16481,9,Z),(5,pf4 97,9,11)]
batch8 b59 [(4,pf5 1121,13,15)]
batch8 b60 [(4,pf5 1121,15,Z)]
batch8 b61 [(4,pf5 2145,13,Z),(4,pf5 3169,13,Z),(4,pf5 4193,13,Z),(4,pf5 5217,13,Z),(4,pf5 6241,13,Z),(4,pf5 7265,13,Z),(4,pf5 8289,13,Z),(4,pf5 9313,13,Z),(4,pf5 10337,13,Z),(4,pf5 11361,13,Z),(4,pf5 12385,13,Z),(4,pf5 13409,13,Z)]
batch8 b62 [(5,pf4 97,13,15)]
batch8 b63 [(5,pf4 97,15,Z),(4,pf0 1153,9,21),(4,pf0 1153,21,23),(3,pf8 33921,25,Z),(3,pf8 66689,25,211),(2,pf13 1115265,213,79971)]
batch8 b64 [(2,pf13 1115265,79971,88163),(2,pf13 1115265,88163,96355)]
batch8 b65 [(2,pf13 1115265,96355,104547),(2,pf13 1115265,104547,112739)]
batch8 b66 [(2,pf13 1115265,112739,120931),(2,pf13 1115265,120931,129123)]
batch8 b67 [(2,pf13 1115265,129123,137315),(2,pf13 1115265,137315,145507)]
batch8 b68 [(2,pf13 1115265,145507,Z),(3,pf8 66689,213,215),(3,pf8 66689,215,219),(3,pf8 66689,219,227),(3,pf8 66689,227,243),(3,pf8 66689,243,275)]
batch8 b69 [(3,pf8 66689,275,339),(3,pf8 66689,339,467),(3,pf8 66689,467,723),(3,pf8 66689,723,Z),(3,pf8 99457,25,Z),(3,pf8 132225,25,Z),(3,pf8 164993,25,Z),(3,pf8 197761,25,Z),(3,pf8 230529,25,Z),(3,pf8 263297,25,Z),(3,pf8 296065,25,Z),(4,pf0 1153,25,27),(4,pf0 1153,27,29),(4,pf0 1153,29,31)]
batch8 b70 [(4,pf0 1153,31,33)]
batch8 b71 [(4,pf0 1153,33,Z),(4,pf0 2177,9,Z),(4,pf0 3201,9,Z),(4,pf0 4225,9,35),(4,pf0 4225,35,37)]
batch8 b72 [(4,pf0 4225,37,39),(4,pf0 4225,39,Z),(4,pf0 5249,9,Z)]
batch8 b73 [(4,pf0 6273,9,Z),(4,pf0 7297,9,Z),(4,pf0 8321,9,Z),(4,pf0 9345,9,Z),(4,pf0 10369,9,Z),(4,pf0 11393,9,Z),(4,pf0 12417,9,Z),(4,pf0 13441,9,Z),(4,pf0 14465,9,Z),(4,pf0 15489,9,Z),(5,pf4 129,9,11),(4,pf5 1153,13,Z)]
batch8 b74 [(4,pf5 2177,13,Z),(4,pf5 3201,13,Z),(4,pf5 4225,13,Z),(4,pf5 5249,13,Z),(4,pf5 6273,13,Z),(4,pf5 7297,13,Z),(4,pf5 8321,13,Z),(4,pf5 9345,13,Z),(4,pf5 10369,13,Z),(4,pf5 11393,13,Z),(4,pf5 12417,13,Z)]
batch8 b75 [(4,pf12 1153,15,Z)]
batch8 b76 [(4,pf12 2177,15,Z),(4,pf12 3201,15,Z),(4,pf12 4225,15,Z),(4,pf12 5249,15,Z),(4,pf12 6273,15,Z),(4,pf12 7297,15,Z),(4,pf12 8321,15,Z),(4,pf12 9345,15,Z),(4,pf12 10369,15,Z),(4,pf12 11393,15,Z),(5,pf4 129,15,Z)]
batch8 b77 [(5,pf4 161,7,9),(5,pf4 161,9,11)]
batch8 b78 [(5,pf4 161,11,13)]
batch8 b79 [(5,pf4 161,13,Z),(4,pf0 1217,9,21),(4,pf0 1217,21,23)]
batch8 b80 [(4,pf0 1217,23,25),(4,pf0 1217,25,Z),(4,pf0 2241,9,Z),(4,pf0 3265,9,Z),(4,pf0 4289,9,Z)]
batch8 b81 [(4,pf0 5313,9,Z),(4,pf0 6337,9,Z),(4,pf0 7361,9,Z),(4,pf0 8385,9,Z),(4,pf0 9409,9,Z),(4,pf0 10433,9,Z),(4,pf0 11457,9,Z),(4,pf0 12481,9,Z),(4,pf0 13505,9,Z),(4,pf0 14529,9,Z),(5,pf4 193,9,11),(5,pf4 193,11,13)]
batch8 b82 [(5,pf4 193,13,Z),(5,pf4 225,7,Z),(5,pf4 257,7,Z),(5,pf4 289,7,Z)]
batch8 b83 [(5,pf4 321,7,Z),(5,pf4 353,7,Z),(5,pf4 385,7,Z),(5,pf4 417,7,Z),(5,pf4 449,7,Z),(5,pf4 481,7,Z),(5,pf4 513,7,Z),(5,pf4 545,7,Z),(5,pf4 577,7,Z),(5,pf4 609,7,Z),(5,pf4 641,7,Z),(5,pf4 673,7,Z),(5,pf4 705,7,Z),(5,pf14 33,9,Z)]
batch8 b84 [(5,pf14 65,9,Z)]
batch8 b85 [(5,pf14 97,9,Z),(5,pf14 129,9,Z),(5,pf14 161,9,Z),(5,pf14 193,9,Z),(5,pf14 225,9,Z),(5,pf14 257,9,Z)]
batch8 b86 [(5,pf14 289,9,Z),(5,pf14 321,9,Z),(5,pf14 353,9,Z),(5,pf14 385,9,Z),(5,pf14 417,9,Z),(5,pf14 449,9,Z),(5,pf14 481,9,Z),(5,pf14 513,9,Z),(5,pf14 545,9,Z),(6,pf15 1,9,13),(6,pf15 1,13,17),(6,pf15 1,17,Z),(5,pf14 34,9,11),(4,pf16 1058,13,15),(4,pf16 1058,15,17)]
batch16 b87 [(4,pf0 1058,9,105),(4,pf0 1058,105,121),(4,pf0 1058,121,129),(4,pf0 1058,129,131),(3,pf17 33826,133,509),(3,pf17 33826,509,765),(3,pf17 33826,765,893)]
batch16 b88 [(3,pf17 33826,893,1021),(3,pf17 33826,1021,Z),(3,pf17 66594,133,Z)]
batch16 b89 [(3,pf17 99362,133,Z),(3,pf17 132130,133,Z),(3,pf17 164898,133,Z),(4,pf0 1058,133,137),(3,pf18 33826,139,435),(3,pf18 33826,435,563),(3,pf18 33826,563,627)]
batch16 b90 [(3,pf18 33826,627,691)]
batch16 b91 [(3,pf18 33826,691,819)]
batch16 b92 [(3,pf18 33826,819,947),(3,pf18 33826,947,Z)]
batch16 b93 [(3,pf18 66594,139,Z),(3,pf18 99362,139,Z),(3,pf18 132130,139,Z),(3,pf18 164898,139,Z),(3,pf19 33826,141,417),(3,pf19 33826,417,545),(3,pf19 33826,545,609)]
batch16 b94 [(3,pf19 33826,609,673)]
batch16 b95 [(3,pf19 33826,673,801)]
batch16 b96 [(3,pf19 33826,801,929),(3,pf19 33826,929,Z),(3,pf19 66594,141,Z),(3,pf19 99362,141,Z),(3,pf19 132130,141,Z),(3,pf19 164898,141,Z),(4,pf0 1058,141,145),(4,pf0 1058,145,149),(3,pf20 33826,151,347)]
batch16 b97 [(3,pf20 33826,347,475)]
batch16 b98 [(3,pf20 33826,475,603)]
batch16 b99 [(3,pf20 33826,603,731),(3,pf20 33826,731,859)]
batch16 b100 [(3,pf20 33826,859,Z),(3,pf20 66594,151,Z),(3,pf20 99362,151,Z),(3,pf20 132130,151,Z),(3,pf20 164898,151,Z),(3,pf21 33826,153,337),(3,pf21 33826,337,465)]
batch16 b101 [(3,pf21 33826,465,593)]
batch16 b102 [(3,pf21 33826,593,721),(3,pf21 33826,721,849)]
batch16 b103 [(3,pf21 33826,849,Z),(3,pf21 66594,153,Z),(3,pf21 99362,153,Z),(3,pf21 132130,153,Z),(3,pf21 164898,153,Z),(4,pf0 1058,153,157),(3,pf22 33826,159,311),(2,pf23 1082402,313,100527),(2,pf23 1082402,100527,108719)]
batch16 b104 [(2,pf23 1082402,108719,116911),(2,pf23 1082402,116911,125103)]
batch16 b105 [(2,pf23 1082402,125103,133295),(2,pf23 1082402,133295,141487)]
batch16 b106 [(2,pf23 1082402,141487,149679),(2,pf23 1082402,149679,157871)]
batch16 b107 [(2,pf23 1082402,157871,166063),(2,pf23 1082402,166063,174255)]
batch16 b108 [(2,pf23 1082402,174255,182447),(2,pf23 1082402,182447,190639)]
batch16 b109 [(2,pf23 1082402,190639,Z),(3,pf22 33826,313,315)]
batch16 b110 [(3,pf22 33826,315,319),(3,pf22 33826,319,327),(3,pf22 33826,327,343),(3,pf22 33826,343,375)]
batch16 b111 [(3,pf22 33826,375,439)]
batch16 b112 [(3,pf22 33826,439,567)]
batch16 b113 [(3,pf22 33826,567,823),(3,pf22 33826,823,Z),(3,pf22 66594,159,Z),(3,pf22 99362,159,Z),(3,pf22 132130,159,Z),(3,pf22 164898,159,Z),(4,pf0 1058,159,161),(4,pf0 1058,161,163),(3,pf24 33826,165,291)]
batch16 b114 [(3,pf24 33826,291,355)]
batch16 b115 [(3,pf24 33826,355,419)]
batch16 b116 [(3,pf24 33826,419,547)]
batch16 b117 [(3,pf24 33826,547,803),(3,pf24 33826,803,Z),(3,pf24 66594,165,Z),(3,pf24 99362,165,Z),(3,pf24 132130,165,Z),(3,pf24 164898,165,Z),(4,pf0 1058,165,167),(3,pf25 33826,169,279)]
batch16 b118 [(3,pf25 33826,279,311)]
batch16 b119 [(3,pf25 33826,311,343),(3,pf25 33826,343,407)]
batch16 b120 [(3,pf25 33826,407,535)]
batch16 b121 [(3,pf25 33826,535,791),(3,pf25 33826,791,Z),(3,pf25 66594,169,Z),(3,pf25 99362,169,Z),(3,pf25 132130,169,Z),(3,pf25 164898,169,Z),(4,pf0 1058,169,173),(3,pf26 33826,175,263),(2,pf27 1082402,265,93675)]
batch16 b122 [(2,pf27 1082402,93675,101867),(2,pf27 1082402,101867,110059)]
batch16 b123 [(2,pf27 1082402,110059,118251),(2,pf27 1082402,118251,126443)]
batch16 b124 [(2,pf27 1082402,126443,134635),(2,pf27 1082402,134635,142827)]
batch16 b125 [(2,pf27 1082402,142827,151019),(2,pf27 1082402,151019,159211)]
batch16 b126 [(2,pf27 1082402,159211,167403),(2,pf27 1082402,167403,175595)]
batch16 b127 [(2,pf27 1082402,175595,Z),(3,pf26 33826,265,267),(3,pf26 33826,267,271)]
batch16 b128 [(3,pf26 33826,271,279),(3,pf26 33826,279,295),(3,pf26 33826,295,327)]
batch16 b129 [(3,pf26 33826,327,391)]
batch16 b130 [(3,pf26 33826,391,519)]
batch16 b131 [(3,pf26 33826,519,775),(3,pf26 33826,775,Z),(3,pf26 66594,175,Z),(3,pf26 99362,175,Z),(3,pf26 132130,175,Z),(3,pf26 164898,175,Z),(4,pf0 1058,175,177),(4,pf0 1058,177,179),(3,pf28 33826,181,251),(2,pf29 1082402,253,44929),(2,pf29 1082402,44929,53121),(2,pf29 1082402,53121,61313),(2,pf29 1082402,61313,69505)]
batch16 b132 [(2,pf29 1082402,69505,77697)]
batch16 b133 [(2,pf29 1082402,77697,Z),(2,pf29 2130978,253,155089)]
batch16 b134 [(2,pf29 2130978,155089,163281),(2,pf29 2130978,163281,171473)]
batch16 b135 [(2,pf29 2130978,171473,179665),(2,pf29 2130978,179665,187857)]
batch16 b136 [(2,pf29 2130978,187857,196049),(2,pf29 2130978,196049,204241)]
batch16 b137 [(2,pf29 2130978,204241,212433),(2,pf29 2130978,212433,220625)]
batch16 b138 [(2,pf29 2130978,220625,228817),(2,pf29 2130978,228817,237009)]
batch16 b139 [(2,pf29 2130978,237009,245201),(2,pf29 2130978,245201,253393)]
batch16 b140 [(2,pf29 2130978,253393,261585),(2,pf29 2130978,261585,269777)]
batch16 b141 [(2,pf29 2130978,269777,277969),(2,pf29 2130978,277969,286161)]
batch16 b142 [(2,pf29 2130978,286161,294353)]
batch16 b143 [(2,pf29 2130978,294353,Z),(2,pf29 3179554,253,Z),(2,pf29 4228130,253,Z),(3,pf28 33826,253,255)]
batch16 b144 [(3,pf28 33826,255,259),(3,pf28 33826,259,267),(3,pf28 33826,267,283),(3,pf28 33826,283,315)]
batch16 b145 [(3,pf28 33826,315,379),(3,pf28 33826,379,507)]
batch16 b146 [(3,pf28 33826,507,763),(3,pf28 33826,763,Z),(3,pf28 66594,181,Z),(3,pf28 99362,181,Z),(3,pf28 132130,181,Z),(3,pf28 164898,181,Z),(3,pf30 33826,183,247)]
batch16 b147 [(3,pf30 33826,247,279),(3,pf30 33826,279,311)]
batch16 b148 [(3,pf30 33826,311,375)]
batch16 b149 [(3,pf30 33826,375,503),(3,pf30 33826,503,759),(3,pf30 33826,759,Z),(3,pf30 66594,183,Z),(3,pf30 99362,183,Z),(3,pf30 132130,183,Z),(3,pf30 164898,183,Z),(4,pf0 1058,183,185),(4,pf0 1058,185,189),(4,pf0 1058,189,191),(3,pf31 33826,193,231)]
batch16 b150 [(3,pf31 33826,231,263)]
batch16 b151 [(3,pf31 33826,263,295),(3,pf31 33826,295,359)]
batch16 b152 [(3,pf31 33826,359,487),(3,pf31 33826,487,743),(3,pf31 33826,743,Z),(3,pf31 66594,193,Z),(3,pf31 99362,193,Z),(3,pf31 132130,193,Z),(3,pf31 164898,193,Z),(3,pf32 33826,195,227),(2,pf33 1082402,229,170377)]
batch16 b153 [(2,pf33 1082402,170377,178569),(2,pf33 1082402,178569,186761)]
batch16 b154 [(2,pf33 1082402,186761,194953),(2,pf33 1082402,194953,203145)]
batch16 b155 [(2,pf33 1082402,203145,211337),(2,pf33 1082402,211337,219529)]
batch16 b156 [(2,pf33 1082402,219529,227721),(2,pf33 1082402,227721,235913)]
batch16 b157 [(2,pf33 1082402,235913,244105),(2,pf33 1082402,244105,252297)]
batch16 b158 [(2,pf33 1082402,252297,260489),(2,pf33 1082402,260489,268681)]
batch16 b159 [(2,pf33 1082402,268681,276873),(2,pf33 1082402,276873,285065)]
batch16 b160 [(2,pf33 1082402,285065,293257),(2,pf33 1082402,293257,301449)]
batch16 b161 [(2,pf33 1082402,301449,309641),(2,pf33 1082402,309641,317833)]
batch16 b162 [(2,pf33 1082402,317833,326025)]
batch16 b163 [(2,pf33 1082402,326025,Z)]
batch16 b164 [(3,pf32 33826,229,231),(3,pf32 33826,231,235),(3,pf32 33826,235,243),(3,pf32 33826,243,259)]
batch16 b165 [(3,pf32 33826,259,291),(3,pf32 33826,291,355)]
batch16 b166 [(3,pf32 33826,355,483),(3,pf32 33826,483,739),(3,pf32 33826,739,Z),(3,pf32 66594,195,Z),(3,pf32 99362,195,Z),(3,pf32 132130,195,Z),(3,pf32 164898,195,Z),(4,pf0 1058,195,197),(3,pf34 33826,199,223)]
batch16 b167 [(3,pf34 33826,223,239)]
batch16 b168 [(3,pf34 33826,239,255),(3,pf34 33826,255,287),(3,pf34 33826,287,351)]
batch16 b169 [(3,pf34 33826,351,479),(3,pf34 33826,479,735),(3,pf34 33826,735,Z),(3,pf34 66594,199,Z),(3,pf34 99362,199,Z),(3,pf34 132130,199,Z),(3,pf34 164898,199,Z),(3,pf35 33826,201,219)]
batch16 b170 [(3,pf35 33826,219,251)]
batch16 b171 [(3,pf35 33826,251,283),(3,pf35 33826,283,347)]
batch16 b172 [(3,pf35 33826,347,475),(3,pf35 33826,475,731),(3,pf35 33826,731,Z),(3,pf35 66594,201,Z),(3,pf35 99362,201,Z),(3,pf35 132130,201,Z),(3,pf35 164898,201,Z),(4,pf0 1058,201,209),(4,pf0 1058,209,211)]
batch16 b173 [(3,pf36 33826,213,341)]
batch16 b174 [(3,pf36 33826,341,469),(3,pf36 33826,469,725),(3,pf36 33826,725,Z),(3,pf36 66594,213,Z),(3,pf36 99362,213,Z),(3,pf36 132130,213,Z),(4,pf0 1058,213,217),(4,pf0 1058,217,221),(4,pf0 1058,221,223)]
batch16 b175 [(3,pf37 33826,225,353)]
batch16 b176 [(3,pf37 33826,353,481),(3,pf37 33826,481,737),(3,pf37 33826,737,Z),(3,pf37 66594,225,Z),(3,pf37 99362,225,Z),(3,pf37 132130,225,Z),(4,pf0 1058,225,227)]
batch16 b177 [(3,pf38 33826,229,357)]
batch16 b178 [(3,pf38 33826,357,485),(3,pf38 33826,485,741),(3,pf38 33826,741,Z),(3,pf38 66594,229,Z),(3,pf38 99362,229,Z),(3,pf38 132130,229,Z)]
batch16 b179 [(3,pf39 33826,231,359),(3,pf39 33826,359,487),(3,pf39 33826,487,743),(3,pf39 33826,743,Z)]
batch16 b180 [(3,pf39 66594,231,Z),(3,pf39 99362,231,Z),(3,pf39 132130,231,Z),(4,pf0 1058,231,233),(3,pf40 33826,235,491),(3,pf40 33826,491,747),(3,pf40 33826,747,Z),(3,pf40 66594,235,Z),(3,pf40 99362,235,Z),(3,pf40 132130,235,Z),(4,pf0 1058,235,237)]
batch16 b181 [(4,pf0 1058,237,241)]
batch16 b182 [(4,pf0 1058,241,249)]
batch16 b183 [(4,pf0 1058,249,257)]
batch16 b184 [(4,pf0 1058,257,261)]
batch16 b185 [(4,pf0 1058,261,265),(4,pf0 1058,265,269)]
batch16 b186 [(4,pf0 1058,269,271),(4,pf0 1058,271,273)]
batch16 b187 [(4,pf0 1058,273,281)]
batch16 b188 [(4,pf0 1058,281,289)]
batch16 b189 [(4,pf0 1058,289,297),(4,pf0 1058,297,313)]
batch16 b190 [(4,pf0 1058,313,329)]
batch16 b191 [(4,pf0 1058,329,361)]
batch16 b192 [(4,pf0 1058,361,Z),(5,pf4 34,9,11),(4,pf5 1058,13,19),(3,pf41 33826,21,209),(3,pf41 33826,209,241)]
batch16 b193 [(3,pf41 33826,241,273),(3,pf41 33826,273,337)]
batch16 b194 [(3,pf41 33826,337,465),(3,pf41 33826,465,721),(3,pf41 33826,721,Z),(3,pf41 66594,21,Z),(3,pf41 99362,21,Z),(3,pf41 132130,21,Z),(3,pf41 164898,21,Z),(3,pf41 197666,21,Z),(3,pf41 230434,21,Z),(3,pf41 263202,21,Z),(3,pf41 295970,21,Z),(3,pf41 328738,21,Z),(3,pf41 361506,21,Z),(4,pf5 1058,21,23)]
batch16 b195 [(3,pf42 33826,25,Z)]
batch16 b196 [(3,pf42 66594,25,Z),(3,pf42 99362,25,Z),(3,pf42 132130,25,Z),(3,pf42 164898,25,Z),(3,pf42 197666,25,Z),(3,pf42 230434,25,Z),(3,pf42 263202,25,Z),(3,pf42 295970,25,Z),(3,pf42 328738,25,Z),(4,pf5 1058,25,27),(4,pf5 1058,27,29),(4,pf5 1058,29,31)]
batch16 b197 [(4,pf5 1058,31,33)]
batch16 b198 [(4,pf5 1058,33,Z),(4,pf5 2082,13,21),(4,pf5 2082,21,23),(3,pf42 34850,25,167)]
batch16 b199 [(3,pf42 34850,167,423),(3,pf42 34850,423,679),(3,pf42 34850,679,Z),(3,pf42 67618,25,Z),(3,pf42 100386,25,Z),(3,pf42 133154,25,Z)]
batch16 b200 [(3,pf42 165922,25,Z),(3,pf42 198690,25,Z),(3,pf42 231458,25,Z),(3,pf42 264226,25,Z),(3,pf42 296994,25,Z),(4,pf5 2082,25,27),(4,pf5 2082,27,29),(4,pf5 2082,29,31),(4,pf5 2082,31,33)]
batch16 b201 [(4,pf5 2082,33,Z),(4,pf5 3106,13,21),(4,pf5 3106,21,23),(4,pf5 3106,23,25),(4,pf5 3106,25,27),(4,pf5 3106,27,29),(4,pf5 3106,29,31)]
batch16 b202 [(4,pf5 3106,31,Z),(4,pf5 4130,13,Z),(4,pf5 5154,13,Z),(4,pf5 6178,13,Z),(4,pf5 7202,13,Z),(4,pf5 8226,13,Z),(4,pf5 9250,13,Z),(4,pf5 10274,13,Z),(4,pf5 11298,13,Z),(4,pf5 12322,13,Z),(4,pf5 13346,13,Z),(4,pf12 1058,15,17)]
batch16 b203 [(3,pf43 33826,19,Z)]
batch16 b204 [(3,pf43 66594,19,Z),(3,pf43 99362,19,Z),(3,pf43 132130,19,Z),(3,pf43 164898,19,Z),(3,pf43 197666,19,Z),(3,pf43 230434,19,Z),(3,pf43 263202,19,Z),(3,pf43 295970,19,Z),(3,pf43 328738,19,Z),(3,pf43 361506,19,Z)]
batch16 b205 [(3,pf44 33826,21,Z),(3,pf44 66594,21,Z),(3,pf44 99362,21,Z),(3,pf44 132130,21,Z),(3,pf44 164898,21,Z),(3,pf44 197666,21,Z),(3,pf44 230434,21,Z),(3,pf44 263202,21,Z),(3,pf44 295970,21,Z),(3,pf44 328738,21,Z),(3,pf44 361506,21,Z),(4,pf12 1058,21,23)]
batch16 b206 [(4,pf12 1058,23,25)]
batch16 b207 [(4,pf12 1058,25,Z),(4,pf12 2082,15,17),(3,pf43 34850,19,157)]
batch16 b208 [(3,pf43 34850,157,413),(3,pf43 34850,413,669),(3,pf43 34850,669,Z),(3,pf43 67618,19,Z),(3,pf43 100386,19,Z),(3,pf43 133154,19,Z)]
batch16 b209 [(3,pf43 165922,19,Z),(3,pf43 198690,19,Z),(3,pf43 231458,19,Z),(3,pf43 264226,19,Z),(3,pf43 296994,19,Z),(3,pf43 329762,19,Z),(4,pf12 2082,19,21)]
batch16 b210 [(4,pf12 2082,21,Z)]
batch16 b211 [(4,pf12 3106,15,Z),(4,pf12 4130,15,Z),(4,pf12 5154,15,Z),(4,pf12 6178,15,Z),(4,pf12 7202,15,Z),(4,pf12 8226,15,Z),(4,pf12 9250,15,Z),(4,pf12 10274,15,Z),(4,pf12 11298,15,Z),(4,pf12 12322,15,Z),(5,pf4 34,15,17)]
batch16 b212 [(4,pf45 1058,19,21)]
batch16 b213 [(4,pf45 1058,21,Z)]
batch16 b214 [(4,pf45 2082,19,Z),(4,pf45 3106,19,Z),(4,pf45 4130,19,Z),(4,pf45 5154,19,Z),(4,pf45 6178,19,Z),(4,pf45 7202,19,Z),(4,pf45 8226,19,Z),(4,pf45 9250,19,Z),(4,pf45 10274,19,Z),(4,pf45 11298,19,Z)]
batch16 b215 [(5,pf4 34,19,Z),(5,pf4 66,7,9),(5,pf4 66,9,11),(4,pf5 1090,13,43),(4,pf5 1090,43,45),(4,pf5 1090,45,47)]
batch16 b216 [(4,pf5 1090,47,49),(4,pf5 1090,49,51),(4,pf5 1090,51,53),(3,pf46 33858,55,217),(3,pf46 33858,217,345)]
batch16 b217 [(3,pf46 33858,345,473),(3,pf46 33858,473,729),(3,pf46 33858,729,Z),(3,pf46 66626,55,Z),(3,pf46 99394,55,Z),(3,pf46 132162,55,Z),(3,pf46 164930,55,Z),(3,pf46 197698,55,Z),(3,pf46 230466,55,Z),(4,pf5 1090,55,57),(4,pf5 1090,57,59)]
batch16 b218 [(4,pf5 1090,59,61)]
batch16 b219 [(4,pf5 1090,61,63),(4,pf5 1090,63,65),(4,pf5 1090,65,67)]
batch16 b220 [(4,pf5 1090,67,69),(4,pf5 1090,69,71)]
batch16 b221 [(4,pf5 1090,71,73)]
batch16 b222 [(4,pf5 1090,73,75),(4,pf5 1090,75,77),(4,pf5 1090,77,79)]
batch16 b223 [(4,pf5 1090,79,81),(4,pf5 1090,81,83),(4,pf5 1090,83,85),(4,pf5 1090,85,87),(4,pf5 1090,87,89)]
batch16 b224 [(4,pf5 1090,89,91),(4,pf5 1090,91,93),(4,pf5 1090,93,95),(4,pf5 1090,95,97),(4,pf5 1090,97,99),(4,pf5 1090,99,101)]
batch16 b225 [(4,pf5 1090,101,133),(4,pf5 1090,133,165),(4,pf5 1090,165,Z),(4,pf5 2114,13,63),(4,pf5 2114,63,65),(4,pf5 2114,65,67),(3,pf47 34882,69,1067),(3,pf47 34882,1067,1083),(3,pf47 34882,1083,1087),(2,pf48 1083458,1089,56143)]
batch16 b226 [(2,pf48 1083458,56143,64335),(2,pf48 1083458,64335,72527),(2,pf48 1083458,72527,80719)]
batch16 b227 [(2,pf48 1083458,80719,88911),(2,pf48 1083458,88911,97103)]
batch16 b228 [(2,pf48 1083458,97103,Z),(2,pf48 2132034,1089,Z),(3,pf47 34882,1089,1091),(3,pf47 34882,1091,1093),(2,pf49 1083458,1095,43749),(2,pf49 1083458,43749,51941),(2,pf49 1083458,51941,60133)]
batch16 b229 [(2,pf49 1083458,60133,68325),(2,pf49 1083458,68325,76517)]
batch16 b230 [(2,pf49 1083458,76517,Z),(2,pf49 2132034,1095,Z),(3,pf47 34882,1095,1099)]
batch16 b231 [(3,pf47 34882,1099,1131),(3,pf47 34882,1131,1195)]
batch16 b232 [(3,pf47 34882,1195,1323)]
batch16 b233 [(3,pf47 34882,1323,1579)]
batch16 b234 [(3,pf47 34882,1579,1835)]
batch16 b235 [(3,pf47 34882,1835,2091)]
batch16 b236 [(3,pf47 34882,2091,2347)]
batch16 b237 [(3,pf47 34882,2347,2603),(3,pf47 34882,2603,Z),(3,pf47 67650,69,Z),(3,pf47 100418,69,Z),(3,pf47 133186,69,Z),(3,pf47 165954,69,Z),(3,pf47 198722,69,Z),(4,pf5 2114,69,71),(3,pf50 34882,73,Z),(3,pf50 67650,73,637),(3,pf50 67650,637,641),(3,pf50 67650,641,643),(2,pf51 1116226,645,60259)]
batch16 b238 [(2,pf51 1116226,60259,68451),(2,pf51 1116226,68451,76643)]
batch16 b239 [(2,pf51 1116226,76643,84835),(2,pf51 1116226,84835,93027)]
batch16 b240 [(2,pf51 1116226,93027,Z),(2,pf51 2164802,645,Z),(3,pf50 67650,645,653),(3,pf50 67650,653,669),(3,pf50 67650,669,701),(3,pf50 67650,701,765),(3,pf50 67650,765,893),(3,pf50 67650,893,1149),(3,pf50 67650,1149,Z),(3,pf50 100418,73,Z),(3,pf50 133186,73,Z),(3,pf50 165954,73,Z),(3,pf52 34882,75,467)]
batch16 b241 [(3,pf52 34882,467,595),(3,pf52 34882,595,723)]
batch16 b242 [(3,pf52 34882,723,979),(3,pf52 34882,979,Z),(3,pf52 67650,75,Z),(3,pf52 100418,75,Z),(3,pf52 133186,75,Z),(3,pf52 165954,75,Z),(4,pf5 2114,75,77),(4,pf5 2114,77,79),(4,pf5 2114,79,81),(4,pf5 2114,81,83),(4,pf5 2114,83,85),(4,pf5 2114,85,87),(4,pf5 2114,87,89)]
batch16 b243 [(4,pf5 2114,89,91),(4,pf5 2114,91,93),(4,pf5 2114,93,95),(4,pf5 2114,95,97),(4,pf5 2114,97,99),(4,pf5 2114,99,101)]
batch16 b244 [(4,pf5 2114,101,117)]
batch16 b245 [(4,pf5 2114,117,133),(4,pf5 2114,133,165),(4,pf5 2114,165,Z),(4,pf5 3138,13,Z),(4,pf5 4162,13,Z),(4,pf5 5186,13,Z),(4,pf5 6210,13,Z),(4,pf5 7234,13,Z),(4,pf5 8258,13,Z),(4,pf5 9282,13,Z),(4,pf5 10306,13,Z),(4,pf5 11330,13,Z),(4,pf5 12354,13,Z),(4,pf5 13378,13,Z),(4,pf12 1090,15,29),(4,pf12 1090,29,31),(3,pf53 33858,33,225)]
batch16 b246 [(3,pf53 33858,225,353)]
batch16 b247 [(3,pf53 33858,353,481),(3,pf53 33858,481,737),(3,pf53 33858,737,Z),(3,pf53 66626,33,Z),(3,pf53 99394,33,Z),(3,pf53 132162,33,Z),(3,pf53 164930,33,Z),(3,pf53 197698,33,Z),(3,pf53 230466,33,Z),(3,pf53 263234,33,Z),(4,pf12 1090,33,35),(4,pf12 1090,35,37)]
batch16 b248 [(4,pf12 1090,37,39),(4,pf12 1090,39,41)]
batch16 b249 [(4,pf12 1090,41,43),(4,pf12 1090,43,45),(4,pf12 1090,45,47)]
batch16 b250 [(4,pf12 1090,47,49),(4,pf12 1090,49,51),(4,pf12 1090,51,53),(4,pf12 1090,53,55)]
batch16 b251 [(4,pf12 1090,55,Z)]
batch16 b252 [(4,pf12 2114,15,Z),(4,pf12 3138,15,Z),(4,pf12 4162,15,Z),(4,pf12 5186,15,Z),(4,pf12 6210,15,Z),(4,pf12 7234,15,Z),(4,pf12 8258,15,Z),(4,pf12 9282,15,Z),(4,pf12 10306,15,Z),(4,pf12 11330,15,Z),(4,pf12 12354,15,Z),(5,pf4 66,15,17),(4,pf45 1090,19,21),(4,pf45 1090,21,23)]
batch16 b253 [(4,pf45 1090,23,25),(4,pf45 1090,25,27),(4,pf45 1090,27,29),(4,pf45 1090,29,31)]
batch16 b254 [(4,pf45 1090,31,33)]
batch16 b255 [(4,pf45 1090,33,Z),(4,pf45 2114,19,21),(4,pf45 2114,21,23),(3,pf54 34882,25,Z),(3,pf54 67650,25,181),(2,pf55 1116226,183,93147)]
batch16 b256 [(2,pf55 1116226,93147,101339),(2,pf55 1116226,101339,109531)]
batch16 b257 [(2,pf55 1116226,109531,117723),(2,pf55 1116226,117723,125915)]
batch16 b258 [(2,pf55 1116226,125915,134107),(2,pf55 1116226,134107,142299)]
batch16 b259 [(2,pf55 1116226,142299,150491),(2,pf55 1116226,150491,158683)]
batch16 b260 [(2,pf55 1116226,158683,166875),(2,pf55 1116226,166875,175067)]
batch16 b261 [(2,pf55 1116226,175067,Z),(3,pf54 67650,183,185),(3,pf54 67650,185,189),(3,pf54 67650,189,197),(3,pf54 67650,197,213),(3,pf54 67650,213,245),(3,pf54 67650,245,309),(3,pf54 67650,309,437),(3,pf54 67650,437,693),(3,pf54 67650,693,Z),(3,pf54 100418,25,Z),(3,pf54 133186,25,Z),(3,pf54 165954,25,Z),(3,pf54 198722,25,Z),(3,pf54 231490,25,Z),(3,pf54 264258,25,Z),(4,pf45 2114,25,27),(4,pf45 2114,27,29)]
batch16 b262 [(4,pf45 2114,29,31),(4,pf45 2114,31,33)]
batch16 b263 [(4,pf45 2114,33,Z),(4,pf45 3138,19,Z)]
batch16 b264 [(4,pf45 4162,19,Z),(4,pf45 5186,19,Z),(4,pf45 6210,19,Z),(4,pf45 7234,19,Z),(4,pf45 8258,19,Z),(4,pf45 9282,19,Z),(4,pf45 10306,19,Z),(4,pf56 1090,21,23),(4,pf56 1090,23,25),(4,pf56 1090,25,27),(4,pf56 1090,27,29)]
batch16 b265 [(4,pf56 1090,29,31)]
batch16 b266 [(4,pf56 1090,31,Z)]
batch16 b267 [(4,pf56 2114,21,Z),(4,pf56 3138,21,Z),(4,pf56 4162,21,Z),(4,pf56 5186,21,Z),(4,pf56 6210,21,Z),(4,pf56 7234,21,Z),(4,pf56 8258,21,Z),(4,pf56 9282,21,Z),(4,pf56 10306,21,Z),(5,pf4 66,21,23)]
batch16 b268 [(4,pf57 1090,25,Z),(4,pf57 2114,25,Z),(4,pf57 3138,25,Z),(4,pf57 4162,25,Z),(4,pf57 5186,25,Z),(4,pf57 6210,25,Z),(4,pf57 7234,25,Z),(4,pf57 8258,25,Z),(4,pf57 9282,25,Z)]
batch16 b269 [(5,pf4 66,25,Z),(5,pf4 98,7,9),(5,pf4 98,9,11),(4,pf5 1122,13,Z),(4,pf5 2146,13,Z),(4,pf5 3170,13,Z),(4,pf5 4194,13,Z),(4,pf5 5218,13,Z),(4,pf5 6242,13,Z),(4,pf5 7266,13,Z),(4,pf5 8290,13,Z),(4,pf5 9314,13,Z),(4,pf5 10338,13,Z),(4,pf5 11362,13,Z),(4,pf5 12386,13,Z),(4,pf12 1122,15,17),(4,pf12 1122,17,19),(4,pf12 1122,19,21),(4,pf12 1122,21,23),(4,pf12 1122,23,25),(4,pf12 1122,25,27),(4,pf12 1122,27,29),(4,pf12 1122,29,31),(4,pf12 1122,31,33),(4,pf12 1122,33,35),(4,pf12 1122,35,37),(4,pf12 1122,37,39),(4,pf12 1122,39,41),(4,pf12 1122,41,43),(4,pf12 1122,43,45),(4,pf12 1122,45,47)]
batch16 b270 [(4,pf12 1122,47,49),(4,pf12 1122,49,51),(4,pf12 1122,51,53),(4,pf12 1122,53,55),(4,pf12 1122,55,57),(4,pf12 1122,57,59),(4,pf12 1122,59,61)]
batch16 b271 [(4,pf12 1122,61,63),(4,pf12 1122,63,65),(4,pf12 1122,65,67),(4,pf12 1122,67,69)]
batch16 b272 [(4,pf12 1122,69,Z),(4,pf12 2146,15,Z),(4,pf12 3170,15,Z),(4,pf12 4194,15,Z),(4,pf12 5218,15,Z),(4,pf12 6242,15,Z),(4,pf12 7266,15,Z),(4,pf12 8290,15,Z),(4,pf12 9314,15,Z),(4,pf12 10338,15,Z),(4,pf12 11362,15,Z),(5,pf4 98,15,17),(4,pf45 1122,19,21),(4,pf45 1122,21,23),(4,pf45 1122,23,25),(4,pf45 1122,25,27),(4,pf45 1122,27,29)]
batch16 b273 [(4,pf45 1122,29,31),(4,pf45 1122,31,33)]
batch16 b274 [(4,pf45 1122,33,Z),(4,pf45 2146,19,Z),(4,pf45 3170,19,Z),(4,pf45 4194,19,Z),(4,pf45 5218,19,Z),(4,pf45 6242,19,Z),(4,pf45 7266,19,Z),(4,pf45 8290,19,Z),(4,pf45 9314,19,Z),(4,pf45 10338,19,Z),(4,pf56 1122,21,23)]
batch16 b275 [(4,pf56 1122,23,25)]
batch16 b276 [(4,pf56 1122,25,Z),(4,pf56 2146,21,Z),(4,pf56 3170,21,Z),(4,pf56 4194,21,Z),(4,pf56 5218,21,Z),(4,pf56 6242,21,Z),(4,pf56 7266,21,Z),(4,pf56 8290,21,Z),(4,pf56 9314,21,Z),(5,pf4 98,21,23)]
batch16 b277 [(4,pf57 1122,25,Z),(4,pf57 2146,25,Z),(4,pf57 3170,25,Z),(4,pf57 4194,25,Z),(4,pf57 5218,25,Z),(4,pf57 6242,25,Z),(4,pf57 7266,25,Z),(4,pf57 8290,25,Z)]
batch16 b278 [(5,pf4 98,25,Z),(5,pf4 130,7,11),(4,pf5 1154,13,Z),(4,pf5 2178,13,125)]
batch16 b279 [(4,pf5 2178,125,129),(4,pf5 2178,129,133),(4,pf5 2178,133,141),(4,pf5 2178,141,149),(4,pf5 2178,149,151),(3,pf58 34946,153,695)]
batch16 b280 [(3,pf58 34946,695,951)]
batch16 b281 [(3,pf58 34946,951,1207),(3,pf58 34946,1207,Z),(3,pf58 67714,153,Z),(3,pf58 100482,153,Z),(4,pf5 2178,153,157),(3,pf59 34946,159,591)]
batch16 b282 [(3,pf59 34946,591,607),(3,pf59 34946,607,623)]
batch16 b283 [(3,pf59 34946,623,655),(3,pf59 34946,655,719),(3,pf59 34946,719,847),(3,pf59 34946,847,1103)]
batch16 b284 [(3,pf59 34946,1103,Z),(3,pf59 67714,159,Z),(3,pf59 100482,159,Z),(4,pf5 2178,159,161),(4,pf5 2178,161,163),(3,pf60 34946,165,521),(3,pf60 34946,521,523),(2,pf61 1083522,525,72097),(2,pf61 1083522,72097,80289)]
batch16 b285 [(2,pf61 1083522,80289,88481),(2,pf61 1083522,88481,96673)]
batch16 b286 [(2,pf61 1083522,96673,104865),(2,pf61 1083522,104865,113057)]
batch16 b287 [(2,pf61 1083522,113057,121249),(2,pf61 1083522,121249,Z),(2,pf61 2132098,525,Z),(3,pf60 34946,525,529),(3,pf60 34946,529,537)]
batch16 b288 [(3,pf60 34946,537,553),(3,pf60 34946,553,585),(3,pf60 34946,585,649),(3,pf60 34946,649,777)]
batch16 b289 [(3,pf60 34946,777,1033),(3,pf60 34946,1033,Z),(3,pf60 67714,165,Z),(3,pf60 100482,165,Z),(4,pf5 2178,165,173),(4,pf5 2178,173,181),(3,pf62 34946,183,395),(3,pf62 34946,395,397),(2,pf63 1083522,399,66947)]
batch16 b290 [(2,pf63 1083522,66947,75139),(2,pf63 1083522,75139,83331)]
batch16 b291 [(2,pf63 1083522,83331,91523),(2,pf63 1083522,91523,99715)]
batch16 b292 [(2,pf63 1083522,99715,107907),(2,pf63 1083522,107907,116099)]
batch16 b293 [(2,pf63 1083522,116099,124291),(2,pf63 1083522,124291,Z),(2,pf63 2132098,399,Z),(3,pf62 34946,399,403),(3,pf62 34946,403,411)]
batch16 b294 [(3,pf62 34946,411,427),(3,pf62 34946,427,459),(3,pf62 34946,459,523),(3,pf62 34946,523,651),(3,pf62 34946,651,907),(3,pf62 34946,907,Z),(3,pf62 67714,183,Z),(3,pf62 100482,183,Z),(4,pf5 2178,183,185),(4,pf5 2178,185,189)]
batch16 b295 [(4,pf5 2178,189,205)]
batch16 b296 [(4,pf5 2178,205,221)]
batch16 b297 [(4,pf5 2178,221,253)]
batch16 b298 [(4,pf5 2178,253,285),(4,pf5 2178,285,317)]
batch16 b299 [(4,pf5 2178,317,Z),(4,pf5 3202,13,Z),(4,pf5 4226,13,Z),(4,pf5 5250,13,Z),(4,pf5 6274,13,Z),(4,pf5 7298,13,Z),(4,pf5 8322,13,Z),(4,pf5 9346,13,Z),(4,pf5 10370,13,Z),(4,pf5 11394,13,Z),(5,pf4 130,13,15),(5,pf4 130,15,17)]
batch16 b300 [(4,pf45 1154,19,Z),(4,pf45 2178,19,Z),(4,pf45 3202,19,Z),(4,pf45 4226,19,Z),(4,pf45 5250,19,Z),(4,pf45 6274,19,Z),(4,pf45 7298,19,Z),(4,pf45 8322,19,Z),(4,pf45 9346,19,Z)]
batch16 b301 [(4,pf56 1154,21,Z),(4,pf56 2178,21,Z),(4,pf56 3202,21,Z),(4,pf56 4226,21,Z),(4,pf56 5250,21,Z),(4,pf56 6274,21,Z),(4,pf56 7298,21,Z),(4,pf56 8322,21,Z),(4,pf56 9346,21,Z),(5,pf4 130,21,23)]
batch16 b302 [(4,pf57 1154,25,Z),(4,pf57 2178,25,Z),(4,pf57 3202,25,Z),(4,pf57 4226,25,Z),(4,pf57 5250,25,Z),(4,pf57 6274,25,Z),(4,pf57 7298,25,Z),(4,pf57 8322,25,Z)]
batch16 b303 [(5,pf4 130,25,Z),(5,pf4 162,7,Z)]
batch16 b304 [(5,pf4 194,7,Z),(5,pf4 226,7,Z),(5,pf4 258,7,Z),(5,pf4 290,7,Z),(5,pf4 322,7,Z),(5,pf4 354,7,Z),(5,pf4 386,7,Z),(5,pf4 418,7,Z),(5,pf4 450,7,Z),(5,pf4 482,7,Z),(5,pf4 514,7,Z),(5,pf4 546,7,Z),(5,pf4 578,7,Z),(5,pf4 610,7,Z),(5,pf4 642,7,Z),(5,pf4 674,7,Z),(5,pf14 35,9,11),(3,pf64 33827,15,183)]
batch8 b305 [(4,pf16 1058,17,19),(4,pf16 1058,19,Z)]
batch8 b306 [(4,pf16 2082,13,15)]
batch8 b307 [(4,pf16 2082,15,Z)]
batch8 b308 [(4,pf16 3106,13,Z),(4,pf16 4130,13,Z),(4,pf16 5154,13,Z),(4,pf16 6178,13,Z),(4,pf16 7202,13,Z),(4,pf16 8226,13,Z),(4,pf16 9250,13,Z),(4,pf16 10274,13,Z),(4,pf16 11298,13,Z),(4,pf16 12322,13,Z),(4,pf16 13346,13,Z)]
batch8 b309 [(4,pf65 1058,15,Z),(4,pf65 2082,15,Z)]
batch8 b310 [(4,pf65 3106,15,Z),(4,pf65 4130,15,Z),(4,pf65 5154,15,Z),(4,pf65 6178,15,Z),(4,pf65 7202,15,Z),(4,pf65 8226,15,Z),(4,pf65 9250,15,Z),(4,pf65 10274,15,Z),(4,pf65 11298,15,Z),(4,pf65 12322,15,Z),(5,pf14 34,15,Z),(5,pf14 66,9,11)]
batch8 b311 [(4,pf16 1090,13,15),(4,pf16 1090,15,17),(4,pf16 1090,17,19)]
batch8 b312 [(4,pf16 1090,19,Z)]
batch8 b313 [(4,pf16 2114,13,Z),(4,pf16 3138,13,Z),(4,pf16 4162,13,Z),(4,pf16 5186,13,Z),(4,pf16 6210,13,Z),(4,pf16 7234,13,Z),(4,pf16 8258,13,Z),(4,pf16 9282,13,Z),(4,pf16 10306,13,Z),(4,pf16 11330,13,Z),(4,pf16 12354,13,Z),(4,pf16 13378,13,Z)]
batch8 b314 [(4,pf65 1090,15,Z),(4,pf65 2114,15,Z),(4,pf65 3138,15,Z)]
batch8 b315 [(4,pf65 4162,15,Z),(4,pf65 5186,15,Z),(4,pf65 6210,15,Z),(4,pf65 7234,15,Z),(4,pf65 8258,15,Z),(4,pf65 9282,15,Z),(4,pf65 10306,15,Z),(4,pf65 11330,15,Z),(5,pf14 66,15,Z),(5,pf14 98,9,11),(4,pf16 1122,13,15)]
batch8 b316 [(4,pf16 1122,15,Z),(4,pf16 2146,13,Z)]
batch8 b317 [(4,pf16 3170,13,Z),(4,pf16 4194,13,Z),(4,pf16 5218,13,Z),(4,pf16 6242,13,Z),(4,pf16 7266,13,Z),(4,pf16 8290,13,Z),(4,pf16 9314,13,Z),(4,pf16 10338,13,Z),(4,pf16 11362,13,Z),(4,pf16 12386,13,Z)]
batch8 b318 [(5,pf14 98,13,Z),(5,pf14 130,9,11)]
batch8 b319 [(5,pf14 130,11,13),(5,pf14 130,13,Z)]
batch8 b320 [(5,pf14 162,9,Z),(5,pf14 194,9,Z),(5,pf14 226,9,Z),(5,pf14 258,9,Z),(5,pf14 290,9,Z),(5,pf14 322,9,Z),(5,pf14 354,9,Z),(5,pf14 386,9,Z),(5,pf14 418,9,Z),(5,pf14 450,9,Z),(5,pf14 482,9,Z),(5,pf14 514,9,Z),(5,pf14 546,9,Z),(6,pf15 2,9,13),(6,pf15 2,13,17),(6,pf15 2,17,Z),(5,pf4 35,7,9),(5,pf4 35,9,11),(4,pf5 1059,13,33),(4,pf5 1059,33,35),(4,pf5 1059,35,37),(3,pf66 33827,39,245)]
batch8 b321 [(3,pf66 33827,245,309)]
batch8 b322 [(3,pf66 33827,309,373),(3,pf66 33827,373,501)]
batch8 b323 [(3,pf66 33827,501,757),(3,pf66 33827,757,Z),(3,pf66 66595,39,Z),(3,pf66 99363,39,Z),(3,pf66 132131,39,Z),(3,pf66 164899,39,Z),(3,pf66 197667,39,Z),(3,pf66 230435,39,Z),(3,pf66 263203,39,Z),(4,pf5 1059,39,41),(3,pf67 33827,43,151)]
batch8 b324 [(3,pf67 33827,151,215)]
batch8 b325 [(3,pf67 33827,215,279),(3,pf67 33827,279,407),(3,pf67 33827,407,663),(3,pf67 33827,663,Z),(3,pf67 66595,43,Z),(3,pf67 99363,43,Z),(3,pf67 132131,43,Z),(3,pf67 164899,43,Z),(3,pf67 197667,43,Z),(3,pf67 230435,43,Z),(3,pf68 33827,45,129)]
batch8 b326 [(3,pf68 33827,129,257),(3,pf68 33827,257,385),(3,pf68 33827,385,641),(3,pf68 33827,641,Z),(3,pf68 66595,45,Z),(3,pf68 99363,45,Z),(3,pf68 132131,45,Z),(3,pf68 164899,45,Z),(3,pf68 197667,45,Z),(3,pf68 230435,45,Z),(4,pf5 1059,45,47),(3,pf69 33827,49,103)]
batch8 b327 [(3,pf69 33827,103,167),(3,pf69 33827,167,231),(3,pf69 33827,231,359),(3,pf69 33827,359,615),(3,pf69 33827,615,Z),(3,pf69 66595,49,Z)]
batch8 b328 [(3,pf69 99363,49,Z),(3,pf69 132131,49,Z),(3,pf69 164899,49,Z),(3,pf69 197667,49,Z),(3,pf69 230435,49,Z),(4,pf5 1059,49,51),(4,pf5 1059,51,53),(4,pf5 1059,53,55),(4,pf5 1059,55,57),(4,pf5 1059,57,59)]
batch8 b329 [(4,pf5 1059,59,61),(4,pf5 1059,61,63),(4,pf5 1059,63,65),(4,pf5 1059,65,67)]
batch8 b330 [(4,pf5 1059,67,69)]
batch8 b331 [(4,pf5 1059,69,Z),(4,pf5 2083,13,43),(4,pf5 2083,43,45),(4,pf5 2083,45,47),(4,pf5 2083,47,49),(4,pf5 2083,49,51),(4,pf5 2083,51,53),(4,pf5 2083,53,55),(4,pf5 2083,55,57),(4,pf5 2083,57,59),(4,pf5 2083,59,61),(4,pf5 2083,61,63),(4,pf5 2083,63,65),(4,pf5 2083,65,67),(4,pf5 2083,67,69),(4,pf5 2083,69,71),(4,pf5 2083,71,73),(4,pf5 2083,73,75),(4,pf5 2083,75,77),(4,pf5 2083,77,79),(4,pf5 2083,79,81),(4,pf5 2083,81,83)]
batch8 b332 [(4,pf5 2083,83,85),(4,pf5 2083,85,Z)]
batch8 b333 [(4,pf5 3107,13,Z),(4,pf5 4131,13,Z),(4,pf5 5155,13,Z),(4,pf5 6179,13,Z),(4,pf5 7203,13,Z),(4,pf5 8227,13,Z),(4,pf5 9251,13,Z),(4,pf5 10275,13,Z),(4,pf5 11299,13,Z),(4,pf5 12323,13,Z),(4,pf5 13347,13,Z),(4,pf12 1059,15,23),(4,pf12 1059,23,25),(4,pf12 1059,25,27),(4,pf12 1059,27,29),(4,pf12 1059,29,31)]
batch8 b334 [(4,pf12 1059,31,33),(4,pf12 1059,33,35),(4,pf12 1059,35,37),(4,pf12 1059,37,39),(4,pf12 1059,39,41)]
batch8 b335 [(4,pf12 1059,41,43),(4,pf12 1059,43,45)]
batch8 b336 [(4,pf12 1059,45,Z),(4,pf12 2083,15,27),(4,pf12 2083,27,29),(4,pf12 2083,29,31),(4,pf12 2083,31,33),(4,pf12 2083,33,35),(4,pf12 2083,35,37)]
batch8 b337 [(4,pf12 2083,37,39),(4,pf12 2083,39,41),(4,pf12 2083,41,43),(4,pf12 2083,43,45)]
batch8 b338 [(4,pf12 2083,45,Z),(4,pf12 3107,15,Z),(4,pf12 4131,15,Z),(4,pf12 5155,15,Z),(4,pf12 6179,15,Z),(4,pf12 7203,15,Z),(4,pf12 8227,15,Z),(4,pf12 9251,15,Z),(4,pf12 10275,15,Z),(4,pf12 11299,15,Z),(4,pf12 12323,15,Z),(5,pf4 35,15,17),(3,pf70 33827,21,107)]
batch8 b339 [(3,pf70 33827,107,111),(3,pf70 33827,111,115),(3,pf70 33827,115,123)]
batch8 b340 [(3,pf70 33827,123,139),(3,pf70 33827,139,171),(3,pf70 33827,171,235),(3,pf70 33827,235,363),(3,pf70 33827,363,619),(3,pf70 33827,619,Z),(3,pf70 66595,21,Z),(3,pf70 99363,21,Z),(3,pf70 132131,21,Z),(3,pf70 164899,21,Z),(3,pf70 197667,21,Z),(3,pf70 230435,21,Z),(3,pf70 263203,21,Z),(3,pf70 295971,21,Z),(3,pf70 328739,21,Z),(4,pf45 1059,21,23)]
batch8 b341 [(4,pf45 1059,23,25),(4,pf45 1059,25,27),(4,pf45 1059,27,29)]
batch8 b342 [(4,pf45 1059,29,31)]
batch8 b343 [(4,pf45 1059,31,Z)]
batch8 b344 [(4,pf45 2083,19,Z),(4,pf45 3107,19,Z),(4,pf45 4131,19,Z),(4,pf45 5155,19,Z),(4,pf45 6179,19,Z),(4,pf45 7203,19,Z),(4,pf45 8227,19,Z),(4,pf45 9251,19,Z),(4,pf45 10275,19,Z),(4,pf56 1059,21,23)]
batch8 b345 [(4,pf56 1059,23,25)]
batch8 b346 [(4,pf56 1059,25,Z)]
batch8 b347 [(4,pf56 2083,21,Z),(4,pf56 3107,21,Z),(4,pf56 4131,21,Z),(4,pf56 5155,21,Z),(4,pf56 6179,21,Z),(4,pf56 7203,21,Z),(4,pf56 8227,21,Z),(4,pf56 9251,21,Z),(4,pf56 10275,21,Z)]
batch8 b348 [(5,pf4 35,21,Z),(5,pf4 67,7,13),(5,pf4 67,13,15),(5,pf4 67,15,17),(4,pf45 1091,19,37),(4,pf45 1091,37,39),(4,pf45 1091,39,41),(4,pf45 1091,41,43),(4,pf45 1091,43,45),(4,pf45 1091,45,47),(4,pf45 1091,47,49),(4,pf45 1091,49,51),(4,pf45 1091,51,53)]
batch8 b349 [(4,pf45 1091,53,55),(4,pf45 1091,55,57),(4,pf45 1091,57,59),(4,pf45 1091,59,61)]
batch8 b350 [(4,pf45 1091,61,63),(4,pf45 1091,63,65),(4,pf45 1091,65,67),(4,pf45 1091,67,69),(4,pf45 1091,69,71),(4,pf45 1091,71,73)]
batch8 b351 [(4,pf45 1091,73,75)]
batch8 b352 [(4,pf45 1091,75,Z),(4,pf45 2115,19,Z),(4,pf45 3139,19,Z),(4,pf45 4163,19,Z),(4,pf45 5187,19,Z),(4,pf45 6211,19,Z),(4,pf45 7235,19,Z),(4,pf45 8259,19,Z),(4,pf45 9283,19,Z),(4,pf45 10307,19,Z),(4,pf56 1091,21,31),(4,pf56 1091,31,33),(4,pf56 1091,33,35),(4,pf56 1091,35,37)]
batch8 b353 [(4,pf56 1091,37,39),(4,pf56 1091,39,41),(4,pf56 1091,41,43)]
batch8 b354 [(4,pf56 1091,43,45),(4,pf56 1091,45,47),(4,pf56 1091,47,49),(4,pf56 1091,49,51),(4,pf56 1091,51,53),(4,pf56 1091,53,55),(4,pf56 1091,55,57),(4,pf56 1091,57,59)]
batch8 b355 [(4,pf56 1091,59,61),(4,pf56 1091,61,Z),(4,pf56 2115,21,Z),(4,pf56 3139,21,Z),(4,pf56 4163,21,Z),(4,pf56 5187,21,Z),(4,pf56 6211,21,Z),(4,pf56 7235,21,Z),(4,pf56 8259,21,Z),(4,pf56 9283,21,Z),(5,pf4 67,21,23),(4,pf57 1091,25,27),(4,pf57 1091,27,29)]
batch8 b356 [(4,pf57 1091,29,31),(4,pf57 1091,31,33),(4,pf57 1091,33,35),(4,pf57 1091,35,37)]
batch8 b357 [(4,pf57 1091,37,39)]
batch8 b358 [(4,pf57 1091,39,Z),(4,pf57 2115,25,Z),(4,pf57 3139,25,Z),(4,pf57 4163,25,Z),(4,pf57 5187,25,Z),(4,pf57 6211,25,Z),(4,pf57 7235,25,Z),(4,pf57 8259,25,Z),(4,pf57 9283,25,Z),(5,pf4 67,25,27),(5,pf4 67,27,29)]
batch8 b359 [(5,pf4 67,29,31)]
batch8 b360 [(5,pf4 67,31,Z),(5,pf4 99,7,13),(5,pf4 99,13,15),(5,pf4 99,15,17),(5,pf4 99,17,19),(5,pf4 99,19,21),(5,pf4 99,21,23),(5,pf4 99,23,25),(5,pf4 99,25,27),(5,pf4 99,27,29)]
batch8 b361 [(5,pf4 99,29,31),(5,pf4 99,31,33)]
batch8 b362 [(5,pf4 99,33,Z),(5,pf4 131,7,Z),(5,pf4 163,7,Z),(5,pf4 195,7,Z),(5,pf4 227,7,Z),(5,pf4 259,7,Z),(5,pf4 291,7,Z),(5,pf4 323,7,Z),(5,pf4 355,7,Z),(5,pf4 387,7,Z),(5,pf4 419,7,Z),(5,pf4 451,7,Z),(5,pf4 483,7,Z),(5,pf4 515,7,Z),(5,pf4 547,7,Z),(5,pf4 579,7,Z),(5,pf4 611,7,Z),(5,pf4 643,7,Z),(6,pf15 3,9,11)]
batch16 b363 [(3,pf64 33827,183,247),(3,pf64 33827,247,311)]
batch16 b364 [(3,pf64 33827,311,439),(3,pf64 33827,439,695),(3,pf64 33827,695,Z),(4,pf16 1059,15,17)]
batch16 b365 [(4,pf16 1059,17,19)]
batch16 b366 [(4,pf16 1059,19,21)]
batch16 b367 [(4,pf16 1059,21,Z)]
batch16 b368 [(4,pf16 2083,13,Z)]
batch16 b369 [(4,pf16 3107,13,Z),(4,pf16 4131,13,Z),(4,pf16 5155,13,Z),(4,pf16 6179,13,Z)]
batch16 b370 [(4,pf16 7203,13,Z),(4,pf16 8227,13,Z),(4,pf16 9251,13,Z),(4,pf16 10275,13,Z),(4,pf16 11299,13,Z),(4,pf16 12323,13,Z),(4,pf16 13347,13,Z),(4,pf65 1059,15,Z),(4,pf65 2083,15,17)]
batch16 b371 [(4,pf65 2083,17,19),(4,pf65 2083,19,Z)]
batch16 b372 [(4,pf65 3107,15,Z),(4,pf65 4131,15,Z),(4,pf65 5155,15,Z),(4,pf65 6179,15,Z),(4,pf65 7203,15,Z),(4,pf65 8227,15,Z),(4,pf65 9251,15,Z),(4,pf65 10275,15,Z),(4,pf65 11299,15,Z),(4,pf65 12323,15,Z)]
batch16 b373 [(5,pf14 35,15,Z),(5,pf14 67,9,11),(4,pf16 1091,13,17)]
batch16 b374 [(4,pf16 1091,17,19)]
batch16 b375 [(4,pf16 1091,19,21)]
batch16 b376 [(4,pf16 1091,21,Z)]
batch16 b377 [(4,pf16 2115,13,Z),(4,pf16 3139,13,Z),(4,pf16 4163,13,Z),(4,pf16 5187,13,Z),(4,pf16 6211,13,Z),(4,pf16 7235,13,Z),(4,pf16 8259,13,Z),(4,pf16 9283,13,Z),(4,pf16 10307,13,Z),(4,pf16 11331,13,Z),(4,pf16 12355,13,Z),(4,pf65 1091,15,17),(4,pf65 1091,17,19)]
batch16 b378 [(4,pf65 1091,19,Z)]
batch16 b379 [(4,pf65 2115,15,Z),(4,pf65 3139,15,Z),(4,pf65 4163,15,Z),(4,pf65 5187,15,Z),(4,pf65 6211,15,Z),(4,pf65 7235,15,Z),(4,pf65 8259,15,Z),(4,pf65 9283,15,Z),(4,pf65 10307,15,Z),(4,pf65 11331,15,Z),(5,pf14 67,15,17)]
batch16 b380 [(4,pf71 1091,19,Z),(4,pf71 2115,19,Z),(4,pf71 3139,19,Z),(4,pf71 4163,19,Z),(4,pf71 5187,19,Z),(4,pf71 6211,19,Z),(4,pf71 7235,19,Z),(4,pf71 8259,19,Z),(4,pf71 9283,19,Z),(4,pf71 10307,19,Z),(5,pf14 67,19,Z),(5,pf14 99,9,11),(4,pf16 1123,13,17),(4,pf16 1123,17,19)]
batch16 b381 [(4,pf16 1123,19,21)]
batch16 b382 [(4,pf16 1123,21,Z),(4,pf16 2147,13,Z),(4,pf16 3171,13,Z),(4,pf16 4195,13,Z),(4,pf16 5219,13,Z),(4,pf16 6243,13,Z),(4,pf16 7267,13,Z),(4,pf16 8291,13,Z),(4,pf16 9315,13,Z),(4,pf16 10339,13,Z),(4,pf16 11363,13,Z)]
batch16 b383 [(4,pf65 1123,15,Z),(4,pf65 2147,15,17),(3,pf72 34915,19,Z),(3,pf72 67683,19,Z),(3,pf72 100451,19,Z),(3,pf72 133219,19,Z),(3,pf72 165987,19,Z),(3,pf72 198755,19,Z),(3,pf72 231523,19,Z),(3,pf72 264291,19,Z)]
batch16 b384 [(4,pf65 2147,19,Z),(4,pf65 3171,15,Z),(4,pf65 4195,15,Z),(4,pf65 5219,15,Z),(4,pf65 6243,15,Z),(4,pf65 7267,15,Z),(4,pf65 8291,15,Z),(4,pf65 9315,15,Z),(4,pf65 10339,15,Z),(5,pf14 99,15,17),(4,pf71 1123,19,Z)]
batch16 b385 [(4,pf71 2147,19,Z),(4,pf71 3171,19,Z),(4,pf71 4195,19,Z),(4,pf71 5219,19,Z),(4,pf71 6243,19,Z),(4,pf71 7267,19,Z),(4,pf71 8291,19,Z),(4,pf71 9315,19,Z),(5,pf14 99,19,Z),(5,pf14 131,9,11)]
batch16 b386 [(4,pf16 1155,13,Z),(4,pf16 2179,13,Z),(4,pf16 3203,13,Z),(4,pf16 4227,13,Z),(4,pf16 5251,13,Z),(4,pf16 6275,13,Z),(4,pf16 7299,13,Z),(4,pf16 8323,13,Z),(4,pf16 9347,13,Z),(4,pf16 10371,13,Z),(4,pf65 1155,15,Z),(4,pf65 2179,15,Z),(4,pf65 3203,15,Z),(4,pf65 4227,15,Z)]
batch16 b387 [(4,pf65 5251,15,Z),(4,pf65 6275,15,Z),(4,pf65 7299,15,Z),(4,pf65 8323,15,Z),(4,pf65 9347,15,Z),(4,pf65 10371,15,Z),(5,pf14 131,15,17),(5,pf14 131,17,19),(5,pf14 131,19,Z),(5,pf14 163,9,11)]
batch16 b388 [(4,pf16 1187,13,Z),(4,pf16 2211,13,Z),(4,pf16 3235,13,Z),(4,pf16 4259,13,Z),(4,pf16 5283,13,Z),(4,pf16 6307,13,Z),(4,pf16 7331,13,Z),(4,pf16 8355,13,Z),(4,pf16 9379,13,Z),(4,pf16 10403,13,Z),(4,pf65 1187,15,Z),(4,pf65 2211,15,Z),(4,pf65 3235,15,Z),(4,pf65 4259,15,Z),(4,pf65 5283,15,Z),(4,pf65 6307,15,Z),(4,pf65 7331,15,Z),(4,pf65 8355,15,Z),(4,pf65 9379,15,Z),(5,pf14 163,15,Z),(5,pf14 195,9,11),(4,pf16 1219,13,Z),(4,pf16 2243,13,Z),(4,pf16 3267,13,Z),(4,pf16 4291,13,Z),(4,pf16 5315,13,Z),(4,pf16 6339,13,Z),(4,pf16 7363,13,Z),(4,pf16 8387,13,Z),(4,pf16 9411,13,Z)]
batch16 b389 [(5,pf14 195,13,Z)]
batch16 b390 [(5,pf14 227,9,Z),(5,pf14 259,9,Z),(5,pf14 291,9,Z),(5,pf14 323,9,Z),(5,pf14 355,9,Z),(5,pf14 387,9,Z),(5,pf14 419,9,Z),(5,pf14 451,9,Z),(5,pf14 483,9,Z),(5,pf14 515,9,Z),(5,pf4 36,7,9),(5,pf4 36,9,11),(4,pf5 1060,13,45),(4,pf5 1060,45,47),(4,pf5 1060,47,49),(4,pf5 1060,49,51),(4,pf5 1060,51,53),(4,pf5 1060,53,55),(4,pf5 1060,55,57),(4,pf5 1060,57,59)]
batch8 b391 [(5,pf73 35,13,Z),(5,pf73 67,13,Z),(5,pf73 99,13,Z)]
batch8 b392 [(5,pf73 131,13,Z),(5,pf73 163,13,Z),(5,pf73 195,13,Z),(5,pf73 227,13,Z),(5,pf73 259,13,Z),(5,pf73 291,13,Z),(5,pf73 323,13,Z),(5,pf73 355,13,Z),(5,pf73 387,13,Z),(6,pf15 3,13,17),(6,pf15 3,17,Z),(5,pf14 36,9,11),(4,pf16 1060,13,15),(4,pf16 1060,15,17),(4,pf16 1060,17,19)]
batch16 b393 [(4,pf5 1060,59,61)]
batch16 b394 [(4,pf5 1060,61,63),(4,pf5 1060,63,65),(4,pf5 1060,65,67)]
batch16 b395 [(4,pf5 1060,67,69),(4,pf5 1060,69,71)]
batch16 b396 [(4,pf5 1060,71,73)]
batch16 b397 [(4,pf5 1060,73,75),(4,pf5 1060,75,77),(4,pf5 1060,77,79),(4,pf5 1060,79,81),(4,pf5 1060,81,83)]
batch16 b398 [(4,pf5 1060,83,85),(4,pf5 1060,85,87),(4,pf5 1060,87,89),(4,pf5 1060,89,91),(4,pf5 1060,91,93),(4,pf5 1060,93,95),(4,pf5 1060,95,97)]
batch16 b399 [(4,pf5 1060,97,99),(4,pf5 1060,99,101),(4,pf5 1060,101,109)]
batch16 b400 [(4,pf5 1060,109,117),(4,pf5 1060,117,133),(4,pf5 1060,133,165),(4,pf5 1060,165,Z),(4,pf5 2084,13,Z),(4,pf5 3108,13,Z),(4,pf5 4132,13,Z),(4,pf5 5156,13,Z),(4,pf5 6180,13,Z),(4,pf5 7204,13,Z),(4,pf5 8228,13,Z),(4,pf5 9252,13,Z),(4,pf5 10276,13,Z),(4,pf5 11300,13,Z),(4,pf5 12324,13,Z),(4,pf5 13348,13,Z),(4,pf12 1060,15,29),(4,pf12 1060,29,31),(4,pf12 1060,31,33),(4,pf12 1060,33,35),(4,pf12 1060,35,37)]
batch16 b401 [(4,pf12 1060,37,39),(4,pf12 1060,39,41)]
batch16 b402 [(4,pf12 1060,41,43),(4,pf12 1060,43,45),(4,pf12 1060,45,47)]
batch16 b403 [(4,pf12 1060,47,49),(4,pf12 1060,49,51),(4,pf12 1060,51,53),(4,pf12 1060,53,55)]
batch16 b404 [(4,pf12 1060,55,Z),(4,pf12 2084,15,Z),(4,pf12 3108,15,Z),(4,pf12 4132,15,Z),(4,pf12 5156,15,Z),(4,pf12 6180,15,Z),(4,pf12 7204,15,Z),(4,pf12 8228,15,Z),(4,pf12 9252,15,Z),(4,pf12 10276,15,Z),(4,pf12 11300,15,Z),(4,pf12 12324,15,Z),(5,pf4 36,15,17),(4,pf45 1060,19,21),(4,pf45 1060,21,23)]
batch16 b405 [(4,pf45 1060,23,25),(4,pf45 1060,25,27),(4,pf45 1060,27,29),(4,pf45 1060,29,31)]
batch16 b406 [(4,pf45 1060,31,Z)]
batch16 b407 [(4,pf45 2084,19,Z),(4,pf45 3108,19,Z),(4,pf45 4132,19,Z),(4,pf45 5156,19,Z),(4,pf45 6180,19,Z),(4,pf45 7204,19,Z),(4,pf45 8228,19,Z),(4,pf45 9252,19,Z),(4,pf45 10276,19,Z),(4,pf56 1060,21,23),(4,pf56 1060,23,25)]
batch16 b408 [(4,pf56 1060,25,Z)]
batch16 b409 [(4,pf56 2084,21,Z),(4,pf56 3108,21,Z),(4,pf56 4132,21,Z),(4,pf56 5156,21,Z),(4,pf56 6180,21,Z),(4,pf56 7204,21,Z),(4,pf56 8228,21,Z),(4,pf56 9252,21,Z),(4,pf56 10276,21,Z),(5,pf4 36,21,23)]
batch16 b410 [(5,pf4 36,23,25)]
batch16 b411 [(5,pf4 36,25,Z),(5,pf4 68,7,13),(4,pf12 1092,15,387),(4,pf12 1092,387,395),(4,pf12 1092,395,397),(3,pf74 33860,399,14143),(3,pf74 33860,14143,14655),(3,pf74 33860,14655,15167),(3,pf74 33860,15167,15679),(3,pf74 33860,15679,16191),(3,pf74 33860,16191,16703),(3,pf74 33860,16703,17215),(3,pf74 33860,17215,17727),(3,pf74 33860,17727,18239),(3,pf74 33860,18239,18751),(3,pf74 33860,18751,19263),(3,pf74 33860,19263,19775),(3,pf74 33860,19775,20287),(3,pf74 33860,20287,20799)]
batch16 b412 [(3,pf74 33860,20799,21311),(3,pf74 33860,21311,21823),(3,pf74 33860,21823,22335),(3,pf74 33860,22335,22847),(3,pf74 33860,22847,23359),(3,pf74 33860,23359,23871),(3,pf74 33860,23871,24383),(3,pf74 33860,24383,24895),(3,pf74 33860,24895,25407)]
batch16 b413 [(3,pf74 33860,25407,25919),(3,pf74 33860,25919,26431),(3,pf74 33860,26431,26943)]
batch16 b414 [(3,pf74 33860,26943,27455)]
batch16 b415 [(3,pf74 33860,27455,Z),(3,pf74 66628,399,Z),(3,pf74 99396,399,Z),(4,pf12 1092,399,403),(4,pf12 1092,403,419),(4,pf12 1092,419,421),(3,pf75 33860,423,4675),(3,pf75 33860,4675,4931),(3,pf75 33860,4931,4933),(2,pf76 1082436,4935,88797)]
batch16 b416 [(2,pf76 1082436,88797,96989),(2,pf76 1082436,96989,105181)]
batch16 b417 [(2,pf76 1082436,105181,113373),(2,pf76 1082436,113373,121565)]
batch16 b418 [(2,pf76 1082436,121565,Z),(3,pf75 33860,4935,4939),(3,pf75 33860,4939,4947),(3,pf75 33860,4947,4963),(3,pf75 33860,4963,4979),(3,pf75 33860,4979,4987),(3,pf75 33860,4987,4991),(3,pf75 33860,4991,4993),(2,pf77 1082436,4995,73009)]
batch16 b419 [(2,pf77 1082436,73009,81201),(2,pf77 1082436,81201,89393)]
batch16 b420 [(2,pf77 1082436,89393,97585),(2,pf77 1082436,97585,105777)]
batch16 b421 [(2,pf77 1082436,105777,113969),(2,pf77 1082436,113969,122161)]
batch16 b422 [(2,pf77 1082436,122161,Z),(3,pf75 33860,4995,5011),(2,pf78 1082436,5013,69365)]
batch16 b423 [(2,pf78 1082436,69365,77557),(2,pf78 1082436,77557,85749)]
batch16 b424 [(2,pf78 1082436,85749,93941),(2,pf78 1082436,93941,102133)]
batch16 b425 [(2,pf78 1082436,102133,110325),(2,pf78 1082436,110325,118517)]
batch16 b426 [(2,pf78 1082436,118517,Z),(3,pf75 33860,5013,5015),(3,pf75 33860,5015,5019),(3,pf75 33860,5019,5027),(3,pf75 33860,5027,5059),(3,pf75 33860,5059,5091),(3,pf75 33860,5091,5107),(2,pf79 1082436,5109,55045),(2,pf79 1082436,55045,63237)]
batch16 b427 [(2,pf79 1082436,63237,71429),(2,pf79 1082436,71429,79621)]
batch16 b428 [(2,pf79 1082436,79621,87813),(2,pf79 1082436,87813,96005)]
batch16 b429 [(2,pf79 1082436,96005,Z),(3,pf75 33860,5109,5111),(3,pf75 33860,5111,5115),(3,pf75 33860,5115,5123),(3,pf75 33860,5123,5155),(3,pf75 33860,5155,5163),(3,pf75 33860,5163,5167),(2,pf80 1082436,5169,48923),(2,pf80 1082436,48923,57115),(2,pf80 1082436,57115,65307)]
batch16 b430 [(2,pf80 1082436,65307,73499),(2,pf80 1082436,73499,81691)]
batch16 b431 [(2,pf80 1082436,81691,Z),(3,pf75 33860,5169,5171),(3,pf75 33860,5171,5187),(3,pf75 33860,5187,5219),(3,pf75 33860,5219,5227),(2,pf81 1082436,5229,44129),(2,pf81 1082436,44129,52321)]
batch16 b432 [(2,pf81 1082436,52321,60513),(2,pf81 1082436,60513,68705),(2,pf81 1082436,68705,76897)]
batch16 b433 [(2,pf81 1082436,76897,Z),(3,pf75 33860,5229,5231),(3,pf75 33860,5231,5235),(3,pf75 33860,5235,5251),(3,pf75 33860,5251,5267),(3,pf75 33860,5267,5275),(3,pf75 33860,5275,5279),(3,pf75 33860,5279,5281),(2,pf82 1082436,5283,40623),(2,pf82 1082436,40623,48815),(2,pf82 1082436,48815,57007),(2,pf82 1082436,57007,65199)]
batch16 b434 [(2,pf82 1082436,65199,Z),(3,pf75 33860,5283,5315),(3,pf75 33860,5315,5443),(3,pf75 33860,5443,5699)]
batch16 b435 [(3,pf75 33860,5699,5827)]
batch16 b436 [(3,pf75 33860,5827,5955)]
batch16 b437 [(3,pf75 33860,5955,6211)]
batch16 b438 [(3,pf75 33860,6211,6467)]
batch16 b439 [(3,pf75 33860,6467,6723)]
batch16 b440 [(3,pf75 33860,6723,7235),(3,pf75 33860,7235,7747)]
batch16 b441 [(3,pf75 33860,7747,8259),(3,pf75 33860,8259,8771)]
batch16 b442 [(3,pf75 33860,8771,9283)]
batch16 b443 [(3,pf75 33860,9283,Z),(3,pf75 66628,423,Z),(3,pf75 99396,423,Z),(4,pf12 1092,423,427),(4,pf12 1092,427,431),(4,pf12 1092,431,433),(3,pf83 33860,435,3577),(3,pf83 33860,3577,3641),(3,pf83 33860,3641,3673),(2,pf84 1082436,3675,134921)]
batch16 b444 [(2,pf84 1082436,134921,143113)]
batch16 b445 [(2,pf84 1082436,143113,Z),(3,pf83 33860,3675,3677),(3,pf83 33860,3677,3681),(3,pf83 33860,3681,3689),(3,pf83 33860,3689,3705),(3,pf83 33860,3705,3721),(3,pf83 33860,3721,3725),(3,pf83 33860,3725,3727),(2,pf85 1082436,3729,88065)]
batch16 b446 [(2,pf85 1082436,88065,96257),(2,pf85 1082436,96257,104449)]
batch16 b447 [(2,pf85 1082436,104449,112641),(2,pf85 1082436,112641,120833)]
batch16 b448 [(2,pf85 1082436,120833,129025),(2,pf85 1082436,129025,137217)]
batch16 b449 [(2,pf85 1082436,137217,Z),(3,pf83 33860,3729,3733),(2,pf86 1082436,3735,84843)]
batch16 b450 [(2,pf86 1082436,84843,93035),(2,pf86 1082436,93035,101227)]
batch16 b451 [(2,pf86 1082436,101227,109419),(2,pf86 1082436,109419,117611)]
batch16 b452 [(2,pf86 1082436,117611,125803),(2,pf86 1082436,125803,133995)]
batch16 b453 [(2,pf86 1082436,133995,142187)]
batch16 b454 [(2,pf86 1082436,142187,Z),(3,pf83 33860,3735,3737),(3,pf83 33860,3737,3769),(3,pf83 33860,3769,3833),(3,pf83 33860,3833,3897),(3,pf83 33860,3897,3929),(3,pf83 33860,3929,3931),(2,pf87 1082436,3933,39563),(2,pf87 1082436,39563,47755)]
batch16 b455 [(2,pf87 1082436,47755,Z),(3,pf83 33860,3933,3937)]
batch16 b456 [(3,pf83 33860,3937,3945),(3,pf83 33860,3945,3961)]
batch16 b457 [(3,pf83 33860,3961,4025),(3,pf83 33860,4025,4089)]
batch16 b458 [(3,pf83 33860,4089,4217)]
batch16 b459 [(3,pf83 33860,4217,4345)]
batch16 b460 [(3,pf83 33860,4345,4473)]
batch16 b461 [(3,pf83 33860,4473,4601)]
batch16 b462 [(3,pf83 33860,4601,5113)]
batch16 b463 [(3,pf83 33860,5113,5625)]
batch16 b464 [(3,pf83 33860,5625,6137),(3,pf83 33860,6137,6649)]
batch16 b465 [(3,pf83 33860,6649,Z),(3,pf83 66628,435,Z),(3,pf83 99396,435,Z),(4,pf12 1092,435,451),(4,pf12 1092,451,455),(4,pf12 1092,455,457),(3,pf88 33860,459,2497),(3,pf88 33860,2497,2529),(3,pf88 33860,2529,2545),(3,pf88 33860,2545,2549),(3,pf88 33860,2549,2551),(2,pf89 1082436,2553,114701)]
batch16 b466 [(2,pf89 1082436,114701,122893),(2,pf89 1082436,122893,131085)]
batch16 b467 [(2,pf89 1082436,131085,139277),(2,pf89 1082436,139277,147469)]
batch16 b468 [(2,pf89 1082436,147469,155661),(2,pf89 1082436,155661,163853)]
batch16 b469 [(2,pf89 1082436,163853,Z),(2,pf89 2131012,2553,Z),(3,pf88 33860,2553,2557),(2,pf90 1082436,2559,103759)]
batch16 b470 [(2,pf90 1082436,103759,111951),(2,pf90 1082436,111951,120143)]
batch16 b471 [(2,pf90 1082436,120143,128335),(2,pf90 1082436,128335,136527)]
batch16 b472 [(2,pf90 1082436,136527,144719),(2,pf90 1082436,144719,152911)]
batch16 b473 [(2,pf90 1082436,152911,161103),(2,pf90 1082436,161103,169295)]
batch16 b474 [(2,pf90 1082436,169295,Z),(2,pf90 2131012,2559,Z),(3,pf88 33860,2559,2561),(3,pf88 33860,2561,2593),(2,pf91 1082436,2595,66379)]
batch16 b475 [(2,pf91 1082436,66379,74571),(2,pf91 1082436,74571,82763)]
batch16 b476 [(2,pf91 1082436,82763,90955),(2,pf91 1082436,90955,99147)]
batch16 b477 [(2,pf91 1082436,99147,107339),(2,pf91 1082436,107339,115531)]
batch16 b478 [(2,pf91 1082436,115531,123723),(2,pf91 1082436,123723,Z),(2,pf91 2131012,2595,Z),(3,pf88 33860,2595,2597),(3,pf88 33860,2597,2601),(3,pf88 33860,2601,2609),(3,pf88 33860,2609,2617),(2,pf92 1082436,2619,53761),(2,pf92 1082436,53761,61953)]
batch16 b479 [(2,pf92 1082436,61953,70145),(2,pf92 1082436,70145,78337)]
batch16 b480 [(2,pf92 1082436,78337,86529),(2,pf92 1082436,86529,94721)]
batch16 b481 [(2,pf92 1082436,94721,Z),(2,pf92 2131012,2619,Z),(3,pf88 33860,2619,2621),(3,pf88 33860,2621,2625),(3,pf88 33860,2625,2641),(3,pf88 33860,2641,2645),(3,pf88 33860,2645,2647),(2,pf93 1082436,2649,43611),(2,pf93 1082436,43611,51803),(2,pf93 1082436,51803,59995)]
batch16 b482 [(2,pf93 1082436,59995,68187),(2,pf93 1082436,68187,76379)]
batch16 b483 [(2,pf93 1082436,76379,Z),(2,pf93 2131012,2649,Z),(3,pf88 33860,2649,2657)]
batch16 b484 [(3,pf88 33860,2657,2673)]
batch16 b485 [(3,pf88 33860,2673,2689)]
batch16 b486 [(3,pf88 33860,2689,2721),(3,pf88 33860,2721,2753)]
batch16 b487 [(3,pf88 33860,2753,2785),(3,pf88 33860,2785,2817)]
batch16 b488 [(3,pf88 33860,2817,2881)]
batch16 b489 [(3,pf88 33860,2881,3009)]
batch16 b490 [(3,pf88 33860,3009,3265)]
batch16 b491 [(3,pf88 33860,3265,3393)]
batch16 b492 [(3,pf88 33860,3393,3521),(3,pf88 33860,3521,4033)]
batch16 b493 [(3,pf88 33860,4033,4545)]
batch16 b494 [(3,pf88 33860,4545,5057),(3,pf88 33860,5057,Z)]
batch16 b495 [(3,pf88 66628,459,Z),(3,pf88 99396,459,Z),(4,pf12 1092,459,463),(3,pf94 33860,465,2331),(3,pf94 33860,2331,2363),(3,pf94 33860,2363,2371),(2,pf95 1082436,2373,137635),(2,pf95 1082436,137635,145827),(2,pf95 1082436,145827,154019)]
batch16 b496 [(2,pf95 1082436,154019,162211),(2,pf95 1082436,162211,170403)]
batch16 b497 [(2,pf95 1082436,170403,Z),(2,pf95 2131012,2373,Z),(3,pf94 33860,2373,2375),(3,pf94 33860,2375,2377),(2,pf96 1082436,2379,120051)]
batch16 b498 [(2,pf96 1082436,120051,128243),(2,pf96 1082436,128243,136435)]
batch16 b499 [(2,pf96 1082436,136435,144627),(2,pf96 1082436,144627,152819)]
batch16 b500 [(2,pf96 1082436,152819,161011),(2,pf96 1082436,161011,169203)]
batch16 b501 [(2,pf96 1082436,169203,Z),(2,pf96 2131012,2379,Z),(3,pf94 33860,2379,2383),(2,pf97 1082436,2385,106513)]
batch16 b502 [(2,pf97 1082436,106513,114705),(2,pf97 1082436,114705,122897)]
batch16 b503 [(2,pf97 1082436,122897,131089),(2,pf97 1082436,131089,139281)]
batch16 b504 [(2,pf97 1082436,139281,147473),(2,pf97 1082436,147473,155665)]
batch16 b505 [(2,pf97 1082436,155665,163857),(2,pf97 1082436,163857,172049)]
batch16 b506 [(2,pf97 1082436,172049,Z),(2,pf97 2131012,2385,Z),(3,pf94 33860,2385,2387),(3,pf94 33860,2387,2395),(3,pf94 33860,2395,2427),(3,pf94 33860,2427,2435),(3,pf94 33860,2435,2437),(2,pf98 1082436,2439,53525),(2,pf98 1082436,53525,61717)]
batch16 b507 [(2,pf98 1082436,61717,69909),(2,pf98 1082436,69909,78101)]
batch16 b508 [(2,pf98 1082436,78101,86293),(2,pf98 1082436,86293,94485)]
batch16 b509 [(2,pf98 1082436,94485,Z),(2,pf98 2131012,2439,Z),(3,pf94 33860,2439,2443),(3,pf94 33860,2443,2459),(3,pf94 33860,2459,2467),(2,pf99 1082436,2469,42245),(2,pf99 1082436,42245,50437),(2,pf99 1082436,50437,58629),(2,pf99 1082436,58629,66821)]
batch16 b510 [(2,pf99 1082436,66821,75013),(2,pf99 1082436,75013,Z),(2,pf99 2131012,2469,Z),(3,pf94 33860,2469,2471),(3,pf94 33860,2471,2473),(2,pf100 1082436,2475,40561)]
batch16 b511 [(2,pf100 1082436,40561,48753),(2,pf100 1082436,48753,56945),(2,pf100 1082436,56945,65137)]
batch16 b512 [(2,pf100 1082436,65137,Z),(2,pf100 2131012,2475,Z),(3,pf94 33860,2475,2491)]
batch16 b513 [(3,pf94 33860,2491,2523),(3,pf94 33860,2523,2587)]
batch16 b514 [(3,pf94 33860,2587,2651),(3,pf94 33860,2651,2715)]
batch16 b515 [(3,pf94 33860,2715,2843)]
batch16 b516 [(3,pf94 33860,2843,2971),(3,pf94 33860,2971,3099)]
batch16 b517 [(3,pf94 33860,3099,3355)]
batch16 b518 [(3,pf94 33860,3355,3611),(3,pf94 33860,3611,3867)]
batch16 b519 [(3,pf94 33860,3867,Z),(3,pf94 66628,465,Z),(3,pf94 99396,465,Z),(4,pf12 1092,465,467),(4,pf12 1092,467,483),(4,pf12 1092,483,487),(3,pf101 33860,489,1869),(3,pf101 33860,1869,1933),(2,pf102 1082436,1935,55685)]
batch16 b520 [(2,pf102 1082436,55685,63877),(2,pf102 1082436,63877,72069),(2,pf102 1082436,72069,80261)]
batch16 b521 [(2,pf102 1082436,80261,88453),(2,pf102 1082436,88453,96645)]
batch16 b522 [(2,pf102 1082436,96645,Z),(2,pf102 2131012,1935,Z),(3,pf101 33860,1935,1937),(3,pf101 33860,1937,1941),(3,pf101 33860,1941,1949),(3,pf101 33860,1949,1951),(2,pf103 1082436,1953,43997),(2,pf103 1082436,43997,52189),(2,pf103 1082436,52189,60381)]
batch16 b523 [(2,pf103 1082436,60381,68573),(2,pf103 1082436,68573,76765)]
batch16 b524 [(2,pf103 1082436,76765,Z),(2,pf103 2131012,1953,Z),(3,pf101 33860,1953,1957),(3,pf101 33860,1957,1965)]
batch16 b525 [(3,pf101 33860,1965,1997)]
batch16 b526 [(3,pf101 33860,1997,2125)]
batch16 b527 [(3,pf101 33860,2125,2253)]
batch16 b528 [(3,pf101 33860,2253,2381)]
batch16 b529 [(3,pf101 33860,2381,2637)]
batch16 b530 [(3,pf101 33860,2637,2893)]
batch16 b531 [(3,pf101 33860,2893,3405)]
batch16 b532 [(3,pf101 33860,3405,Z),(3,pf101 66628,489,Z),(3,pf101 99396,489,Z),(4,pf12 1092,489,491),(4,pf12 1092,491,499)]
batch16 b533 [(4,pf12 1092,499,515),(4,pf12 1092,515,523),(3,pf104 33860,525,1479),(3,pf104 33860,1479,1511),(3,pf104 33860,1511,1527),(3,pf104 33860,1527,1531),(2,pf105 1082436,1533,42987),(2,pf105 1082436,42987,51179),(2,pf105 1082436,51179,59371),(2,pf105 1082436,59371,67563),(2,pf105 1082436,67563,75755)]
batch16 b534 [(2,pf105 1082436,75755,Z),(2,pf105 2131012,1533,Z),(3,pf104 33860,1533,1535),(3,pf104 33860,1535,1543)]
batch16 b535 [(3,pf104 33860,1543,1575)]
batch16 b536 [(3,pf104 33860,1575,1607),(3,pf104 33860,1607,1735)]
batch16 b537 [(3,pf104 33860,1735,1863)]
batch16 b538 [(3,pf104 33860,1863,1991),(3,pf104 33860,1991,2247)]
batch16 b539 [(3,pf104 33860,2247,2503),(3,pf104 33860,2503,3015)]
batch16 b540 [(3,pf104 33860,3015,Z),(3,pf104 66628,525,Z),(3,pf104 99396,525,Z),(4,pf12 1092,525,527),(4,pf12 1092,527,531),(4,pf12 1092,531,539),(4,pf12 1092,539,541),(3,pf106 33860,543,1353),(3,pf106 33860,1353,1369),(3,pf106 33860,1369,1377),(3,pf106 33860,1377,1381),(2,pf107 1082436,1383,63035),(2,pf107 1082436,63035,71227)]
batch16 b541 [(2,pf107 1082436,71227,79419),(2,pf107 1082436,79419,87611)]
batch16 b542 [(2,pf107 1082436,87611,95803),(2,pf107 1082436,95803,103995)]
batch16 b543 [(2,pf107 1082436,103995,112187)]
batch16 b544 [(2,pf107 1082436,112187,Z),(2,pf107 2131012,1383,Z),(3,pf106 33860,1383,1385),(3,pf106 33860,1385,1417)]
batch16 b545 [(3,pf106 33860,1417,1481)]
batch16 b546 [(3,pf106 33860,1481,1609)]
batch16 b547 [(3,pf106 33860,1609,1865)]
batch16 b548 [(3,pf106 33860,1865,2121)]
batch16 b549 [(3,pf106 33860,2121,2377)]
batch16 b550 [(3,pf106 33860,2377,Z),(3,pf106 66628,543,Z),(3,pf106 99396,543,Z),(4,pf12 1092,543,547),(3,pf108 33860,549,1317),(3,pf108 33860,1317,1325),(3,pf108 33860,1325,1327),(2,pf109 1082436,1329,150203)]
batch16 b551 [(2,pf109 1082436,150203,158395),(2,pf109 1082436,158395,166587)]
batch16 b552 [(2,pf109 1082436,166587,174779),(2,pf109 1082436,174779,182971)]
batch16 b553 [(2,pf109 1082436,182971,191163),(2,pf109 1082436,191163,199355)]
batch16 b554 [(2,pf109 1082436,199355,207547),(2,pf109 1082436,207547,215739)]
batch16 b555 [(2,pf109 1082436,215739,Z),(2,pf109 2131012,1329,Z),(3,pf108 33860,1329,1333),(3,pf108 33860,1333,1349),(3,pf108 33860,1349,1381)]
batch16 b556 [(3,pf108 33860,1381,1445)]
batch16 b557 [(3,pf108 33860,1445,1573)]
batch16 b558 [(3,pf108 33860,1573,1829)]
batch16 b559 [(3,pf108 33860,1829,2085),(3,pf108 33860,2085,2341)]
batch16 b560 [(3,pf108 33860,2341,2853),(3,pf108 33860,2853,Z)]
batch16 b561 [(3,pf108 66628,549,Z),(3,pf108 99396,549,Z),(4,pf12 1092,549,551),(4,pf12 1092,551,555),(4,pf12 1092,555,563),(4,pf12 1092,563,571),(4,pf12 1092,571,575),(4,pf12 1092,575,577),(3,pf110 33860,579,1171),(3,pf110 33860,1171,1187),(3,pf110 33860,1187,1195),(3,pf110 33860,1195,1199),(3,pf110 33860,1199,1201),(2,pf111 1082436,1203,44361),(2,pf111 1082436,44361,52553),(2,pf111 1082436,52553,60745),(2,pf111 1082436,60745,68937),(2,pf111 1082436,68937,77129)]
batch16 b562 [(2,pf111 1082436,77129,Z),(2,pf111 2131012,1203,Z)]
batch16 b563 [(3,pf110 33860,1203,1235)]
batch16 b564 [(3,pf110 33860,1235,1299),(3,pf110 33860,1299,1427)]
batch16 b565 [(3,pf110 33860,1427,1683)]
batch16 b566 [(3,pf110 33860,1683,1939),(3,pf110 33860,1939,2195)]
batch16 b567 [(3,pf110 33860,2195,Z),(3,pf110 66628,579,Z),(3,pf110 99396,579,Z),(4,pf12 1092,579,595),(4,pf12 1092,595,599),(4,pf12 1092,599,601),(3,pf112 33860,603,1083)]
batch16 b568 [(3,pf112 33860,1083,1091),(3,pf112 33860,1091,1093),(2,pf113 1082436,1095,106019)]
batch16 b569 [(2,pf113 1082436,106019,114211),(2,pf113 1082436,114211,122403)]
batch16 b570 [(2,pf113 1082436,122403,130595),(2,pf113 1082436,130595,138787)]
batch16 b571 [(2,pf113 1082436,138787,146979),(2,pf113 1082436,146979,155171)]
batch16 b572 [(2,pf113 1082436,155171,163363),(2,pf113 1082436,163363,171555)]
batch16 b573 [(2,pf113 1082436,171555,179747),(2,pf113 1082436,179747,187939)]
batch16 b574 [(2,pf113 1082436,187939,196131)]
batch16 b575 [(2,pf113 1082436,196131,Z),(2,pf113 2131012,1095,Z),(3,pf112 33860,1095,1099),(3,pf112 33860,1099,1115)]
batch16 b576 [(3,pf112 33860,1115,1147),(3,pf112 33860,1147,1211)]
batch16 b577 [(3,pf112 33860,1211,1339)]
batch16 b578 [(3,pf112 33860,1339,1595),(3,pf112 33860,1595,1851)]
batch16 b579 [(3,pf112 33860,1851,2107)]
batch16 b580 [(3,pf112 33860,2107,Z),(3,pf112 66628,603,Z),(4,pf12 1092,603,607),(3,pf114 33860,609,1063),(3,pf114 33860,1063,1079),(3,pf114 33860,1079,1087),(2,pf115 1082436,1089,48063),(2,pf115 1082436,48063,56255),(2,pf115 1082436,56255,64447)]
batch16 b581 [(2,pf115 1082436,64447,72639),(2,pf115 1082436,72639,80831)]
batch16 b582 [(2,pf115 1082436,80831,Z),(2,pf115 2131012,1089,Z),(3,pf114 33860,1089,1091)]
batch16 b583 [(3,pf114 33860,1091,1095)]
batch16 b584 [(3,pf114 33860,1095,1127),(3,pf114 33860,1127,1191),(3,pf114 33860,1191,1319)]
batch16 b585 [(3,pf114 33860,1319,1575)]
batch16 b586 [(3,pf114 33860,1575,2087)]
batch16 b587 [(3,pf114 33860,2087,Z),(3,pf114 66628,609,Z),(4,pf12 1092,609,611),(4,pf12 1092,611,613),(3,pf116 33860,615,1047),(3,pf116 33860,1047,1051),(2,pf117 1082436,1053,184393)]
batch16 b588 [(2,pf117 1082436,184393,192585),(2,pf117 1082436,192585,200777)]
batch16 b589 [(2,pf117 1082436,200777,208969),(2,pf117 1082436,208969,217161)]
batch16 b590 [(2,pf117 1082436,217161,225353),(2,pf117 1082436,225353,233545)]
batch16 b591 [(2,pf117 1082436,233545,Z),(2,pf117 2131012,1053,Z),(3,pf116 33860,1053,1055),(3,pf116 33860,1055,1063),(2,pf118 1082436,1065,61905),(2,pf118 1082436,61905,70097)]
batch16 b592 [(2,pf118 1082436,70097,78289),(2,pf118 1082436,78289,86481)]
batch16 b593 [(2,pf118 1082436,86481,94673),(2,pf118 1082436,94673,102865)]
batch16 b594 [(2,pf118 1082436,102865,111057)]
batch16 b595 [(2,pf118 1082436,111057,Z),(2,pf118 2131012,1065,Z),(3,pf116 33860,1065,1067),(3,pf116 33860,1067,1071),(3,pf116 33860,1071,1079)]
batch16 b596 [(3,pf116 33860,1079,1111),(3,pf116 33860,1111,1175)]
batch16 b597 [(3,pf116 33860,1175,1303)]
batch16 b598 [(3,pf116 33860,1303,1559)]
batch16 b599 [(3,pf116 33860,1559,1815),(3,pf116 33860,1815,2071)]
batch16 b600 [(3,pf116 33860,2071,Z),(3,pf116 66628,615,Z),(4,pf12 1092,615,619),(4,pf12 1092,619,627),(4,pf12 1092,627,631),(3,pf119 33860,633,997),(3,pf119 33860,997,1013),(3,pf119 33860,1013,1021),(2,pf120 1082436,1023,41747),(2,pf120 1082436,41747,49939),(2,pf120 1082436,49939,58131),(2,pf120 1082436,58131,66323)]
batch16 b601 [(2,pf120 1082436,66323,74515),(2,pf120 1082436,74515,Z),(2,pf120 2131012,1023,Z),(3,pf119 33860,1023,1025),(3,pf119 33860,1025,1029)]
batch16 b602 [(3,pf119 33860,1029,1061),(3,pf119 33860,1061,1125)]
batch16 b603 [(3,pf119 33860,1125,1253),(3,pf119 33860,1253,1509)]
batch16 b604 [(3,pf119 33860,1509,1765)]
batch16 b605 [(3,pf119 33860,1765,2021)]
batch16 b606 [(3,pf119 33860,2021,Z),(3,pf119 66628,633,Z),(4,pf12 1092,633,635),(4,pf12 1092,635,643),(3,pf121 33860,645,969),(3,pf121 33860,969,985),(3,pf121 33860,985,989),(3,pf121 33860,989,991),(2,pf122 1082436,993,41907),(2,pf122 1082436,41907,50099),(2,pf122 1082436,50099,58291),(2,pf122 1082436,58291,66483)]
batch16 b607 [(2,pf122 1082436,66483,74675),(2,pf122 1082436,74675,Z),(2,pf122 2131012,993,Z)]
batch16 b608 [(3,pf121 33860,993,1001),(3,pf121 33860,1001,1033)]
batch16 b609 [(3,pf121 33860,1033,1097),(3,pf121 33860,1097,1225)]
batch16 b610 [(3,pf121 33860,1225,1481),(3,pf121 33860,1481,1737)]
batch16 b611 [(3,pf121 33860,1737,1993)]
batch16 b612 [(3,pf121 33860,1993,Z),(3,pf121 66628,645,Z),(4,pf12 1092,645,647),(4,pf12 1092,647,651),(4,pf12 1092,651,659),(4,pf12 1092,659,661),(3,pf123 33860,663,931),(3,pf123 33860,931,935),(3,pf123 33860,935,937),(2,pf124 1082436,939,124147)]
batch16 b613 [(2,pf124 1082436,124147,132339),(2,pf124 1082436,132339,140531)]
batch16 b614 [(2,pf124 1082436,140531,148723),(2,pf124 1082436,148723,156915)]
batch16 b615 [(2,pf124 1082436,156915,165107),(2,pf124 1082436,165107,173299)]
batch16 b616 [(2,pf124 1082436,173299,181491),(2,pf124 1082436,181491,189683)]
batch16 b617 [(2,pf124 1082436,189683,197875),(2,pf124 1082436,197875,206067)]
batch16 b618 [(2,pf124 1082436,206067,214259),(2,pf124 1082436,214259,222451)]
batch16 b619 [(2,pf124 1082436,222451,230643),(2,pf124 1082436,230643,238835)]
batch16 b620 [(2,pf124 1082436,238835,Z),(2,pf124 2131012,939,Z),(3,pf123 33860,939,947),(3,pf123 33860,947,963),(3,pf123 33860,963,995)]
batch16 b621 [(3,pf123 33860,995,1059),(3,pf123 33860,1059,1187)]
batch16 b622 [(3,pf123 33860,1187,1443),(3,pf123 33860,1443,1699)]
batch16 b623 [(3,pf123 33860,1699,1955),(3,pf123 33860,1955,Z),(3,pf123 66628,663,Z),(4,pf12 1092,663,667),(4,pf12 1092,667,671),(4,pf12 1092,671,673),(3,pf125 33860,675,909)]
batch16 b624 [(3,pf125 33860,909,1037)]
batch16 b625 [(3,pf125 33860,1037,1165),(3,pf125 33860,1165,1421)]
batch16 b626 [(3,pf125 33860,1421,1677),(3,pf125 33860,1677,1933)]
batch16 b627 [(3,pf125 33860,1933,Z),(3,pf125 66628,675,Z),(4,pf12 1092,675,691),(3,pf126 33860,693,877)]
batch16 b628 [(3,pf126 33860,877,1005)]
batch16 b629 [(3,pf126 33860,1005,1133),(3,pf126 33860,1133,1389)]
batch16 b630 [(3,pf126 33860,1389,1645),(3,pf126 33860,1645,1901)]
batch16 b631 [(3,pf126 33860,1901,Z),(3,pf126 66628,693,Z),(4,pf12 1092,693,695),(4,pf12 1092,695,699),(4,pf12 1092,699,707),(4,pf12 1092,707,723),(4,pf12 1092,723,731),(4,pf12 1092,731,733),(3,pf127 33860,735,819),(3,pf127 33860,819,823),(2,pf128 1082436,825,113871),(2,pf128 1082436,113871,122063)]
batch16 b632 [(2,pf128 1082436,122063,130255),(2,pf128 1082436,130255,138447)]
batch16 b633 [(2,pf128 1082436,138447,146639),(2,pf128 1082436,146639,154831)]
batch16 b634 [(2,pf128 1082436,154831,163023),(2,pf128 1082436,163023,171215)]
batch16 b635 [(2,pf128 1082436,171215,179407),(2,pf128 1082436,179407,187599)]
batch16 b636 [(2,pf128 1082436,187599,195791),(2,pf128 1082436,195791,203983)]
batch16 b637 [(2,pf128 1082436,203983,212175)]
batch16 b638 [(2,pf128 1082436,212175,Z),(2,pf128 2131012,825,Z),(3,pf127 33860,825,827),(3,pf127 33860,827,835),(3,pf127 33860,835,851)]
batch16 b639 [(3,pf127 33860,851,883),(3,pf127 33860,883,947),(3,pf127 33860,947,1075)]
batch16 b640 [(3,pf127 33860,1075,1331)]
batch16 b641 [(3,pf127 33860,1331,1843)]
batch16 b642 [(3,pf127 33860,1843,Z),(3,pf127 66628,735,Z),(4,pf12 1092,735,739),(4,pf12 1092,739,747),(4,pf12 1092,747,751),(3,pf129 33860,753,797),(3,pf129 33860,797,805),(3,pf129 33860,805,809),(3,pf129 33860,809,811),(2,pf130 1082436,813,42591),(2,pf130 1082436,42591,50783),(2,pf130 1082436,50783,58975),(2,pf130 1082436,58975,67167)]
batch16 b643 [(2,pf130 1082436,67167,75359),(2,pf130 1082436,75359,Z),(2,pf130 2131012,813,Z)]
batch16 b644 [(3,pf129 33860,813,829),(3,pf129 33860,829,861),(3,pf129 33860,861,925),(3,pf129 33860,925,1053)]
batch16 b645 [(3,pf129 33860,1053,1309)]
batch16 b646 [(3,pf129 33860,1309,1821)]
batch16 b647 [(3,pf129 33860,1821,Z),(3,pf129 66628,753,Z),(4,pf12 1092,753,755),(4,pf12 1092,755,757),(3,pf131 33860,759,791),(3,pf131 33860,791,919)]
batch16 b648 [(3,pf131 33860,919,1047),(3,pf131 33860,1047,1303)]
batch16 b649 [(3,pf131 33860,1303,1815)]
batch16 b650 [(3,pf131 33860,1815,Z),(3,pf131 66628,759,Z),(4,pf12 1092,759,763),(4,pf12 1092,763,771),(4,pf12 1092,771,787),(3,pf132 33860,789,1045)]
batch16 b651 [(3,pf132 33860,1045,1301)]
batch16 b652 [(3,pf132 33860,1301,1813),(3,pf132 33860,1813,Z),(3,pf132 66628,789,Z),(4,pf12 1092,789,791),(4,pf12 1092,791,795),(4,pf12 1092,795,803),(4,pf12 1092,803,811)]
batch16 b653 [(3,pf133 33860,813,1069)]
batch16 b654 [(3,pf133 33860,1069,1325)]
batch16 b655 [(3,pf133 33860,1325,Z),(3,pf133 66628,813,Z),(4,pf12 1092,813,815),(4,pf12 1092,815,819),(4,pf12 1092,819,823)]
batch16 b656 [(3,pf134 33860,825,1081)]
batch16 b657 [(3,pf134 33860,1081,1337)]
batch16 b658 [(3,pf134 33860,1337,Z),(3,pf134 66628,825,Z),(4,pf12 1092,825,827),(4,pf12 1092,827,835),(4,pf12 1092,835,851),(4,pf12 1092,851,853)]
batch16 b659 [(3,pf135 33860,855,1111)]
batch16 b660 [(3,pf135 33860,1111,1367),(3,pf135 33860,1367,Z),(3,pf135 66628,855,Z),(4,pf12 1092,855,859),(4,pf12 1092,859,867),(4,pf12 1092,867,875),(4,pf12 1092,875,877)]
batch16 b661 [(3,pf136 33860,879,1135)]
batch16 b662 [(3,pf136 33860,1135,1391),(3,pf136 33860,1391,Z),(3,pf136 66628,879,Z),(4,pf12 1092,879,883),(4,pf12 1092,883,899),(4,pf12 1092,899,907)]
batch16 b663 [(3,pf137 33860,909,1165),(3,pf137 33860,1165,1421)]
batch16 b664 [(3,pf137 33860,1421,Z),(3,pf137 66628,909,Z),(4,pf12 1092,909,911),(4,pf12 1092,911,915),(4,pf12 1092,915,931),(4,pf12 1092,931,935),(4,pf12 1092,935,937),(3,pf138 33860,939,1195)]
batch16 b665 [(3,pf138 33860,1195,1451),(3,pf138 33860,1451,Z),(3,pf138 66628,939,Z),(4,pf12 1092,939,947),(4,pf12 1092,947,963),(4,pf12 1092,963,967)]
batch16 b666 [(3,pf139 33860,969,1225),(3,pf139 33860,1225,1481)]
batch16 b667 [(3,pf139 33860,1481,Z),(3,pf139 66628,969,Z),(4,pf12 1092,969,971),(4,pf12 1092,971,979),(4,pf12 1092,979,987),(4,pf12 1092,987,991)]
batch16 b668 [(3,pf140 33860,993,1505),(3,pf140 33860,1505,Z),(3,pf140 66628,993,Z),(4,pf12 1092,993,995)]
batch16 b669 [(4,pf12 1092,995,1011)]
batch16 b670 [(4,pf12 1092,1011,1027)]
batch16 b671 [(4,pf12 1092,1027,1043)]
batch16 b672 [(4,pf12 1092,1043,1059)]
batch16 b673 [(4,pf12 1092,1059,1075),(4,pf12 1092,1075,1091)]
batch16 b674 [(4,pf12 1092,1091,1123),(4,pf12 1092,1123,1155)]
batch16 b675 [(4,pf12 1092,1155,1219)]
batch16 b676 [(4,pf12 1092,1219,Z),(5,pf4 68,15,17),(4,pf45 1092,19,Z),(4,pf45 2116,19,61),(4,pf45 2116,61,63),(4,pf45 2116,63,65),(4,pf45 2116,65,67),(4,pf45 2116,67,69),(4,pf45 2116,69,71),(4,pf45 2116,71,73)]
batch16 b677 [(4,pf45 2116,73,75),(4,pf45 2116,75,77),(4,pf45 2116,77,79),(4,pf45 2116,79,81),(4,pf45 2116,81,83),(4,pf45 2116,83,85),(4,pf45 2116,85,87),(4,pf45 2116,87,89),(4,pf45 2116,89,91),(4,pf45 2116,91,93),(4,pf45 2116,93,95),(4,pf45 2116,95,97)]
batch16 b678 [(4,pf45 2116,97,99),(4,pf45 2116,99,101),(4,pf45 2116,101,103),(3,pf141 34884,105,151),(2,pf142 1083460,153,92975),(2,pf142 1083460,92975,101167)]
batch16 b679 [(2,pf142 1083460,101167,109359),(2,pf142 1083460,109359,117551)]
batch16 b680 [(2,pf142 1083460,117551,125743),(2,pf142 1083460,125743,133935)]
batch16 b681 [(2,pf142 1083460,133935,142127),(2,pf142 1083460,142127,150319)]
batch16 b682 [(2,pf142 1083460,150319,158511),(2,pf142 1083460,158511,166703)]
batch16 b683 [(2,pf142 1083460,166703,174895)]
batch16 b684 [(2,pf142 1083460,174895,Z),(3,pf141 34884,153,155),(3,pf141 34884,155,159),(3,pf141 34884,159,167),(3,pf141 34884,167,183),(3,pf141 34884,183,215),(3,pf141 34884,215,279),(3,pf141 34884,279,407),(3,pf141 34884,407,663),(3,pf141 34884,663,Z),(3,pf141 67652,105,Z),(3,pf141 100420,105,Z),(3,pf141 133188,105,Z),(4,pf45 2116,105,109),(4,pf45 2116,109,117)]
batch16 b685 [(4,pf45 2116,117,133),(4,pf45 2116,133,165),(4,pf45 2116,165,Z),(4,pf45 3140,19,Z),(4,pf45 4164,19,Z),(4,pf45 5188,19,Z),(4,pf45 6212,19,Z),(4,pf45 7236,19,Z),(4,pf45 8260,19,Z),(4,pf45 9284,19,Z),(4,pf45 10308,19,Z),(5,pf4 68,19,21),(5,pf4 68,21,23)]
batch16 b686 [(4,pf57 1092,25,Z)]
batch16 b687 [(4,pf57 2116,25,Z),(4,pf57 3140,25,Z),(4,pf57 4164,25,Z),(4,pf57 5188,25,Z),(4,pf57 6212,25,Z),(4,pf57 7236,25,Z),(4,pf57 8260,25,Z),(5,pf4 68,25,27),(5,pf4 68,27,29)]
batch16 b688 [(4,pf143 1092,31,Z)]
batch16 b689 [(4,pf143 2116,31,Z),(4,pf143 3140,31,Z),(4,pf143 4164,31,Z),(4,pf143 5188,31,Z),(4,pf143 6212,31,Z),(4,pf143 7236,31,Z),(5,pf4 68,31,33)]
batch16 b690 [(5,pf4 68,33,Z),(5,pf4 100,7,Z),(5,pf4 132,7,15),(5,pf4 132,15,17)]
batch16 b691 [(5,pf4 132,17,19)]
batch16 b692 [(5,pf4 132,19,Z),(5,pf4 164,7,Z)]
batch16 b693 [(5,pf4 196,7,Z),(5,pf4 228,7,Z),(5,pf4 260,7,Z),(5,pf4 292,7,Z),(5,pf4 324,7,Z),(5,pf4 356,7,Z),(5,pf4 388,7,Z),(5,pf4 420,7,Z),(5,pf4 452,7,Z),(5,pf4 484,7,Z),(5,pf4 516,7,Z),(5,pf4 548,7,Z),(5,pf4 580,7,Z),(5,pf4 612,7,Z)]
batch8 b694 [(4,pf16 1060,19,21)]
batch8 b695 [(4,pf16 1060,21,Z)]
batch8 b696 [(4,pf16 2084,13,Z),(4,pf16 3108,13,Z),(4,pf16 4132,13,Z),(4,pf16 5156,13,Z),(4,pf16 6180,13,Z),(4,pf16 7204,13,Z),(4,pf16 8228,13,Z),(4,pf16 9252,13,Z),(4,pf16 10276,13,Z),(4,pf16 11300,13,Z),(4,pf16 12324,13,Z),(4,pf65 1060,15,17)]
batch8 b697 [(4,pf65 1060,17,19)]
batch8 b698 [(4,pf65 1060,19,Z),(4,pf65 2084,15,17),(4,pf65 2084,17,19)]
batch8 b699 [(4,pf65 2084,19,Z),(4,pf65 3108,15,Z)]
batch8 b700 [(4,pf65 4132,15,Z),(4,pf65 5156,15,Z),(4,pf65 6180,15,Z),(4,pf65 7204,15,Z),(4,pf65 8228,15,Z),(4,pf65 9252,15,Z),(4,pf65 10276,15,Z),(4,pf65 11300,15,Z),(5,pf14 36,15,17),(5,pf14 36,17,19)]
batch8 b701 [(5,pf14 36,19,Z),(5,pf14 68,9,11),(4,pf16 1092,13,19),(4,pf16 1092,19,21),(4,pf16 1092,21,23),(4,pf16 1092,23,25)]
batch8 b702 [(4,pf16 1092,25,Z),(4,pf16 2116,13,Z),(4,pf16 3140,13,Z),(4,pf16 4164,13,Z),(4,pf16 5188,13,Z),(4,pf16 6212,13,Z),(4,pf16 7236,13,Z),(4,pf16 8260,13,Z),(4,pf16 9284,13,Z),(4,pf16 10308,13,Z),(4,pf16 11332,13,Z),(4,pf16 12356,13,Z),(4,pf65 1092,15,17)]
batch8 b703 [(4,pf65 1092,17,19),(4,pf65 1092,19,Z)]
batch8 b704 [(4,pf65 2116,15,Z),(4,pf65 3140,15,Z),(4,pf65 4164,15,Z),(4,pf65 5188,15,Z),(4,pf65 6212,15,Z),(4,pf65 7236,15,Z),(4,pf65 8260,15,Z),(4,pf65 9284,15,Z),(4,pf65 10308,15,Z),(4,pf65 11332,15,Z),(5,pf14 68,15,17)]
batch8 b705 [(5,pf14 68,17,19),(5,pf14 68,19,Z),(5,pf14 100,9,11)]
batch8 b706 [(5,pf14 100,11,13),(4,pf65 1124,15,Z)]
batch8 b707 [(4,pf65 2148,15,Z),(4,pf65 3172,15,Z),(4,pf65 4196,15,Z),(4,pf65 5220,15,Z),(4,pf65 6244,15,Z),(4,pf65 7268,15,Z),(4,pf65 8292,15,Z),(4,pf65 9316,15,Z),(4,pf65 10340,15,Z),(5,pf14 100,15,17)]
batch8 b708 [(4,pf71 1124,19,Z),(4,pf71 2148,19,Z),(4,pf71 3172,19,Z),(4,pf71 4196,19,Z),(4,pf71 5220,19,Z),(4,pf71 6244,19,Z),(4,pf71 7268,19,Z),(4,pf71 8292,19,Z),(4,pf71 9316,19,Z),(5,pf14 100,19,Z),(5,pf14 132,9,11),(5,pf14 132,11,13),(4,pf65 1156,15,Z)]
batch8 b709 [(4,pf65 2180,15,Z),(4,pf65 3204,15,Z),(4,pf65 4228,15,Z),(4,pf65 5252,15,Z),(4,pf65 6276,15,Z),(4,pf65 7300,15,Z),(4,pf65 8324,15,Z),(4,pf65 9348,15,Z),(5,pf14 132,15,17)]
batch8 b710 [(5,pf14 132,17,19),(5,pf14 132,19,Z)]
batch8 b711 [(5,pf14 164,9,Z)]
batch8 b712 [(5,pf14 196,9,Z),(5,pf14 228,9,Z),(5,pf14 260,9,Z),(5,pf14 292,9,Z),(5,pf14 324,9,Z),(5,pf14 356,9,Z),(5,pf14 388,9,Z),(5,pf14 420,9,Z),(5,pf14 452,9,Z),(5,pf14 484,9,Z),(5,pf14 516,9,Z)]
batch8 b713 [(6,pf15 4,9,13),(6,pf15 4,13,17),(6,pf15 4,17,Z),(6,pf15 31,5,7),(6,pf15 31,7,9),(6,pf15 31,9,13),(6,pf15 31,13,17),(6,pf15 31,17,Z),(6,pf15 30,5,7),(6,pf15 30,7,9),(6,pf15 30,9,13),(6,pf15 30,13,17),(6,pf15 30,17,Z),(6,pf15 29,5,7),(6,pf15 29,7,9),(6,pf15 29,9,13),(6,pf15 29,13,17),(6,pf15 29,17,Z),(6,pf15 28,5,7),(6,pf15 28,7,9),(6,pf15 28,9,13),(6,pf15 28,13,17),(6,pf15 28,17,Z),(6,pf15 27,5,7),(6,pf15 27,7,9),(6,pf15 27,9,13),(6,pf15 27,13,17),(6,pf15 27,17,Z),(6,pf15 26,5,7),(6,pf15 26,7,9),(6,pf15 26,9,13),(6,pf15 26,13,17),(6,pf15 26,17,Z),(6,pf15 25,5,7),(6,pf15 25,7,9),(6,pf15 25,9,13),(6,pf15 25,13,17),(6,pf15 25,17,Z),(6,pf15 24,5,7),(6,pf15 24,7,9)]
batch8 b714 [(6,pf15 24,9,13),(6,pf15 24,13,17),(6,pf15 24,17,Z),(6,pf15 23,5,7),(6,pf15 23,7,9),(6,pf15 23,9,13),(6,pf15 23,13,17),(6,pf15 23,17,Z),(6,pf15 22,5,7),(6,pf15 22,7,9),(6,pf15 22,9,13),(6,pf15 22,13,17),(6,pf15 22,17,Z),(6,pf15 21,5,7),(6,pf15 21,7,9),(6,pf15 21,9,13),(6,pf15 21,13,17),(6,pf15 21,17,Z),(6,pf15 20,5,7),(6,pf15 20,7,9),(6,pf15 20,9,13),(6,pf15 20,13,17),(6,pf15 20,17,Z),(6,pf15 19,5,7),(6,pf15 19,7,9),(6,pf15 19,9,13),(6,pf15 19,13,17),(6,pf15 19,17,Z),(6,pf15 18,5,7),(6,pf15 18,7,9),(6,pf15 18,9,13),(6,pf15 18,13,17),(6,pf15 18,17,Z),(6,pf15 17,5,7),(6,pf15 17,7,9),(6,pf15 17,9,13),(6,pf15 17,13,17),(6,pf15 17,17,Z),(6,pf15 16,5,7),(6,pf15 16,7,9)]
batch8 b715 [(6,pf15 16,9,13),(6,pf15 16,13,17),(6,pf15 16,17,Z),(6,pf15 15,5,7),(6,pf15 15,7,9),(6,pf15 15,9,13),(6,pf15 15,13,17),(6,pf15 15,17,Z),(6,pf15 14,5,7),(6,pf15 14,7,9),(6,pf15 14,9,13),(6,pf15 14,13,17),(6,pf15 14,17,Z),(6,pf15 13,5,7),(6,pf15 13,7,9),(6,pf15 13,9,13),(6,pf15 13,13,17),(6,pf15 13,17,Z),(6,pf15 12,5,7)]
batch8 b716 [(6,pf15 12,7,9),(6,pf15 12,9,13),(6,pf15 12,13,17),(6,pf15 12,17,Z),(6,pf15 11,5,7)]
batch8 b717 [(6,pf15 11,7,9),(6,pf15 11,9,13),(6,pf15 11,13,17),(6,pf15 11,17,Z),(6,pf15 10,5,7)]
batch8 b718 [(5,pf14 42,9,Z)]
batch8 b719 [(5,pf14 74,9,Z)]
batch8 b720 [(5,pf14 106,9,Z),(5,pf14 138,9,Z),(5,pf14 170,9,Z),(5,pf14 202,9,Z),(5,pf14 234,9,Z),(5,pf14 266,9,Z),(5,pf14 298,9,Z),(5,pf14 330,9,Z),(5,pf14 362,9,Z),(5,pf14 394,9,Z),(6,pf15 10,9,13),(6,pf15 10,13,17),(6,pf15 10,17,Z)]
batch8 b721 [(6,pf15 9,5,7),(5,pf14 41,9,Z)]
batch8 b722 [(5,pf14 73,9,Z)]
batch8 b723 [(5,pf14 105,9,Z),(5,pf14 137,9,Z)]
batch8 b724 [(5,pf14 169,9,Z),(5,pf14 201,9,Z),(5,pf14 233,9,Z),(5,pf14 265,9,Z),(5,pf14 297,9,Z),(5,pf14 329,9,Z),(5,pf14 361,9,Z),(5,pf14 393,9,Z),(5,pf14 425,9,Z),(6,pf15 9,9,13),(6,pf15 9,13,17),(6,pf15 9,17,Z),(6,pf15 8,5,7),(5,pf14 40,9,11)]
batch8 b725 [(5,pf14 40,11,13)]
batch8 b726 [(5,pf14 40,13,Z),(5,pf14 72,9,11),(4,pf16 1096,13,Z),(4,pf16 2120,13,Z),(4,pf16 3144,13,Z),(4,pf16 4168,13,Z),(4,pf16 5192,13,Z),(4,pf16 6216,13,Z),(4,pf16 7240,13,Z),(4,pf16 8264,13,Z),(4,pf16 9288,13,Z),(4,pf16 10312,13,Z),(5,pf14 72,13,Z),(5,pf14 104,9,11),(4,pf16 1128,13,Z),(4,pf16 2152,13,Z),(4,pf16 3176,13,Z),(4,pf16 4200,13,Z),(4,pf16 5224,13,Z),(4,pf16 6248,13,Z),(4,pf16 7272,13,Z),(4,pf16 8296,13,Z),(4,pf16 9320,13,Z)]
batch8 b727 [(5,pf14 104,13,Z),(5,pf14 136,9,Z),(5,pf14 168,9,Z),(5,pf14 200,9,Z),(5,pf14 232,9,Z),(5,pf14 264,9,Z),(5,pf14 296,9,Z),(5,pf14 328,9,Z),(5,pf14 360,9,Z),(5,pf14 392,9,Z),(5,pf14 424,9,Z)]
batch8 b728 [(6,pf15 8,9,13),(6,pf15 8,13,17),(6,pf15 8,17,Z),(6,pf15 7,5,7),(5,pf14 39,9,11),(4,pf16 1063,13,15),(4,pf16 1063,15,17)]
batch8 b729 [(4,pf16 1063,17,19)]
batch8 b730 [(4,pf16 1063,19,Z),(4,pf16 2087,13,Z),(4,pf16 3111,13,Z),(4,pf16 4135,13,Z),(4,pf16 5159,13,Z),(4,pf16 6183,13,Z),(4,pf16 7207,13,Z),(4,pf16 8231,13,Z),(4,pf16 9255,13,Z),(4,pf16 10279,13,Z),(4,pf16 11303,13,Z)]
batch8 b731 [(4,pf65 1063,15,Z),(4,pf65 2087,15,Z),(4,pf65 3111,15,Z),(4,pf65 4135,15,Z),(4,pf65 5159,15,Z),(4,pf65 6183,15,Z),(4,pf65 7207,15,Z),(4,pf65 8231,15,Z),(4,pf65 9255,15,Z),(4,pf65 10279,15,Z),(5,pf14 39,15,17)]
batch8 b732 [(5,pf14 39,17,19),(5,pf14 39,19,Z),(5,pf14 71,9,11),(4,pf16 1095,13,Z),(4,pf16 2119,13,Z),(4,pf16 3143,13,Z),(4,pf16 4167,13,Z),(4,pf16 5191,13,Z),(4,pf16 6215,13,Z),(4,pf16 7239,13,Z),(4,pf16 8263,13,Z),(4,pf16 9287,13,Z),(4,pf16 10311,13,Z),(4,pf65 1095,15,Z)]
batch8 b733 [(4,pf65 2119,15,Z),(4,pf65 3143,15,Z),(4,pf65 4167,15,Z),(4,pf65 5191,15,Z),(4,pf65 6215,15,Z),(4,pf65 7239,15,Z),(4,pf65 8263,15,Z),(4,pf65 9287,15,Z),(5,pf14 71,15,Z),(5,pf14 103,9,11),(4,pf16 1127,13,Z),(4,pf16 2151,13,Z),(4,pf16 3175,13,Z),(4,pf16 4199,13,Z),(4,pf16 5223,13,Z),(4,pf16 6247,13,Z),(4,pf16 7271,13,Z),(4,pf16 8295,13,Z),(4,pf16 9319,13,Z),(4,pf65 1127,15,Z),(4,pf65 2151,15,Z),(4,pf65 3175,15,Z),(4,pf65 4199,15,Z),(4,pf65 5223,15,Z),(4,pf65 6247,15,Z),(4,pf65 7271,15,Z),(4,pf65 8295,15,Z),(4,pf65 9319,15,Z)]
batch8 b734 [(5,pf14 103,15,Z),(5,pf14 135,9,11)]
batch8 b735 [(5,pf14 135,11,13)]
batch8 b736 [(5,pf14 135,13,15)]
batch8 b737 [(5,pf14 135,15,Z),(5,pf14 167,9,Z),(5,pf14 199,9,Z),(5,pf14 231,9,Z),(5,pf14 263,9,Z),(5,pf14 295,9,Z),(5,pf14 327,9,Z),(5,pf14 359,9,Z),(5,pf14 391,9,Z),(5,pf14 423,9,Z),(5,pf14 455,9,Z)]
batch8 b738 [(6,pf15 7,9,13),(6,pf15 7,13,17),(6,pf15 7,17,Z),(5,pf4 38,7,9),(5,pf4 38,9,11),(5,pf4 38,11,13),(5,pf4 38,13,15),(5,pf4 38,15,17)]
batch8 b739 [(4,pf45 1062,19,Z),(4,pf45 2086,19,Z),(4,pf45 3110,19,Z),(4,pf45 4134,19,Z),(4,pf45 5158,19,Z),(4,pf45 6182,19,Z),(4,pf45 7206,19,Z),(4,pf45 8230,19,Z),(4,pf45 9254,19,Z)]
batch8 b740 [(5,pf4 38,19,21)]
batch8 b741 [(5,pf4 38,21,Z),(5,pf4 70,7,15),(5,pf4 70,15,17),(5,pf4 70,17,19)]
batch8 b742 [(5,pf4 70,19,Z),(5,pf4 102,7,Z)]
batch8 b743 [(5,pf4 134,7,Z),(5,pf4 166,7,Z),(5,pf4 198,7,Z),(5,pf4 230,7,Z),(5,pf4 262,7,Z),(5,pf4 294,7,Z),(5,pf4 326,7,Z),(5,pf4 358,7,Z),(5,pf4 390,7,Z),(5,pf4 422,7,Z),(5,pf4 454,7,Z),(5,pf4 486,7,Z),(5,pf4 518,7,Z),(5,pf4 550,7,Z),(5,pf4 582,7,Z),(5,pf14 38,9,11),(4,pf16 1062,13,15),(4,pf16 1062,15,17)]
batch8 b744 [(4,pf16 1062,17,19)]
batch8 b745 [(4,pf16 1062,19,21)]
batch8 b746 [(4,pf16 1062,21,Z),(4,pf16 2086,13,Z),(4,pf16 3110,13,Z),(4,pf16 4134,13,Z),(4,pf16 5158,13,Z),(4,pf16 6182,13,Z),(4,pf16 7206,13,Z),(4,pf16 8230,13,Z),(4,pf16 9254,13,Z),(4,pf16 10278,13,Z),(4,pf16 11302,13,Z)]
batch8 b747 [(4,pf65 1062,15,Z)]
batch8 b748 [(4,pf65 2086,15,Z),(4,pf65 3110,15,Z),(4,pf65 4134,15,Z),(4,pf65 5158,15,Z),(4,pf65 6182,15,Z),(4,pf65 7206,15,Z),(4,pf65 8230,15,Z),(4,pf65 9254,15,Z),(4,pf65 10278,15,Z),(4,pf65 11302,15,Z),(5,pf14 38,15,17),(4,pf71 1062,19,Z)]
batch8 b749 [(4,pf71 2086,19,Z),(4,pf71 3110,19,Z),(4,pf71 4134,19,Z),(4,pf71 5158,19,Z),(4,pf71 6182,19,Z),(4,pf71 7206,19,Z),(4,pf71 8230,19,Z),(4,pf71 9254,19,Z),(5,pf14 38,19,Z),(5,pf14 70,9,11),(4,pf16 1094,13,Z),(4,pf16 2118,13,Z),(4,pf16 3142,13,Z),(4,pf16 4166,13,Z),(4,pf16 5190,13,Z),(4,pf16 6214,13,Z),(4,pf16 7238,13,Z),(4,pf16 8262,13,Z),(4,pf16 9286,13,Z),(4,pf16 10310,13,Z),(4,pf16 11334,13,Z),(4,pf65 1094,15,Z),(4,pf65 2118,15,Z),(4,pf65 3142,15,Z),(4,pf65 4166,15,Z),(4,pf65 5190,15,Z),(4,pf65 6214,15,Z),(4,pf65 7238,15,Z),(4,pf65 8262,15,Z),(4,pf65 9286,15,Z),(4,pf65 10310,15,Z),(5,pf14 70,15,17)]
batch8 b750 [(4,pf71 1094,19,Z),(4,pf71 2118,19,Z),(4,pf71 3142,19,Z),(4,pf71 4166,19,Z),(4,pf71 5190,19,Z),(4,pf71 6214,19,Z),(4,pf71 7238,19,Z),(4,pf71 8262,19,Z),(4,pf71 9286,19,Z),(5,pf14 70,19,Z),(5,pf14 102,9,11),(4,pf16 1126,13,Z),(4,pf16 2150,13,Z),(4,pf16 3174,13,Z),(4,pf16 4198,13,Z),(4,pf16 5222,13,Z),(4,pf16 6246,13,Z),(4,pf16 7270,13,Z),(4,pf16 8294,13,Z),(4,pf16 9318,13,Z),(4,pf16 10342,13,Z),(4,pf65 1126,15,Z)]
batch8 b751 [(4,pf65 2150,15,Z),(4,pf65 3174,15,Z),(4,pf65 4198,15,Z),(4,pf65 5222,15,Z),(4,pf65 6246,15,Z),(4,pf65 7270,15,Z),(4,pf65 8294,15,Z),(4,pf65 9318,15,Z),(5,pf14 102,15,17)]
batch8 b752 [(5,pf14 102,17,19)]
batch8 b753 [(5,pf14 102,19,Z),(5,pf14 134,9,11),(4,pf16 1158,13,Z),(4,pf16 2182,13,Z),(4,pf16 3206,13,Z),(4,pf16 4230,13,Z),(4,pf16 5254,13,Z),(4,pf16 6278,13,Z),(4,pf16 7302,13,Z),(4,pf16 8326,13,Z),(4,pf16 9350,13,Z),(4,pf65 1158,15,Z),(4,pf65 2182,15,Z),(4,pf65 3206,15,Z),(4,pf65 4230,15,Z),(4,pf65 5254,15,Z),(4,pf65 6278,15,Z),(4,pf65 7302,15,Z),(4,pf65 8326,15,Z)]
batch8 b754 [(5,pf14 134,15,Z),(5,pf14 166,9,Z),(5,pf14 198,9,Z)]
batch8 b755 [(5,pf14 230,9,Z),(5,pf14 262,9,Z),(5,pf14 294,9,Z),(5,pf14 326,9,Z),(5,pf14 358,9,Z),(5,pf14 390,9,Z),(5,pf14 422,9,Z),(5,pf14 454,9,Z),(6,pf15 6,9,13),(6,pf15 6,13,17),(6,pf15 6,17,Z),(5,pf4 37,7,9),(5,pf4 37,9,11)]
batch8 b756 [(5,pf4 37,11,13),(4,pf12 1061,15,31),(4,pf12 1061,31,33),(4,pf12 1061,33,35),(4,pf12 1061,35,37),(4,pf12 1061,37,39),(4,pf12 1061,39,41),(4,pf12 1061,41,43),(4,pf12 1061,43,45),(4,pf12 1061,45,47)]
batch8 b757 [(4,pf12 1061,47,49),(4,pf12 1061,49,51),(4,pf12 1061,51,53),(4,pf12 1061,53,55),(4,pf12 1061,55,57),(4,pf12 1061,57,59),(4,pf12 1061,59,61)]
batch8 b758 [(4,pf12 1061,61,Z),(4,pf12 2085,15,Z),(4,pf12 3109,15,Z),(4,pf12 4133,15,Z),(4,pf12 5157,15,Z),(4,pf12 6181,15,Z),(4,pf12 7205,15,Z),(4,pf12 8229,15,Z),(4,pf12 9253,15,Z),(4,pf12 10277,15,Z),(4,pf12 11301,15,Z),(5,pf4 37,15,17),(4,pf45 1061,19,21),(4,pf45 1061,21,23)]
batch8 b759 [(4,pf45 1061,23,25),(4,pf45 1061,25,27),(4,pf45 1061,27,29),(4,pf45 1061,29,31)]
batch8 b760 [(4,pf45 1061,31,Z),(4,pf45 2085,19,Z),(4,pf45 3109,19,Z),(4,pf45 4133,19,Z),(4,pf45 5157,19,Z),(4,pf45 6181,19,Z),(4,pf45 7205,19,Z),(4,pf45 8229,19,Z),(4,pf45 9253,19,Z),(4,pf45 10277,19,Z),(4,pf56 1061,21,23)]
batch8 b761 [(4,pf56 1061,23,25),(4,pf56 1061,25,Z),(4,pf56 2085,21,Z)]
batch8 b762 [(4,pf56 3109,21,Z),(4,pf56 4133,21,Z),(4,pf56 5157,21,Z),(4,pf56 6181,21,Z),(4,pf56 7205,21,Z),(4,pf56 8229,21,Z),(4,pf56 9253,21,Z),(5,pf4 37,21,Z),(5,pf4 69,7,15),(5,pf4 69,15,17),(4,pf45 1093,19,Z)]
batch8 b763 [(4,pf45 2117,19,Z),(4,pf45 3141,19,Z),(4,pf45 4165,19,Z),(4,pf45 5189,19,Z),(4,pf45 6213,19,Z),(4,pf45 7237,19,Z),(4,pf45 8261,19,Z),(4,pf45 9285,19,Z),(5,pf4 69,19,21),(5,pf4 69,21,23)]
batch8 b764 [(5,pf4 69,23,25)]
batch8 b765 [(5,pf4 69,25,Z),(5,pf4 101,7,Z),(5,pf4 133,7,15),(5,pf4 133,15,17)]
batch8 b766 [(5,pf4 133,17,19)]
batch8 b767 [(5,pf4 133,19,Z),(5,pf4 165,7,Z),(5,pf4 197,7,Z),(5,pf4 229,7,Z),(5,pf4 261,7,Z),(5,pf4 293,7,Z),(5,pf4 325,7,Z),(5,pf4 357,7,Z),(5,pf4 389,7,Z),(5,pf4 421,7,Z),(5,pf4 453,7,Z),(5,pf4 485,7,Z),(5,pf4 517,7,Z),(5,pf4 549,7,Z),(5,pf4 581,7,Z),(5,pf4 613,7,Z),(5,pf14 37,9,11),(4,pf16 1061,13,15),(4,pf16 1061,15,17)]
batch8 b768 [(4,pf16 1061,17,19)]
batch8 b769 [(4,pf16 1061,19,Z)]
batch8 b770 [(4,pf16 2085,13,Z),(4,pf16 3109,13,Z),(4,pf16 4133,13,Z),(4,pf16 5157,13,Z),(4,pf16 6181,13,Z),(4,pf16 7205,13,Z),(4,pf16 8229,13,Z),(4,pf16 9253,13,Z),(4,pf16 10277,13,Z),(4,pf16 11301,13,Z),(4,pf16 12325,13,Z)]
batch8 b771 [(4,pf65 1061,15,Z)]
batch8 b772 [(4,pf65 2085,15,Z),(4,pf65 3109,15,Z),(4,pf65 4133,15,Z),(4,pf65 5157,15,Z),(4,pf65 6181,15,Z),(4,pf65 7205,15,Z),(4,pf65 8229,15,Z),(4,pf65 9253,15,Z),(4,pf65 10277,15,Z),(4,pf65 11301,15,Z)]
batch8 b773 [(5,pf14 37,15,Z),(5,pf14 69,9,11)]
batch8 b774 [(4,pf16 1093,13,Z),(4,pf16 2117,13,Z),(4,pf16 3141,13,Z),(4,pf16 4165,13,Z),(4,pf16 5189,13,Z),(4,pf16 6213,13,Z),(4,pf16 7237,13,Z),(4,pf16 8261,13,Z),(4,pf16 9285,13,Z),(4,pf16 10309,13,Z),(4,pf16 11333,13,Z)]
batch8 b775 [(5,pf14 69,13,15)]
batch8 b776 [(5,pf14 69,15,Z),(5,pf14 101,9,11),(4,pf16 1125,13,Z),(4,pf16 2149,13,Z),(4,pf16 3173,13,Z),(4,pf16 4197,13,Z),(4,pf16 5221,13,Z),(4,pf16 6245,13,Z),(4,pf16 7269,13,Z),(4,pf16 8293,13,Z),(4,pf16 9317,13,Z),(4,pf16 10341,13,Z)]
batch8 b777 [(5,pf14 101,13,Z),(5,pf14 133,9,11),(4,pf16 1157,13,Z),(4,pf16 2181,13,Z),(4,pf16 3205,13,Z),(4,pf16 4229,13,Z),(4,pf16 5253,13,Z),(4,pf16 6277,13,Z),(4,pf16 7301,13,Z),(4,pf16 8325,13,Z),(4,pf16 9349,13,Z),(4,pf16 10373,13,Z)]
batch8 b778 [(5,pf14 133,13,Z),(5,pf14 165,9,Z),(5,pf14 197,9,Z),(5,pf14 229,9,Z),(5,pf14 261,9,Z),(5,pf14 293,9,Z),(5,pf14 325,9,Z),(5,pf14 357,9,Z),(5,pf14 389,9,Z),(5,pf14 421,9,Z),(5,pf14 453,9,Z),(5,pf14 485,9,Z)]
batch8 b779 [(6,pf15 5,9,13),(6,pf15 5,13,17),(6,pf15 5,17,Z)]

private theorem s0 : R (pf1 33825) 385 Z 3 :=
  J 897 (J 641 (J 513 (J 449 (J 417 (J 401 (U b0 2) (U b1 0)) (U b2 0)) (U b3 0)) (U b4 0)) (J 769 (U b5 0) (U b6 0))) (U b6 1)

private theorem s1 : R (pf0 1057) 11 13 4 :=
  takeP (pf0 1057) 5 3 (addE 1 (liftRange 2 (J 385 (U b0 1) s0)) (addE 2 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 3 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 4 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 5 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 6 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 7 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 8 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 9 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 10 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 11 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 12 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 13 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 14 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (finishP (pf0 1057) 10 15 3 (by decide +kernel))))))))))))))))

private theorem s2 : R (pf0 1057) 13 15 4 :=
  takeP (pf0 1057) 6 3 (addE 1 (liftRange 2 (U b7 0)) (addE 2 (liftRange 2 (U b8 0)) (addE 3 (liftRange 2 (U b9 0)) (addE 4 (liftRange 2 (U b9 1)) (addE 5 (liftRange 2 (U b9 2)) (addE 6 (liftRange 2 (U b9 3)) (addE 7 (liftRange 2 (U b9 4)) (addE 8 (liftRange 2 (U b9 5)) (addE 9 (liftRange 2 (U b9 6)) (addE 10 (liftRange 2 (U b9 7)) (addE 11 (liftRange 2 (U b9 8)) (addE 12 (liftRange 2 (U b9 9)) (addE 13 (liftRange 2 (U b9 10)) (finishP (pf0 1057) 12 14 3 (by decide +kernel)))))))))))))))

private theorem s3 : R (pf0 2081) 17 19 4 :=
  takeP (pf0 2081) 8 3 (addE 1 (liftRange 2 (U b13 0)) (addE 2 (liftRange 2 (U b13 1)) (addE 3 (liftRange 2 (U b13 2)) (addE 4 (liftRange 2 (U b13 3)) (addE 5 (liftRange 2 (U b14 0)) (addE 6 (liftRange 2 (U b14 1)) (addE 7 (liftRange 2 (U b14 2)) (addE 8 (liftRange 2 (U b14 3)) (addE 9 (liftRange 2 (U b14 4)) (addE 10 (liftRange 2 (U b14 5)) (addE 11 (liftRange 2 (U b14 6)) (finishP (pf0 2081) 16 12 3 (by decide +kernel)))))))))))))

private theorem s4 : N (pf0 2081) 9 4 :=
  liftRange 3 (J 15 (U b12 1) (J 17 (U b12 2) (J 19 s3 (J 21 (U b14 7) (J 23 (U b14 8) (J 25 (U b15 0) (U b15 1)))))))

private theorem s5 : N (pf0 3105) 9 4 :=
  liftRange 3 (J 15 (U b15 2) (J 17 (U b15 3) (J 19 (U b16 0) (J 21 (U b16 1) (J 23 (U b16 2) (J 25 (U b17 0) (U b17 1)))))))

private theorem s6 : R (pf4 33) 7 9 5 :=
  takeP (pf4 33) 3 4 (addE 1 (liftRange 3 (J 11 (U b0 0) (J 13 s1 (J 15 s2 (J 17 (U b9 11) (J 19 (U b10 0) (J 21 (U b11 0) (U b12 0)))))))) (addE 2 s4 (addE 3 s5 (addE 4 (liftRange 3 (J 15 (U b17 2) (J 17 (U b17 3) (J 19 (U b18 0) (U b18 1))))) (addE 5 (liftRange 3 (U b19 0)) (addE 6 (liftRange 3 (U b19 1)) (addE 7 (liftRange 3 (U b19 2)) (addE 8 (liftRange 3 (U b19 3)) (addE 9 (liftRange 3 (U b19 4)) (addE 10 (liftRange 3 (U b19 5)) (addE 11 (liftRange 3 (U b19 6)) (addE 12 (liftRange 3 (U b19 7)) (addE 13 (liftRange 3 (U b19 8)) (addE 14 (liftRange 3 (U b19 9)) (addE 15 (liftRange 3 (U b19 10)) (addE 16 (liftRange 3 (U b19 11)) (addE 17 (liftRange 3 (U b19 12)) (addE 18 (liftRange 3 (U b19 13)) (finishP (pf4 33) 6 19 4 (by decide +kernel))))))))))))))))))))

private theorem s7 : R (pf4 33) 11 13 5 :=
  takeP (pf4 33) 5 4 (addE 1 (liftRange 3 (U b20 0)) (addE 2 (liftRange 3 (U b21 0)) (addE 3 (liftRange 3 (U b21 1)) (addE 4 (liftRange 3 (U b22 0)) (addE 5 (liftRange 3 (U b22 1)) (addE 6 (liftRange 3 (U b22 2)) (addE 7 (liftRange 3 (U b22 3)) (addE 8 (liftRange 3 (U b22 4)) (addE 9 (liftRange 3 (U b22 5)) (addE 10 (liftRange 3 (U b22 6)) (addE 11 (liftRange 3 (U b22 7)) (addE 12 (liftRange 3 (U b22 8)) (addE 13 (liftRange 3 (U b22 9)) (addE 14 (liftRange 3 (U b22 10)) (finishP (pf4 33) 10 15 4 (by decide +kernel))))))))))))))))

private theorem s8 : R (pf7 1082433) 183 Z 2 :=
  J 51585 (U b22 14) (J 59777 (U b22 15) (J 67969 (U b23 0) (J 76161 (U b24 0) (J 84353 (U b25 0) (J 92545 (U b26 0) (U b26 1))))))

private theorem s9 : R (pf6 33857) 181 183 3 :=
  takeP (pf6 33857) 90 2 (addE 1 (liftRange 1 s8) (addE 2 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 3 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 4 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 5 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (finishP (pf6 33857) 180 6 2 (by decide +kernel)))))))

private theorem s10 : R (pf6 33857) 181 437 3 :=
  J 309 (J 245 (J 213 (J 197 (J 189 (J 185 (J 183 s9 (U b26 2)) (U b26 3)) (U b27 0)) (U b27 1)) (U b27 2)) (U b27 3)) (U b28 0)

private theorem s11 : R (pf0 1089) 19 21 4 :=
  takeP (pf0 1089) 9 3 (addE 1 (liftRange 2 (J 181 (U b22 13) (J 693 (J 437 s10 (U b28 1)) (U b28 2)))) (addE 2 (liftRange 2 (U b28 3)) (addE 3 (liftRange 2 (U b28 4)) (addE 4 (liftRange 2 (J 363 (U b28 5) (J 875 (J 619 (U b29 0) (U b30 0)) (U b30 1)))) (addE 5 (liftRange 2 (U b30 2)) (addE 6 (liftRange 2 (U b30 3)) (addE 7 (liftRange 2 (U b30 4)) (addE 8 (liftRange 2 (U b30 5)) (addE 9 (liftRange 2 (U b30 6)) (addE 10 (liftRange 2 (U b30 7)) (addE 11 (liftRange 2 (U b30 8)) (finishP (pf0 1089) 18 12 3 (by decide +kernel)))))))))))))

private theorem s12 : R (pf0 1089) 23 25 4 :=
  takeP (pf0 1089) 11 3 (addE 1 (liftRange 2 (U b30 10)) (addE 2 (liftRange 2 (U b31 0)) (addE 3 (liftRange 2 (U b31 1)) (addE 4 (liftRange 2 (U b31 2)) (addE 5 (liftRange 2 (U b31 3)) (addE 6 (liftRange 2 (U b31 4)) (addE 7 (liftRange 2 (U b31 5)) (addE 8 (liftRange 2 (U b31 6)) (addE 9 (liftRange 2 (U b31 7)) (addE 10 (liftRange 2 (U b31 8)) (finishP (pf0 1089) 22 11 3 (by decide +kernel))))))))))))

private theorem s13 : R (pf0 1089) 9 Z 4 :=
  J 19 (U b22 12) (J 21 s11 (J 23 (U b30 9) (J 25 s12 (J 27 (U b31 9) (J 29 (U b31 10) (J 31 (U b32 0) (J 33 (U b33 0) (U b34 0))))))))

private theorem s14 : R (pf0 2113) 29 31 4 :=
  takeP (pf0 2113) 14 3 (addE 1 (liftRange 2 (J 193 (U b34 3) (J 705 (J 449 (J 321 (U b35 0) (U b36 0)) (U b36 1)) (U b36 2)))) (addE 2 (liftRange 2 (U b36 3)) (addE 3 (liftRange 2 (U b36 4)) (addE 4 (liftRange 2 (U b36 5)) (addE 5 (liftRange 2 (U b36 6)) (addE 6 (liftRange 2 (U b36 7)) (addE 7 (liftRange 2 (U b36 8)) (addE 8 (liftRange 2 (U b36 9)) (finishP (pf0 2113) 28 9 3 (by decide +kernel))))))))))

private theorem s15 : R (pf0 2113) 31 33 4 :=
  takeP (pf0 2113) 15 3 (addE 1 (liftRange 2 (J 137 (U b36 10) (J 649 (J 393 (J 265 (J 201 (U b37 0) (U b37 1)) (U b38 0)) (U b38 1)) (U b38 2)))) (addE 2 (liftRange 2 (U b38 3)) (addE 3 (liftRange 2 (U b38 4)) (addE 4 (liftRange 2 (U b38 5)) (addE 5 (liftRange 2 (U b38 6)) (addE 6 (liftRange 2 (U b38 7)) (addE 7 (liftRange 2 (U b38 8)) (addE 8 (liftRange 2 (U b38 9)) (finishP (pf0 2113) 30 9 3 (by decide +kernel))))))))))

private theorem s16 : R (pf0 2113) 31 Z 4 :=
  J 33 s15 (J 35 (U b38 10) (J 37 (U b38 11) (J 39 (U b38 12) (J 41 (U b38 13) (J 43 (U b39 0) (J 45 (U b39 1) (U b40 0)))))))

private theorem s17 : R (pf0 3137) 35 Z 4 :=
  J 37 (U b40 6) (J 39 (U b41 0) (J 41 (U b41 1) (J 43 (U b41 2) (J 45 (U b41 3) (J 47 (U b41 4) (J 49 (U b41 5) (U b42 0)))))))

private theorem s18 : R (pf4 65) 7 9 5 :=
  takeP (pf4 65) 3 4 (addE 1 (liftRange 3 s13) (addE 2 (liftRange 3 (J 27 (U b34 1) (J 29 (U b34 2) (J 31 s14 s16)))) (addE 3 (liftRange 3 (J 27 (U b40 1) (J 29 (U b40 2) (J 31 (U b40 3) (J 33 (U b40 4) (J 35 (U b40 5) s17)))))) (addE 4 (liftRange 3 (U b43 0)) (addE 5 (liftRange 3 (U b43 1)) (addE 6 (liftRange 3 (U b44 0)) (addE 7 (liftRange 3 (U b44 1)) (addE 8 (liftRange 3 (U b44 2)) (addE 9 (liftRange 3 (U b44 3)) (addE 10 (liftRange 3 (U b44 4)) (addE 11 (liftRange 3 (U b44 5)) (addE 12 (liftRange 3 (U b44 6)) (addE 13 (liftRange 3 (U b44 7)) (addE 14 (liftRange 3 (U b44 8)) (addE 15 (liftRange 3 (U b44 9)) (addE 16 (liftRange 3 (U b44 10)) (addE 17 (liftRange 3 (U b44 11)) (finishP (pf4 65) 6 18 4 (by decide +kernel)))))))))))))))))))

private theorem s19 : R (pf5 2113) 13 15 4 :=
  takeP (pf5 2113) 6 3 (addE 1 (liftRange 2 (U b46 0)) (addE 2 (liftRange 2 (U b46 1)) (addE 3 (liftRange 2 (U b46 2)) (addE 4 (liftRange 2 (U b46 3)) (addE 5 (liftRange 2 (U b46 4)) (addE 6 (liftRange 2 (U b46 5)) (addE 7 (liftRange 2 (U b46 6)) (addE 8 (liftRange 2 (U b46 7)) (addE 9 (liftRange 2 (U b46 8)) (addE 10 (liftRange 2 (U b46 9)) (addE 11 (liftRange 2 (U b46 10)) (finishP (pf5 2113) 12 12 3 (by decide +kernel)))))))))))))

private theorem s20 : R (pf4 65) 11 13 5 :=
  takeP (pf4 65) 5 4 (addE 1 (liftRange 3 (J 15 (U b44 13) (U b45 0))) (addE 2 (liftRange 3 (J 15 s19 (U b47 0))) (addE 3 (liftRange 3 (U b48 0)) (addE 4 (liftRange 3 (U b48 1)) (addE 5 (liftRange 3 (U b48 2)) (addE 6 (liftRange 3 (U b48 3)) (addE 7 (liftRange 3 (U b48 4)) (addE 8 (liftRange 3 (U b48 5)) (addE 9 (liftRange 3 (U b48 6)) (addE 10 (liftRange 3 (U b48 7)) (addE 11 (liftRange 3 (U b48 8)) (addE 12 (liftRange 3 (U b48 9)) (addE 13 (liftRange 3 (U b48 10)) (finishP (pf4 65) 10 14 4 (by decide +kernel)))))))))))))))

private theorem s21 : R (pf4 65) 13 15 5 :=
  takeP (pf4 65) 6 4 (addE 1 (liftRange 3 (U b49 0)) (addE 2 (liftRange 3 (U b50 0)) (addE 3 (liftRange 3 (U b50 1)) (addE 4 (liftRange 3 (U b50 2)) (addE 5 (liftRange 3 (U b50 3)) (addE 6 (liftRange 3 (U b50 4)) (addE 7 (liftRange 3 (U b50 5)) (addE 8 (liftRange 3 (U b50 6)) (addE 9 (liftRange 3 (U b50 7)) (addE 10 (liftRange 3 (U b50 8)) (addE 11 (liftRange 3 (U b50 9)) (addE 12 (liftRange 3 (U b50 10)) (finishP (pf4 65) 12 13 4 (by decide +kernel))))))))))))))

private theorem s22 : R (pf0 1121) 23 25 4 :=
  takeP (pf0 1121) 11 3 (addE 1 (liftRange 2 (U b52 0)) (addE 2 (liftRange 2 (U b52 1)) (addE 3 (liftRange 2 (U b52 2)) (addE 4 (liftRange 2 (U b52 3)) (addE 5 (liftRange 2 (U b52 4)) (addE 6 (liftRange 2 (U b52 5)) (addE 7 (liftRange 2 (U b52 6)) (addE 8 (liftRange 2 (U b52 7)) (addE 9 (liftRange 2 (U b52 8)) (finishP (pf0 1121) 22 10 3 (by decide +kernel)))))))))))

private theorem s23 : R (pf0 1121) 25 Z 4 :=
  J 27 (U b52 9) (J 29 (U b52 10) (J 31 (U b53 0) (J 33 (U b53 1) (J 35 (U b53 2) (J 37 (U b53 3) (J 39 (U b54 0) (U b55 0)))))))

private theorem s24 : R (pf0 2145) 47 Z 4 :=
  J 49 (U b56 3) (J 51 (U b56 4) (J 53 (U b56 5) (J 55 (U b57 0) (J 57 (U b57 1) (J 59 (U b57 2) (J 61 (U b57 3) (U b58 0)))))))

private theorem s25 : R (pf0 2145) 33 Z 4 :=
  J 35 (U b55 3) (J 37 (U b55 4) (J 39 (U b55 5) (J 41 (U b55 6) (J 43 (U b56 0) (J 45 (U b56 1) (J 47 (U b56 2) s24))))))

private theorem s26 : R (pf4 97) 7 9 5 :=
  takeP (pf4 97) 3 4 (addE 1 (liftRange 3 (J 21 (U b51 1) (J 23 (U b51 2) (J 25 s22 s23)))) (addE 2 (liftRange 3 (J 31 (U b55 1) (J 33 (U b55 2) s25))) (addE 3 (liftRange 3 (U b58 1)) (addE 4 (liftRange 3 (U b58 2)) (addE 5 (liftRange 3 (U b58 3)) (addE 6 (liftRange 3 (U b58 4)) (addE 7 (liftRange 3 (U b58 5)) (addE 8 (liftRange 3 (U b58 6)) (addE 9 (liftRange 3 (U b58 7)) (addE 10 (liftRange 3 (U b58 8)) (addE 11 (liftRange 3 (U b58 9)) (addE 12 (liftRange 3 (U b58 10)) (addE 13 (liftRange 3 (U b58 11)) (addE 14 (liftRange 3 (U b58 12)) (addE 15 (liftRange 3 (U b58 13)) (addE 16 (liftRange 3 (U b58 14)) (finishP (pf4 97) 6 17 4 (by decide +kernel))))))))))))))))))

private theorem s27 : R (pf4 97) 11 13 5 :=
  takeP (pf4 97) 5 4 (addE 1 (liftRange 3 (J 15 (U b59 0) (U b60 0))) (addE 2 (liftRange 3 (U b61 0)) (addE 3 (liftRange 3 (U b61 1)) (addE 4 (liftRange 3 (U b61 2)) (addE 5 (liftRange 3 (U b61 3)) (addE 6 (liftRange 3 (U b61 4)) (addE 7 (liftRange 3 (U b61 5)) (addE 8 (liftRange 3 (U b61 6)) (addE 9 (liftRange 3 (U b61 7)) (addE 10 (liftRange 3 (U b61 8)) (addE 11 (liftRange 3 (U b61 9)) (addE 12 (liftRange 3 (U b61 10)) (addE 13 (liftRange 3 (U b61 11)) (finishP (pf4 97) 10 14 4 (by decide +kernel)))))))))))))))

private theorem s28 : R (pf13 1115265) 96355 Z 2 :=
  J 104547 (U b65 0) (J 112739 (U b65 1) (J 120931 (U b66 0) (J 129123 (U b66 1) (J 137315 (U b67 0) (J 145507 (U b67 1) (U b68 0))))))

private theorem s29 : R (pf8 66689) 211 213 3 :=
  takeP (pf8 66689) 105 2 (addE 1 (liftRange 1 (J 79971 (U b63 5) (J 88163 (U b64 0) (J 96355 (U b64 1) s28)))) (addE 2 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 3 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 4 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (finishP (pf8 66689) 210 5 2 (by decide +kernel))))))

private theorem s30 : R (pf8 66689) 211 467 3 :=
  J 339 (J 275 (J 243 (J 227 (J 219 (J 215 (J 213 s29 (U b68 1)) (U b68 2)) (U b68 3)) (U b68 4)) (U b68 5)) (U b69 0)) (U b69 1)

private theorem s31 : R (pf0 1153) 23 25 4 :=
  takeP (pf0 1153) 11 3 (addE 1 (liftRange 2 (U b63 3)) (addE 2 (liftRange 2 (J 211 (U b63 4) (J 723 (J 467 s30 (U b69 2)) (U b69 3)))) (addE 3 (liftRange 2 (U b69 4)) (addE 4 (liftRange 2 (U b69 5)) (addE 5 (liftRange 2 (U b69 6)) (addE 6 (liftRange 2 (U b69 7)) (addE 7 (liftRange 2 (U b69 8)) (addE 8 (liftRange 2 (U b69 9)) (addE 9 (liftRange 2 (U b69 10)) (finishP (pf0 1153) 22 10 3 (by decide +kernel)))))))))))

private theorem s32 : R (pf0 1153) 9 Z 4 :=
  J 21 (U b63 1) (J 23 (U b63 2) (J 25 s31 (J 27 (U b69 11) (J 29 (U b69 12) (J 31 (U b69 13) (J 33 (U b70 0) (U b71 0)))))))

private theorem s33 : R (pf4 129) 7 9 5 :=
  takeP (pf4 129) 3 4 (addE 1 (liftRange 3 s32) (addE 2 (liftRange 3 (U b71 1)) (addE 3 (liftRange 3 (U b71 2)) (addE 4 (liftRange 3 (J 35 (U b71 3) (J 37 (U b71 4) (J 39 (U b72 0) (U b72 1))))) (addE 5 (liftRange 3 (U b72 2)) (addE 6 (liftRange 3 (U b73 0)) (addE 7 (liftRange 3 (U b73 1)) (addE 8 (liftRange 3 (U b73 2)) (addE 9 (liftRange 3 (U b73 3)) (addE 10 (liftRange 3 (U b73 4)) (addE 11 (liftRange 3 (U b73 5)) (addE 12 (liftRange 3 (U b73 6)) (addE 13 (liftRange 3 (U b73 7)) (addE 14 (liftRange 3 (U b73 8)) (addE 15 (liftRange 3 (U b73 9)) (finishP (pf4 129) 6 16 4 (by decide +kernel)))))))))))))))))

private theorem s34 : R (pf4 129) 11 13 5 :=
  takeP (pf4 129) 5 4 (addE 1 (liftRange 3 (U b73 11)) (addE 2 (liftRange 3 (U b74 0)) (addE 3 (liftRange 3 (U b74 1)) (addE 4 (liftRange 3 (U b74 2)) (addE 5 (liftRange 3 (U b74 3)) (addE 6 (liftRange 3 (U b74 4)) (addE 7 (liftRange 3 (U b74 5)) (addE 8 (liftRange 3 (U b74 6)) (addE 9 (liftRange 3 (U b74 7)) (addE 10 (liftRange 3 (U b74 8)) (addE 11 (liftRange 3 (U b74 9)) (addE 12 (liftRange 3 (U b74 10)) (finishP (pf4 129) 10 13 4 (by decide +kernel))))))))))))))

private theorem s35 : R (pf4 129) 13 15 5 :=
  takeP (pf4 129) 6 4 (addE 1 (liftRange 3 (U b75 0)) (addE 2 (liftRange 3 (U b76 0)) (addE 3 (liftRange 3 (U b76 1)) (addE 4 (liftRange 3 (U b76 2)) (addE 5 (liftRange 3 (U b76 3)) (addE 6 (liftRange 3 (U b76 4)) (addE 7 (liftRange 3 (U b76 5)) (addE 8 (liftRange 3 (U b76 6)) (addE 9 (liftRange 3 (U b76 7)) (addE 10 (liftRange 3 (U b76 8)) (addE 11 (liftRange 3 (U b76 9)) (finishP (pf4 129) 12 12 4 (by decide +kernel)))))))))))))

private theorem s36 : R (pf4 193) 7 9 5 :=
  takeP (pf4 193) 3 4 (addE 1 (liftRange 3 (J 21 (U b79 1) (J 23 (U b79 2) (J 25 (U b80 0) (U b80 1))))) (addE 2 (liftRange 3 (U b80 2)) (addE 3 (liftRange 3 (U b80 3)) (addE 4 (liftRange 3 (U b80 4)) (addE 5 (liftRange 3 (U b81 0)) (addE 6 (liftRange 3 (U b81 1)) (addE 7 (liftRange 3 (U b81 2)) (addE 8 (liftRange 3 (U b81 3)) (addE 9 (liftRange 3 (U b81 4)) (addE 10 (liftRange 3 (U b81 5)) (addE 11 (liftRange 3 (U b81 6)) (addE 12 (liftRange 3 (U b81 7)) (addE 13 (liftRange 3 (U b81 8)) (addE 14 (liftRange 3 (U b81 9)) (finishP (pf4 193) 6 15 4 (by decide +kernel))))))))))))))))

private theorem s37 : R (pf15 1) 5 7 6 :=
  takeP (pf15 1) 2 5 (addE 1 (liftRange 4 (J 9 s6 (J 11 (U b19 14) (J 13 s7 (U b22 11))))) (addE 2 (liftRange 4 (J 9 s18 (J 11 (U b44 12) (J 13 s20 (J 15 s21 (U b51 0)))))) (addE 3 (liftRange 4 (J 9 s26 (J 11 (U b58 15) (J 13 s27 (J 15 (U b62 0) (U b63 0)))))) (addE 4 (liftRange 4 (J 9 s33 (J 11 (U b73 10) (J 13 s34 (J 15 s35 (U b76 10)))))) (addE 5 (liftRange 4 (J 9 (U b77 0) (J 11 (U b77 1) (J 13 (U b78 0) (U b79 0))))) (addE 6 (liftRange 4 (J 9 s36 (J 11 (U b81 10) (J 13 (U b81 11) (U b82 0))))) (addE 7 (liftRange 4 (U b82 1)) (addE 8 (liftRange 4 (U b82 2)) (addE 9 (liftRange 4 (U b82 3)) (addE 10 (liftRange 4 (U b83 0)) (addE 11 (liftRange 4 (U b83 1)) (addE 12 (liftRange 4 (U b83 2)) (addE 13 (liftRange 4 (U b83 3)) (addE 14 (liftRange 4 (U b83 4)) (addE 15 (liftRange 4 (U b83 5)) (addE 16 (liftRange 4 (U b83 6)) (addE 17 (liftRange 4 (U b83 7)) (addE 18 (liftRange 4 (U b83 8)) (addE 19 (liftRange 4 (U b83 9)) (addE 20 (liftRange 4 (U b83 10)) (addE 21 (liftRange 4 (U b83 11)) (addE 22 (liftRange 4 (U b83 12)) (finishP (pf15 1) 4 23 5 (by decide +kernel))))))))))))))))))))))))

private theorem s38 : R (pf15 1) 7 9 6 :=
  takeP (pf15 1) 3 5 (addE 1 (liftRange 4 (U b83 13)) (addE 2 (liftRange 4 (U b84 0)) (addE 3 (liftRange 4 (U b85 0)) (addE 4 (liftRange 4 (U b85 1)) (addE 5 (liftRange 4 (U b85 2)) (addE 6 (liftRange 4 (U b85 3)) (addE 7 (liftRange 4 (U b85 4)) (addE 8 (liftRange 4 (U b85 5)) (addE 9 (liftRange 4 (U b86 0)) (addE 10 (liftRange 4 (U b86 1)) (addE 11 (liftRange 4 (U b86 2)) (addE 12 (liftRange 4 (U b86 3)) (addE 13 (liftRange 4 (U b86 4)) (addE 14 (liftRange 4 (U b86 5)) (addE 15 (liftRange 4 (U b86 6)) (addE 16 (liftRange 4 (U b86 7)) (addE 17 (liftRange 4 (U b86 8)) (finishP (pf15 1) 6 18 5 (by decide +kernel)))))))))))))))))))

private theorem s39 : R (pf15 1) 9 13 6 :=
  (U b86 9)

private theorem s40 : R (pf15 1) 13 17 6 :=
  (U b86 10)

private theorem s41 : R (pf15 1) 17 Z 6 :=
  (U b86 11)

private theorem s42 : R (pf0 1058) 131 133 4 :=
  takeP (pf0 1058) 65 3 (addE 1 (liftRange 2 (J 509 (U b87 4) (J 1021 (J 765 (U b87 5) (J 893 (U b87 6) (U b88 0))) (U b88 1)))) (addE 2 (liftRange 2 (U b88 2)) (addE 3 (liftRange 2 (U b89 0)) (addE 4 (liftRange 2 (U b89 1)) (addE 5 (liftRange 2 (U b89 2)) (finishP (pf0 1058) 130 6 3 (by decide +kernel)))))))

private theorem s43 : N (pf18 33826) 139 3 :=
  liftRange 2 (J 435 (U b89 4) (J 947 (J 691 (J 563 (U b89 5) (J 627 (U b89 6) (U b90 0))) (J 819 (U b91 0) (U b92 0))) (U b92 1)))

private theorem s44 : R (pf0 1058) 137 139 4 :=
  takeP (pf0 1058) 68 3 (addE 1 s43 (addE 2 (liftRange 2 (U b93 0)) (addE 3 (liftRange 2 (U b93 1)) (addE 4 (liftRange 2 (U b93 2)) (addE 5 (liftRange 2 (U b93 3)) (finishP (pf0 1058) 136 6 3 (by decide +kernel)))))))

private theorem s45 : N (pf19 33826) 141 3 :=
  liftRange 2 (J 417 (U b93 4) (J 929 (J 673 (J 545 (U b93 5) (J 609 (U b93 6) (U b94 0))) (J 801 (U b95 0) (U b96 0))) (U b96 1)))

private theorem s46 : R (pf0 1058) 139 141 4 :=
  takeP (pf0 1058) 69 3 (addE 1 s45 (addE 2 (liftRange 2 (U b96 2)) (addE 3 (liftRange 2 (U b96 3)) (addE 4 (liftRange 2 (U b96 4)) (addE 5 (liftRange 2 (U b96 5)) (finishP (pf0 1058) 138 6 3 (by decide +kernel)))))))

private theorem s47 : R (pf0 1058) 149 151 4 :=
  takeP (pf0 1058) 74 3 (addE 1 (liftRange 2 (J 347 (U b96 8) (J 859 (J 603 (J 475 (U b97 0) (U b98 0)) (J 731 (U b99 0) (U b99 1))) (U b100 0)))) (addE 2 (liftRange 2 (U b100 1)) (addE 3 (liftRange 2 (U b100 2)) (addE 4 (liftRange 2 (U b100 3)) (addE 5 (liftRange 2 (U b100 4)) (finishP (pf0 1058) 148 6 3 (by decide +kernel)))))))

private theorem s48 : N (pf21 33826) 153 3 :=
  liftRange 2 (J 337 (U b100 5) (J 849 (J 593 (J 465 (U b100 6) (U b101 0)) (J 721 (U b102 0) (U b102 1))) (U b103 0)))

private theorem s49 : R (pf0 1058) 151 153 4 :=
  takeP (pf0 1058) 75 3 (addE 1 s48 (addE 2 (liftRange 2 (U b103 1)) (addE 3 (liftRange 2 (U b103 2)) (addE 4 (liftRange 2 (U b103 3)) (addE 5 (liftRange 2 (U b103 4)) (finishP (pf0 1058) 150 6 3 (by decide +kernel)))))))

private theorem s50 : R (pf23 1082402) 141487 Z 2 :=
  J 149679 (U b106 0) (J 157871 (U b106 1) (J 166063 (U b107 0) (J 174255 (U b107 1) (J 182447 (U b108 0) (J 190639 (U b108 1) (U b109 0))))))

private theorem s51 : R (pf23 1082402) 313 Z 2 :=
  J 100527 (U b103 7) (J 108719 (U b103 8) (J 116911 (U b104 0) (J 125103 (U b104 1) (J 133295 (U b105 0) (J 141487 (U b105 1) s50)))))

private theorem s52 : R (pf22 33826) 311 313 3 :=
  takeP (pf22 33826) 155 2 (addE 1 (liftRange 1 s51) (addE 2 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 3 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 4 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (finishP (pf22 33826) 310 5 2 (by decide +kernel))))))

private theorem s53 : R (pf22 33826) 311 567 3 :=
  J 439 (J 375 (J 343 (J 327 (J 319 (J 315 (J 313 s52 (U b109 1)) (U b110 0)) (U b110 1)) (U b110 2)) (U b110 3)) (U b111 0)) (U b112 0)

private theorem s54 : R (pf0 1058) 157 159 4 :=
  takeP (pf0 1058) 78 3 (addE 1 (liftRange 2 (J 311 (U b103 6) (J 823 (J 567 s53 (U b113 0)) (U b113 1)))) (addE 2 (liftRange 2 (U b113 2)) (addE 3 (liftRange 2 (U b113 3)) (addE 4 (liftRange 2 (U b113 4)) (addE 5 (liftRange 2 (U b113 5)) (finishP (pf0 1058) 156 6 3 (by decide +kernel)))))))

private theorem s55 : N (pf24 33826) 165 3 :=
  liftRange 2 (J 291 (U b113 8) (J 803 (J 547 (J 419 (J 355 (U b114 0) (U b115 0)) (U b116 0)) (U b117 0)) (U b117 1)))

private theorem s56 : R (pf0 1058) 163 165 4 :=
  takeP (pf0 1058) 81 3 (addE 1 s55 (addE 2 (liftRange 2 (U b117 2)) (addE 3 (liftRange 2 (U b117 3)) (addE 4 (liftRange 2 (U b117 4)) (addE 5 (liftRange 2 (U b117 5)) (finishP (pf0 1058) 162 6 3 (by decide +kernel)))))))

private theorem s57 : R (pf25 33826) 169 Z 3 :=
  J 279 (U b117 7) (J 791 (J 535 (J 407 (J 343 (J 311 (U b118 0) (U b119 0)) (U b119 1)) (U b120 0)) (U b121 0)) (U b121 1))

private theorem s58 : R (pf0 1058) 167 169 4 :=
  takeP (pf0 1058) 83 3 (addE 1 (liftRange 2 s57) (addE 2 (liftRange 2 (U b121 2)) (addE 3 (liftRange 2 (U b121 3)) (addE 4 (liftRange 2 (U b121 4)) (addE 5 (liftRange 2 (U b121 5)) (finishP (pf0 1058) 166 6 3 (by decide +kernel)))))))

private theorem s59 : R (pf0 1058) 137 169 4 :=
  J 153 (J 145 (J 141 (J 139 s44 s46) (U b96 6)) (J 149 (U b96 7) (J 151 s47 s49))) (J 161 (J 157 (U b103 5) (J 159 s54 (U b113 6))) (J 165 (J 163 (U b113 7) s56) (J 167 (U b117 6) s58)))

private theorem s60 : R (pf27 1082402) 126443 Z 2 :=
  J 134635 (U b124 0) (J 142827 (U b124 1) (J 151019 (U b125 0) (J 159211 (U b125 1) (J 167403 (U b126 0) (J 175595 (U b126 1) (U b127 0))))))

private theorem s61 : N (pf27 1082402) 265 2 :=
  liftRange 1 (J 93675 (U b121 8) (J 101867 (U b122 0) (J 110059 (U b122 1) (J 118251 (U b123 0) (J 126443 (U b123 1) s60)))))

private theorem s62 : R (pf26 33826) 263 265 3 :=
  takeP (pf26 33826) 131 2 (addE 1 s61 (addE 2 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 3 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 4 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (finishP (pf26 33826) 262 5 2 (by decide +kernel))))))

private theorem s63 : R (pf26 33826) 263 519 3 :=
  J 391 (J 327 (J 295 (J 279 (J 271 (J 267 (J 265 s62 (U b127 1)) (U b127 2)) (U b128 0)) (U b128 1)) (U b128 2)) (U b129 0)) (U b130 0)

private theorem s64 : R (pf0 1058) 173 175 4 :=
  takeP (pf0 1058) 86 3 (addE 1 (liftRange 2 (J 263 (U b121 7) (J 775 (J 519 s63 (U b131 0)) (U b131 1)))) (addE 2 (liftRange 2 (U b131 2)) (addE 3 (liftRange 2 (U b131 3)) (addE 4 (liftRange 2 (U b131 4)) (addE 5 (liftRange 2 (U b131 5)) (finishP (pf0 1058) 172 6 3 (by decide +kernel)))))))

private theorem s65 : N (pf29 1082402) 253 2 :=
  liftRange 1 (J 44929 (U b131 9) (J 53121 (U b131 10) (J 61313 (U b131 11) (J 69505 (U b131 12) (J 77697 (U b132 0) (U b133 0))))))

private theorem s66 : R (pf29 2130978) 245201 Z 2 :=
  J 253393 (U b139 1) (J 261585 (U b140 0) (J 269777 (U b140 1) (J 277969 (U b141 0) (J 286161 (U b141 1) (J 294353 (U b142 0) (U b143 0))))))

private theorem s67 : R (pf29 2130978) 196049 Z 2 :=
  J 204241 (U b136 1) (J 212433 (U b137 0) (J 220625 (U b137 1) (J 228817 (U b138 0) (J 237009 (U b138 1) (J 245201 (U b139 0) s66)))))

private theorem s68 : R (pf29 2130978) 253 Z 2 :=
  J 155089 (U b133 1) (J 163281 (U b134 0) (J 171473 (U b134 1) (J 179665 (U b135 0) (J 187857 (U b135 1) (J 196049 (U b136 0) s67)))))

private theorem s69 : R (pf28 33826) 251 253 3 :=
  takeP (pf28 33826) 125 2 (addE 1 s65 (addE 2 (liftRange 1 s68) (addE 3 (liftRange 1 (U b143 1)) (addE 4 (liftRange 1 (U b143 2)) (finishP (pf28 33826) 250 5 2 (by decide +kernel))))))

private theorem s70 : R (pf28 33826) 251 507 3 :=
  J 379 (J 315 (J 283 (J 267 (J 259 (J 255 (J 253 s69 (U b143 3)) (U b144 0)) (U b144 1)) (U b144 2)) (U b144 3)) (U b145 0)) (U b145 1)

private theorem s71 : R (pf0 1058) 179 181 4 :=
  takeP (pf0 1058) 89 3 (addE 1 (liftRange 2 (J 251 (U b131 8) (J 763 (J 507 s70 (U b146 0)) (U b146 1)))) (addE 2 (liftRange 2 (U b146 2)) (addE 3 (liftRange 2 (U b146 3)) (addE 4 (liftRange 2 (U b146 4)) (addE 5 (liftRange 2 (U b146 5)) (finishP (pf0 1058) 178 6 3 (by decide +kernel)))))))

private theorem s72 : R (pf30 33826) 183 Z 3 :=
  J 247 (U b146 6) (J 759 (J 503 (J 375 (J 311 (J 279 (U b147 0) (U b147 1)) (U b148 0)) (U b149 0)) (U b149 1)) (U b149 2))

private theorem s73 : R (pf0 1058) 181 183 4 :=
  takeP (pf0 1058) 90 3 (addE 1 (liftRange 2 s72) (addE 2 (liftRange 2 (U b149 3)) (addE 3 (liftRange 2 (U b149 4)) (addE 4 (liftRange 2 (U b149 5)) (addE 5 (liftRange 2 (U b149 6)) (finishP (pf0 1058) 180 6 3 (by decide +kernel)))))))

private theorem s74 : R (pf31 33826) 193 Z 3 :=
  J 231 (U b149 10) (J 743 (J 487 (J 359 (J 295 (J 263 (U b150 0) (U b151 0)) (U b151 1)) (U b152 0)) (U b152 1)) (U b152 2))

private theorem s75 : R (pf0 1058) 191 193 4 :=
  takeP (pf0 1058) 95 3 (addE 1 (liftRange 2 s74) (addE 2 (liftRange 2 (U b152 3)) (addE 3 (liftRange 2 (U b152 4)) (addE 4 (liftRange 2 (U b152 5)) (addE 5 (liftRange 2 (U b152 6)) (finishP (pf0 1058) 190 6 3 (by decide +kernel)))))))

private theorem s76 : R (pf33 1082402) 276873 Z 2 :=
  J 285065 (U b159 1) (J 293257 (U b160 0) (J 301449 (U b160 1) (J 309641 (U b161 0) (J 317833 (U b161 1) (J 326025 (U b162 0) (U b163 0))))))

private theorem s77 : R (pf33 1082402) 227721 Z 2 :=
  J 235913 (U b156 1) (J 244105 (U b157 0) (J 252297 (U b157 1) (J 260489 (U b158 0) (J 268681 (U b158 1) (J 276873 (U b159 0) s76)))))

private theorem s78 : R (pf33 1082402) 178569 Z 2 :=
  J 186761 (U b153 1) (J 194953 (U b154 0) (J 203145 (U b154 1) (J 211337 (U b155 0) (J 219529 (U b155 1) (J 227721 (U b156 0) s77)))))

private theorem s79 : R (pf32 33826) 227 229 3 :=
  takeP (pf32 33826) 113 2 (addE 1 (liftRange 1 (J 170377 (U b152 8) (J 178569 (U b153 0) s78))) (addE 2 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 3 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 4 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (finishP (pf32 33826) 226 5 2 (by decide +kernel))))))

private theorem s80 : R (pf32 33826) 227 483 3 :=
  J 355 (J 291 (J 259 (J 243 (J 235 (J 231 (J 229 s79 (U b164 0)) (U b164 1)) (U b164 2)) (U b164 3)) (U b165 0)) (U b165 1)) (U b166 0)

private theorem s81 : R (pf0 1058) 193 195 4 :=
  takeP (pf0 1058) 96 3 (addE 1 (liftRange 2 (J 227 (U b152 7) (J 739 (J 483 s80 (U b166 1)) (U b166 2)))) (addE 2 (liftRange 2 (U b166 3)) (addE 3 (liftRange 2 (U b166 4)) (addE 4 (liftRange 2 (U b166 5)) (addE 5 (liftRange 2 (U b166 6)) (finishP (pf0 1058) 192 6 3 (by decide +kernel)))))))

private theorem s82 : R (pf34 33826) 223 Z 3 :=
  J 735 (J 479 (J 351 (J 287 (J 255 (J 239 (U b167 0) (U b168 0)) (U b168 1)) (U b168 2)) (U b169 0)) (U b169 1)) (U b169 2)

private theorem s83 : R (pf0 1058) 197 199 4 :=
  takeP (pf0 1058) 98 3 (addE 1 (liftRange 2 (J 223 (U b166 8) s82)) (addE 2 (liftRange 2 (U b169 3)) (addE 3 (liftRange 2 (U b169 4)) (addE 4 (liftRange 2 (U b169 5)) (addE 5 (liftRange 2 (U b169 6)) (finishP (pf0 1058) 196 6 3 (by decide +kernel)))))))

private theorem s84 : R (pf35 33826) 201 Z 3 :=
  J 219 (U b169 7) (J 731 (J 475 (J 347 (J 283 (J 251 (U b170 0) (U b171 0)) (U b171 1)) (U b172 0)) (U b172 1)) (U b172 2))

private theorem s85 : R (pf0 1058) 199 201 4 :=
  takeP (pf0 1058) 99 3 (addE 1 (liftRange 2 s84) (addE 2 (liftRange 2 (U b172 3)) (addE 3 (liftRange 2 (U b172 4)) (addE 4 (liftRange 2 (U b172 5)) (addE 5 (liftRange 2 (U b172 6)) (finishP (pf0 1058) 198 6 3 (by decide +kernel)))))))

private theorem s86 : R (pf0 1058) 169 201 4 :=
  J 185 (J 177 (J 173 (U b121 6) (J 175 s64 (U b131 6))) (J 181 (J 179 (U b131 7) s71) (J 183 s73 (U b149 7)))) (J 193 (J 189 (U b149 8) (J 191 (U b149 9) s75)) (J 197 (J 195 s81 (U b166 7)) (J 199 s83 s85)))

private theorem s87 : R (pf0 1058) 211 213 4 :=
  takeP (pf0 1058) 105 3 (addE 1 (liftRange 2 (J 725 (J 469 (J 341 (U b173 0) (U b174 0)) (U b174 1)) (U b174 2))) (addE 2 (liftRange 2 (U b174 3)) (addE 3 (liftRange 2 (U b174 4)) (addE 4 (liftRange 2 (U b174 5)) (finishP (pf0 1058) 210 5 3 (by decide +kernel))))))

private theorem s88 : R (pf0 1058) 223 225 4 :=
  takeP (pf0 1058) 111 3 (addE 1 (liftRange 2 (J 737 (J 481 (J 353 (U b175 0) (U b176 0)) (U b176 1)) (U b176 2))) (addE 2 (liftRange 2 (U b176 3)) (addE 3 (liftRange 2 (U b176 4)) (addE 4 (liftRange 2 (U b176 5)) (finishP (pf0 1058) 222 5 3 (by decide +kernel))))))

private theorem s89 : R (pf0 1058) 227 229 4 :=
  takeP (pf0 1058) 113 3 (addE 1 (liftRange 2 (J 741 (J 485 (J 357 (U b177 0) (U b178 0)) (U b178 1)) (U b178 2))) (addE 2 (liftRange 2 (U b178 3)) (addE 3 (liftRange 2 (U b178 4)) (addE 4 (liftRange 2 (U b178 5)) (finishP (pf0 1058) 226 5 3 (by decide +kernel))))))

private theorem s90 : R (pf0 1058) 229 231 4 :=
  takeP (pf0 1058) 114 3 (addE 1 (liftRange 2 (J 743 (J 487 (J 359 (U b179 0) (U b179 1)) (U b179 2)) (U b179 3))) (addE 2 (liftRange 2 (U b180 0)) (addE 3 (liftRange 2 (U b180 1)) (addE 4 (liftRange 2 (U b180 2)) (finishP (pf0 1058) 228 5 3 (by decide +kernel))))))

private theorem s91 : R (pf0 1058) 201 233 4 :=
  J 217 (J 209 (U b172 7) (J 213 (J 211 (U b172 8) s87) (U b174 6))) (J 225 (J 221 (U b174 7) (J 223 (U b174 8) s88)) (J 229 (J 227 (U b176 6) s89) (J 231 s90 (U b180 3))))

private theorem s92 : R (pf0 1058) 233 235 4 :=
  takeP (pf0 1058) 116 3 (addE 1 (liftRange 2 (J 747 (J 491 (U b180 4) (U b180 5)) (U b180 6))) (addE 2 (liftRange 2 (U b180 7)) (addE 3 (liftRange 2 (U b180 8)) (addE 4 (liftRange 2 (U b180 9)) (finishP (pf0 1058) 232 5 3 (by decide +kernel))))))

private theorem s93 : R (pf0 1058) 233 297 4 :=
  J 265 (J 249 (J 241 (J 237 (J 235 s92 (U b180 10)) (U b181 0)) (U b182 0)) (J 257 (U b183 0) (J 261 (U b184 0) (U b185 0)))) (J 281 (J 273 (J 269 (U b185 1) (J 271 (U b186 0) (U b186 1))) (U b187 0)) (J 289 (U b188 0) (U b189 0)))

private theorem s94 : R (pf0 1058) 105 Z 4 :=
  J 169 (J 137 (J 121 (U b87 1) (J 129 (U b87 2) (J 133 (J 131 (U b87 3) s42) (U b89 3)))) s59) (J 233 (J 201 s86 s91) (J 297 s93 (J 361 (J 329 (J 313 (U b189 1) (U b190 0)) (U b191 0)) (U b192 0))))

private theorem s95 : R (pf4 34) 7 9 5 :=
  takeP (pf4 34) 3 4 (addE 1 (liftRange 3 (J 105 (U b87 0) s94)) (addE 2 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 3 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 4 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 5 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 6 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 7 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 8 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 9 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 10 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 11 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 12 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 13 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 14 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 15 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 16 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 17 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (finishP (pf4 34) 6 18 4 (by decide +kernel)))))))))))))))))))

private theorem s96 : R (pf41 33826) 21 Z 3 :=
  J 209 (U b192 3) (J 721 (J 465 (J 337 (J 273 (J 241 (U b192 4) (U b193 0)) (U b193 1)) (U b194 0)) (U b194 1)) (U b194 2))

private theorem s97 : R (pf5 1058) 19 21 4 :=
  takeP (pf5 1058) 9 3 (addE 1 (liftRange 2 s96) (addE 2 (liftRange 2 (U b194 3)) (addE 3 (liftRange 2 (U b194 4)) (addE 4 (liftRange 2 (U b194 5)) (addE 5 (liftRange 2 (U b194 6)) (addE 6 (liftRange 2 (U b194 7)) (addE 7 (liftRange 2 (U b194 8)) (addE 8 (liftRange 2 (U b194 9)) (addE 9 (liftRange 2 (U b194 10)) (addE 10 (liftRange 2 (U b194 11)) (addE 11 (liftRange 2 (U b194 12)) (finishP (pf5 1058) 18 12 3 (by decide +kernel)))))))))))))

private theorem s98 : R (pf5 1058) 23 25 4 :=
  takeP (pf5 1058) 11 3 (addE 1 (liftRange 2 (U b195 0)) (addE 2 (liftRange 2 (U b196 0)) (addE 3 (liftRange 2 (U b196 1)) (addE 4 (liftRange 2 (U b196 2)) (addE 5 (liftRange 2 (U b196 3)) (addE 6 (liftRange 2 (U b196 4)) (addE 7 (liftRange 2 (U b196 5)) (addE 8 (liftRange 2 (U b196 6)) (addE 9 (liftRange 2 (U b196 7)) (addE 10 (liftRange 2 (U b196 8)) (finishP (pf5 1058) 22 11 3 (by decide +kernel))))))))))))

private theorem s99 : R (pf5 1058) 19 Z 4 :=
  J 21 s97 (J 23 (U b194 13) (J 25 s98 (J 27 (U b196 9) (J 29 (U b196 10) (J 31 (U b196 11) (J 33 (U b197 0) (U b198 0)))))))

private theorem s100 : R (pf5 2082) 23 25 4 :=
  takeP (pf5 2082) 11 3 (addE 1 (liftRange 2 (J 167 (U b198 3) (J 679 (J 423 (U b199 0) (U b199 1)) (U b199 2)))) (addE 2 (liftRange 2 (U b199 3)) (addE 3 (liftRange 2 (U b199 4)) (addE 4 (liftRange 2 (U b199 5)) (addE 5 (liftRange 2 (U b200 0)) (addE 6 (liftRange 2 (U b200 1)) (addE 7 (liftRange 2 (U b200 2)) (addE 8 (liftRange 2 (U b200 3)) (addE 9 (liftRange 2 (U b200 4)) (finishP (pf5 2082) 22 10 3 (by decide +kernel)))))))))))

private theorem s101 : R (pf5 2082) 13 Z 4 :=
  J 21 (U b198 1) (J 23 (U b198 2) (J 25 s100 (J 27 (U b200 5) (J 29 (U b200 6) (J 31 (U b200 7) (J 33 (U b200 8) (U b201 0)))))))

private theorem s102 : N (pf5 3106) 13 4 :=
  liftRange 3 (J 21 (U b201 1) (J 23 (U b201 2) (J 25 (U b201 3) (J 27 (U b201 4) (J 29 (U b201 5) (J 31 (U b201 6) (U b202 0)))))))

private theorem s103 : R (pf4 34) 11 13 5 :=
  takeP (pf4 34) 5 4 (addE 1 (liftRange 3 (J 19 (U b192 2) s99)) (addE 2 (liftRange 3 s101) (addE 3 s102 (addE 4 (liftRange 3 (U b202 1)) (addE 5 (liftRange 3 (U b202 2)) (addE 6 (liftRange 3 (U b202 3)) (addE 7 (liftRange 3 (U b202 4)) (addE 8 (liftRange 3 (U b202 5)) (addE 9 (liftRange 3 (U b202 6)) (addE 10 (liftRange 3 (U b202 7)) (addE 11 (liftRange 3 (U b202 8)) (addE 12 (liftRange 3 (U b202 9)) (addE 13 (liftRange 3 (U b202 10)) (finishP (pf4 34) 10 14 4 (by decide +kernel)))))))))))))))

private theorem s104 : R (pf12 1058) 17 19 4 :=
  takeP (pf12 1058) 8 3 (addE 1 (liftRange 2 (U b203 0)) (addE 2 (liftRange 2 (U b204 0)) (addE 3 (liftRange 2 (U b204 1)) (addE 4 (liftRange 2 (U b204 2)) (addE 5 (liftRange 2 (U b204 3)) (addE 6 (liftRange 2 (U b204 4)) (addE 7 (liftRange 2 (U b204 5)) (addE 8 (liftRange 2 (U b204 6)) (addE 9 (liftRange 2 (U b204 7)) (addE 10 (liftRange 2 (U b204 8)) (addE 11 (liftRange 2 (U b204 9)) (finishP (pf12 1058) 16 12 3 (by decide +kernel)))))))))))))

private theorem s105 : R (pf12 1058) 19 21 4 :=
  takeP (pf12 1058) 9 3 (addE 1 (liftRange 2 (U b205 0)) (addE 2 (liftRange 2 (U b205 1)) (addE 3 (liftRange 2 (U b205 2)) (addE 4 (liftRange 2 (U b205 3)) (addE 5 (liftRange 2 (U b205 4)) (addE 6 (liftRange 2 (U b205 5)) (addE 7 (liftRange 2 (U b205 6)) (addE 8 (liftRange 2 (U b205 7)) (addE 9 (liftRange 2 (U b205 8)) (addE 10 (liftRange 2 (U b205 9)) (addE 11 (liftRange 2 (U b205 10)) (finishP (pf12 1058) 18 12 3 (by decide +kernel)))))))))))))

private theorem s106 : R (pf12 2082) 17 19 4 :=
  takeP (pf12 2082) 8 3 (addE 1 (liftRange 2 (J 157 (U b207 2) (J 669 (J 413 (U b208 0) (U b208 1)) (U b208 2)))) (addE 2 (liftRange 2 (U b208 3)) (addE 3 (liftRange 2 (U b208 4)) (addE 4 (liftRange 2 (U b208 5)) (addE 5 (liftRange 2 (U b209 0)) (addE 6 (liftRange 2 (U b209 1)) (addE 7 (liftRange 2 (U b209 2)) (addE 8 (liftRange 2 (U b209 3)) (addE 9 (liftRange 2 (U b209 4)) (addE 10 (liftRange 2 (U b209 5)) (finishP (pf12 2082) 16 11 3 (by decide +kernel))))))))))))

private theorem s107 : R (pf4 34) 13 15 5 :=
  takeP (pf4 34) 6 4 (addE 1 (liftRange 3 (J 17 (U b202 11) (J 19 s104 (J 21 s105 (J 23 (U b205 11) (J 25 (U b206 0) (U b207 0))))))) (addE 2 (liftRange 3 (J 17 (U b207 1) (J 19 s106 (J 21 (U b209 6) (U b210 0))))) (addE 3 (liftRange 3 (U b211 0)) (addE 4 (liftRange 3 (U b211 1)) (addE 5 (liftRange 3 (U b211 2)) (addE 6 (liftRange 3 (U b211 3)) (addE 7 (liftRange 3 (U b211 4)) (addE 8 (liftRange 3 (U b211 5)) (addE 9 (liftRange 3 (U b211 6)) (addE 10 (liftRange 3 (U b211 7)) (addE 11 (liftRange 3 (U b211 8)) (addE 12 (liftRange 3 (U b211 9)) (finishP (pf4 34) 12 13 4 (by decide +kernel))))))))))))))

private theorem s108 : R (pf4 34) 17 19 5 :=
  takeP (pf4 34) 8 4 (addE 1 (liftRange 3 (J 21 (U b212 0) (U b213 0))) (addE 2 (liftRange 3 (U b214 0)) (addE 3 (liftRange 3 (U b214 1)) (addE 4 (liftRange 3 (U b214 2)) (addE 5 (liftRange 3 (U b214 3)) (addE 6 (liftRange 3 (U b214 4)) (addE 7 (liftRange 3 (U b214 5)) (addE 8 (liftRange 3 (U b214 6)) (addE 9 (liftRange 3 (U b214 7)) (addE 10 (liftRange 3 (U b214 8)) (addE 11 (liftRange 3 (U b214 9)) (finishP (pf4 34) 16 12 4 (by decide +kernel)))))))))))))

private theorem s109 : R (pf4 34) 7 Z 5 :=
  J 9 s95 (J 11 (U b192 1) (J 13 s103 (J 15 s107 (J 17 (U b211 10) (J 19 s108 (U b215 0))))))

private theorem s110 : R (pf5 1090) 53 55 4 :=
  takeP (pf5 1090) 26 3 (addE 1 (liftRange 2 (J 217 (U b216 3) (J 729 (J 473 (J 345 (U b216 4) (U b217 0)) (U b217 1)) (U b217 2)))) (addE 2 (liftRange 2 (U b217 3)) (addE 3 (liftRange 2 (U b217 4)) (addE 4 (liftRange 2 (U b217 5)) (addE 5 (liftRange 2 (U b217 6)) (addE 6 (liftRange 2 (U b217 7)) (addE 7 (liftRange 2 (U b217 8)) (finishP (pf5 1090) 52 8 3 (by decide +kernel)))))))))

private theorem s111 : R (pf5 1090) 93 Z 4 :=
  J 95 (U b224 2) (J 97 (U b224 3) (J 99 (U b224 4) (J 101 (U b224 5) (J 165 (J 133 (U b225 0) (U b225 1)) (U b225 2)))))

private theorem s112 : R (pf5 1090) 79 Z 4 :=
  J 81 (U b223 0) (J 83 (U b223 1) (J 85 (U b223 2) (J 87 (U b223 3) (J 89 (U b223 4) (J 91 (U b224 0) (J 93 (U b224 1) s111))))))

private theorem s113 : R (pf5 1090) 65 Z 4 :=
  J 67 (U b219 2) (J 69 (U b220 0) (J 71 (U b220 1) (J 73 (U b221 0) (J 75 (U b222 0) (J 77 (U b222 1) (J 79 (U b222 2) s112))))))

private theorem s114 : R (pf5 1090) 51 Z 4 :=
  J 53 (U b216 2) (J 55 s110 (J 57 (U b217 9) (J 59 (U b217 10) (J 61 (U b218 0) (J 63 (U b219 0) (J 65 (U b219 1) s113))))))

private theorem s115 : R (pf48 1083458) 1089 Z 2 :=
  J 56143 (U b225 9) (J 64335 (U b226 0) (J 72527 (U b226 1) (J 80719 (U b226 2) (J 88911 (U b227 0) (J 97103 (U b227 1) (U b228 0))))))

private theorem s116 : R (pf47 34882) 1087 1089 3 :=
  takeP (pf47 34882) 543 2 (addE 1 (liftRange 1 s115) (addE 2 (liftRange 1 (U b228 1)) (finishP (pf47 34882) 1086 3 2 (by decide +kernel))))

private theorem s117 : N (pf49 1083458) 1095 2 :=
  liftRange 1 (J 43749 (U b228 4) (J 51941 (U b228 5) (J 60133 (U b228 6) (J 68325 (U b229 0) (J 76517 (U b229 1) (U b230 0))))))

private theorem s118 : R (pf47 34882) 1093 1095 3 :=
  takeP (pf47 34882) 546 2 (addE 1 s117 (addE 2 (liftRange 1 (U b230 1)) (finishP (pf47 34882) 1092 3 2 (by decide +kernel))))

private theorem s119 : R (pf47 34882) 1067 1131 3 :=
  J 1099 (J 1083 (U b225 7) (J 1091 (J 1087 (U b225 8) (J 1089 s116 (U b228 2))) (J 1095 (J 1093 (U b228 3) s118) (U b230 2)))) (U b231 0)

private theorem s120 : R (pf47 34882) 1067 Z 3 :=
  J 1579 (J 1323 (J 1195 (J 1131 s119 (U b231 1)) (U b232 0)) (U b233 0)) (J 2091 (J 1835 (U b234 0) (U b235 0)) (J 2603 (J 2347 (U b236 0) (U b237 0)) (U b237 1)))

private theorem s121 : R (pf5 2114) 67 69 4 :=
  takeP (pf5 2114) 33 3 (addE 1 (liftRange 2 (J 1067 (U b225 6) s120)) (addE 2 (liftRange 2 (U b237 2)) (addE 3 (liftRange 2 (U b237 3)) (addE 4 (liftRange 2 (U b237 4)) (addE 5 (liftRange 2 (U b237 5)) (addE 6 (liftRange 2 (U b237 6)) (finishP (pf5 2114) 66 7 3 (by decide +kernel))))))))

private theorem s122 : N (pf51 1116226) 645 2 :=
  liftRange 1 (J 60259 (U b237 12) (J 68451 (U b238 0) (J 76643 (U b238 1) (J 84835 (U b239 0) (J 93027 (U b239 1) (U b240 0))))))

private theorem s123 : R (pf50 67650) 643 645 3 :=
  takeP (pf50 67650) 321 2 (addE 1 s122 (addE 2 (liftRange 1 (U b240 1)) (finishP (pf50 67650) 642 3 2 (by decide +kernel))))

private theorem s124 : R (pf50 67650) 637 893 3 :=
  J 765 (J 701 (J 669 (J 653 (J 645 (J 641 (U b237 10) (J 643 (U b237 11) s123)) (U b240 2)) (U b240 3)) (U b240 4)) (U b240 5)) (U b240 6)

private theorem s125 : R (pf5 2114) 71 73 4 :=
  takeP (pf5 2114) 35 3 (addE 1 (liftRange 2 (U b237 8)) (addE 2 (liftRange 2 (J 637 (U b237 9) (J 1149 (J 893 s124 (U b240 7)) (U b240 8)))) (addE 3 (liftRange 2 (U b240 9)) (addE 4 (liftRange 2 (U b240 10)) (addE 5 (liftRange 2 (U b240 11)) (finishP (pf5 2114) 70 6 3 (by decide +kernel)))))))

private theorem s126 : R (pf5 2114) 73 75 4 :=
  takeP (pf5 2114) 36 3 (addE 1 (liftRange 2 (J 467 (U b240 12) (J 979 (J 723 (J 595 (U b241 0) (U b241 1)) (U b242 0)) (U b242 1)))) (addE 2 (liftRange 2 (U b242 2)) (addE 3 (liftRange 2 (U b242 3)) (addE 4 (liftRange 2 (U b242 4)) (addE 5 (liftRange 2 (U b242 5)) (finishP (pf5 2114) 72 6 3 (by decide +kernel)))))))

private theorem s127 : R (pf5 2114) 95 Z 4 :=
  J 97 (U b243 3) (J 99 (U b243 4) (J 101 (U b243 5) (J 165 (J 133 (J 117 (U b244 0) (U b245 0)) (U b245 1)) (U b245 2))))

private theorem s128 : R (pf5 2114) 81 Z 4 :=
  J 83 (U b242 9) (J 85 (U b242 10) (J 87 (U b242 11) (J 89 (U b242 12) (J 91 (U b243 0) (J 93 (U b243 1) (J 95 (U b243 2) s127))))))

private theorem s129 : R (pf5 2114) 65 Z 4 :=
  J 67 (U b225 5) (J 69 s121 (J 71 (U b237 7) (J 73 s125 (J 75 s126 (J 77 (U b242 6) (J 79 (U b242 7) (J 81 (U b242 8) s128)))))))

private theorem s130 : R (pf4 66) 11 13 5 :=
  takeP (pf4 66) 5 4 (addE 1 (liftRange 3 (J 43 (U b215 3) (J 45 (U b215 4) (J 47 (U b215 5) (J 49 (U b216 0) (J 51 (U b216 1) s114)))))) (addE 2 (liftRange 3 (J 63 (U b225 3) (J 65 (U b225 4) s129))) (addE 3 (liftRange 3 (U b245 3)) (addE 4 (liftRange 3 (U b245 4)) (addE 5 (liftRange 3 (U b245 5)) (addE 6 (liftRange 3 (U b245 6)) (addE 7 (liftRange 3 (U b245 7)) (addE 8 (liftRange 3 (U b245 8)) (addE 9 (liftRange 3 (U b245 9)) (addE 10 (liftRange 3 (U b245 10)) (addE 11 (liftRange 3 (U b245 11)) (addE 12 (liftRange 3 (U b245 12)) (addE 13 (liftRange 3 (U b245 13)) (finishP (pf4 66) 10 14 4 (by decide +kernel)))))))))))))))

private theorem s131 : R (pf12 1090) 31 33 4 :=
  takeP (pf12 1090) 15 3 (addE 1 (liftRange 2 (J 225 (U b245 16) (J 737 (J 481 (J 353 (U b246 0) (U b247 0)) (U b247 1)) (U b247 2)))) (addE 2 (liftRange 2 (U b247 3)) (addE 3 (liftRange 2 (U b247 4)) (addE 4 (liftRange 2 (U b247 5)) (addE 5 (liftRange 2 (U b247 6)) (addE 6 (liftRange 2 (U b247 7)) (addE 7 (liftRange 2 (U b247 8)) (addE 8 (liftRange 2 (U b247 9)) (finishP (pf12 1090) 30 9 3 (by decide +kernel))))))))))

private theorem s132 : R (pf12 1090) 41 Z 4 :=
  J 43 (U b249 0) (J 45 (U b249 1) (J 47 (U b249 2) (J 49 (U b250 0) (J 51 (U b250 1) (J 53 (U b250 2) (J 55 (U b250 3) (U b251 0)))))))

private theorem s133 : R (pf12 1090) 15 Z 4 :=
  J 29 (U b245 14) (J 31 (U b245 15) (J 33 s131 (J 35 (U b247 10) (J 37 (U b247 11) (J 39 (U b248 0) (J 41 (U b248 1) s132))))))

private theorem s134 : R (pf4 66) 13 15 5 :=
  takeP (pf4 66) 6 4 (addE 1 (liftRange 3 s133) (addE 2 (liftRange 3 (U b252 0)) (addE 3 (liftRange 3 (U b252 1)) (addE 4 (liftRange 3 (U b252 2)) (addE 5 (liftRange 3 (U b252 3)) (addE 6 (liftRange 3 (U b252 4)) (addE 7 (liftRange 3 (U b252 5)) (addE 8 (liftRange 3 (U b252 6)) (addE 9 (liftRange 3 (U b252 7)) (addE 10 (liftRange 3 (U b252 8)) (addE 11 (liftRange 3 (U b252 9)) (addE 12 (liftRange 3 (U b252 10)) (finishP (pf4 66) 12 13 4 (by decide +kernel))))))))))))))

private theorem s135 : R (pf45 1090) 19 Z 4 :=
  J 21 (U b252 12) (J 23 (U b252 13) (J 25 (U b253 0) (J 27 (U b253 1) (J 29 (U b253 2) (J 31 (U b253 3) (J 33 (U b254 0) (U b255 0)))))))

private theorem s136 : R (pf55 1116226) 125915 Z 2 :=
  J 134107 (U b258 0) (J 142299 (U b258 1) (J 150491 (U b259 0) (J 158683 (U b259 1) (J 166875 (U b260 0) (J 175067 (U b260 1) (U b261 0))))))

private theorem s137 : N (pf55 1116226) 183 2 :=
  liftRange 1 (J 93147 (U b255 5) (J 101339 (U b256 0) (J 109531 (U b256 1) (J 117723 (U b257 0) (J 125915 (U b257 1) s136)))))

private theorem s138 : R (pf54 67650) 181 183 3 :=
  takeP (pf54 67650) 90 2 (addE 1 s137 (addE 2 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 3 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (finishP (pf54 67650) 180 4 2 (by decide +kernel)))))

private theorem s139 : R (pf54 67650) 181 437 3 :=
  J 309 (J 245 (J 213 (J 197 (J 189 (J 185 (J 183 s138 (U b261 1)) (U b261 2)) (U b261 3)) (U b261 4)) (U b261 5)) (U b261 6)) (U b261 7)

private theorem s140 : R (pf45 2114) 23 25 4 :=
  takeP (pf45 2114) 11 3 (addE 1 (liftRange 2 (U b255 3)) (addE 2 (liftRange 2 (J 181 (U b255 4) (J 693 (J 437 s139 (U b261 8)) (U b261 9)))) (addE 3 (liftRange 2 (U b261 10)) (addE 4 (liftRange 2 (U b261 11)) (addE 5 (liftRange 2 (U b261 12)) (addE 6 (liftRange 2 (U b261 13)) (addE 7 (liftRange 2 (U b261 14)) (addE 8 (liftRange 2 (U b261 15)) (finishP (pf45 2114) 22 9 3 (by decide +kernel))))))))))

private theorem s141 : R (pf45 2114) 19 Z 4 :=
  J 21 (U b255 1) (J 23 (U b255 2) (J 25 s140 (J 27 (U b261 16) (J 29 (U b261 17) (J 31 (U b262 0) (J 33 (U b262 1) (U b263 0)))))))

private theorem s142 : R (pf4 66) 17 19 5 :=
  takeP (pf4 66) 8 4 (addE 1 (liftRange 3 s135) (addE 2 (liftRange 3 s141) (addE 3 (liftRange 3 (U b263 1)) (addE 4 (liftRange 3 (U b264 0)) (addE 5 (liftRange 3 (U b264 1)) (addE 6 (liftRange 3 (U b264 2)) (addE 7 (liftRange 3 (U b264 3)) (addE 8 (liftRange 3 (U b264 4)) (addE 9 (liftRange 3 (U b264 5)) (addE 10 (liftRange 3 (U b264 6)) (finishP (pf4 66) 16 11 4 (by decide +kernel))))))))))))

private theorem s143 : R (pf4 66) 19 21 5 :=
  takeP (pf4 66) 9 4 (addE 1 (liftRange 3 (J 23 (U b264 7) (J 25 (U b264 8) (J 27 (U b264 9) (J 29 (U b264 10) (J 31 (U b265 0) (U b266 0))))))) (addE 2 (liftRange 3 (U b267 0)) (addE 3 (liftRange 3 (U b267 1)) (addE 4 (liftRange 3 (U b267 2)) (addE 5 (liftRange 3 (U b267 3)) (addE 6 (liftRange 3 (U b267 4)) (addE 7 (liftRange 3 (U b267 5)) (addE 8 (liftRange 3 (U b267 6)) (addE 9 (liftRange 3 (U b267 7)) (addE 10 (liftRange 3 (U b267 8)) (finishP (pf4 66) 18 11 4 (by decide +kernel))))))))))))

private theorem s144 : R (pf4 66) 23 25 5 :=
  takeP (pf4 66) 11 4 (addE 1 (liftRange 3 (U b268 0)) (addE 2 (liftRange 3 (U b268 1)) (addE 3 (liftRange 3 (U b268 2)) (addE 4 (liftRange 3 (U b268 3)) (addE 5 (liftRange 3 (U b268 4)) (addE 6 (liftRange 3 (U b268 5)) (addE 7 (liftRange 3 (U b268 6)) (addE 8 (liftRange 3 (U b268 7)) (addE 9 (liftRange 3 (U b268 8)) (finishP (pf4 66) 22 10 4 (by decide +kernel)))))))))))

private theorem s145 : R (pf4 66) 9 Z 5 :=
  J 11 (U b215 2) (J 13 s130 (J 15 s134 (J 17 (U b252 11) (J 19 s142 (J 21 s143 (J 23 (U b267 9) (J 25 s144 (U b269 0))))))))

private theorem s146 : R (pf4 66) 7 Z 5 :=
  J 9 (U b215 1) s145

private theorem s147 : R (pf4 98) 11 13 5 :=
  takeP (pf4 98) 5 4 (addE 1 (liftRange 3 (U b269 3)) (addE 2 (liftRange 3 (U b269 4)) (addE 3 (liftRange 3 (U b269 5)) (addE 4 (liftRange 3 (U b269 6)) (addE 5 (liftRange 3 (U b269 7)) (addE 6 (liftRange 3 (U b269 8)) (addE 7 (liftRange 3 (U b269 9)) (addE 8 (liftRange 3 (U b269 10)) (addE 9 (liftRange 3 (U b269 11)) (addE 10 (liftRange 3 (U b269 12)) (addE 11 (liftRange 3 (U b269 13)) (addE 12 (liftRange 3 (U b269 14)) (finishP (pf4 98) 10 13 4 (by decide +kernel))))))))))))))

private theorem s148 : R (pf12 1122) 55 Z 4 :=
  J 57 (U b270 4) (J 59 (U b270 5) (J 61 (U b270 6) (J 63 (U b271 0) (J 65 (U b271 1) (J 67 (U b271 2) (J 69 (U b271 3) (U b272 0)))))))

private theorem s149 : R (pf12 1122) 41 Z 4 :=
  J 43 (U b269 28) (J 45 (U b269 29) (J 47 (U b269 30) (J 49 (U b270 0) (J 51 (U b270 1) (J 53 (U b270 2) (J 55 (U b270 3) s148))))))

private theorem s150 : R (pf12 1122) 27 Z 4 :=
  J 29 (U b269 21) (J 31 (U b269 22) (J 33 (U b269 23) (J 35 (U b269 24) (J 37 (U b269 25) (J 39 (U b269 26) (J 41 (U b269 27) s149))))))

private theorem s151 : N (pf12 1122) 15 4 :=
  liftRange 3 (J 17 (U b269 15) (J 19 (U b269 16) (J 21 (U b269 17) (J 23 (U b269 18) (J 25 (U b269 19) (J 27 (U b269 20) s150))))))

private theorem s152 : R (pf4 98) 13 15 5 :=
  takeP (pf4 98) 6 4 (addE 1 s151 (addE 2 (liftRange 3 (U b272 1)) (addE 3 (liftRange 3 (U b272 2)) (addE 4 (liftRange 3 (U b272 3)) (addE 5 (liftRange 3 (U b272 4)) (addE 6 (liftRange 3 (U b272 5)) (addE 7 (liftRange 3 (U b272 6)) (addE 8 (liftRange 3 (U b272 7)) (addE 9 (liftRange 3 (U b272 8)) (addE 10 (liftRange 3 (U b272 9)) (addE 11 (liftRange 3 (U b272 10)) (finishP (pf4 98) 12 12 4 (by decide +kernel)))))))))))))

private theorem s153 : R (pf45 1122) 21 Z 4 :=
  J 23 (U b272 13) (J 25 (U b272 14) (J 27 (U b272 15) (J 29 (U b272 16) (J 31 (U b273 0) (J 33 (U b273 1) (U b274 0))))))

private theorem s154 : R (pf4 98) 17 19 5 :=
  takeP (pf4 98) 8 4 (addE 1 (liftRange 3 (J 21 (U b272 12) s153)) (addE 2 (liftRange 3 (U b274 1)) (addE 3 (liftRange 3 (U b274 2)) (addE 4 (liftRange 3 (U b274 3)) (addE 5 (liftRange 3 (U b274 4)) (addE 6 (liftRange 3 (U b274 5)) (addE 7 (liftRange 3 (U b274 6)) (addE 8 (liftRange 3 (U b274 7)) (addE 9 (liftRange 3 (U b274 8)) (addE 10 (liftRange 3 (U b274 9)) (finishP (pf4 98) 16 11 4 (by decide +kernel))))))))))))

private theorem s155 : R (pf4 98) 19 21 5 :=
  takeP (pf4 98) 9 4 (addE 1 (liftRange 3 (J 23 (U b274 10) (J 25 (U b275 0) (U b276 0)))) (addE 2 (liftRange 3 (U b276 1)) (addE 3 (liftRange 3 (U b276 2)) (addE 4 (liftRange 3 (U b276 3)) (addE 5 (liftRange 3 (U b276 4)) (addE 6 (liftRange 3 (U b276 5)) (addE 7 (liftRange 3 (U b276 6)) (addE 8 (liftRange 3 (U b276 7)) (addE 9 (liftRange 3 (U b276 8)) (finishP (pf4 98) 18 10 4 (by decide +kernel)))))))))))

private theorem s156 : R (pf4 98) 23 25 5 :=
  takeP (pf4 98) 11 4 (addE 1 (liftRange 3 (U b277 0)) (addE 2 (liftRange 3 (U b277 1)) (addE 3 (liftRange 3 (U b277 2)) (addE 4 (liftRange 3 (U b277 3)) (addE 5 (liftRange 3 (U b277 4)) (addE 6 (liftRange 3 (U b277 5)) (addE 7 (liftRange 3 (U b277 6)) (addE 8 (liftRange 3 (U b277 7)) (finishP (pf4 98) 22 9 4 (by decide +kernel))))))))))

private theorem s157 : R (pf4 98) 9 Z 5 :=
  J 11 (U b269 2) (J 13 s147 (J 15 s152 (J 17 (U b272 11) (J 19 s154 (J 21 s155 (J 23 (U b276 9) (J 25 s156 (U b278 0))))))))

private theorem s158 : R (pf4 98) 7 Z 5 :=
  J 9 (U b269 1) s157

private theorem s159 : R (pf5 2178) 151 153 4 :=
  takeP (pf5 2178) 75 3 (addE 1 (liftRange 2 (J 695 (U b279 5) (J 1207 (J 951 (U b280 0) (U b281 0)) (U b281 1)))) (addE 2 (liftRange 2 (U b281 2)) (addE 3 (liftRange 2 (U b281 3)) (finishP (pf5 2178) 150 4 3 (by decide +kernel)))))

private theorem s160 : R (pf59 34946) 591 Z 3 :=
  J 1103 (J 847 (J 719 (J 655 (J 623 (J 607 (U b282 0) (U b282 1)) (U b283 0)) (U b283 1)) (U b283 2)) (U b283 3)) (U b284 0)

private theorem s161 : R (pf5 2178) 157 159 4 :=
  takeP (pf5 2178) 78 3 (addE 1 (liftRange 2 (J 591 (U b281 5) s160)) (addE 2 (liftRange 2 (U b284 1)) (addE 3 (liftRange 2 (U b284 2)) (finishP (pf5 2178) 156 4 3 (by decide +kernel)))))

private theorem s162 : R (pf61 1083522) 72097 Z 2 :=
  J 80289 (U b284 8) (J 88481 (U b285 0) (J 96673 (U b285 1) (J 104865 (U b286 0) (J 113057 (U b286 1) (J 121249 (U b287 0) (U b287 1))))))

private theorem s163 : R (pf60 34946) 523 525 3 :=
  takeP (pf60 34946) 261 2 (addE 1 (liftRange 1 (J 72097 (U b284 7) s162)) (addE 2 (liftRange 1 (U b287 2)) (finishP (pf60 34946) 522 3 2 (by decide +kernel))))

private theorem s164 : R (pf60 34946) 521 777 3 :=
  J 649 (J 585 (J 553 (J 537 (J 529 (J 525 (J 523 (U b284 6) s163) (U b287 3)) (U b287 4)) (U b288 0)) (U b288 1)) (U b288 2)) (U b288 3)

private theorem s165 : R (pf5 2178) 163 165 4 :=
  takeP (pf5 2178) 81 3 (addE 1 (liftRange 2 (J 521 (U b284 5) (J 1033 (J 777 s164 (U b289 0)) (U b289 1)))) (addE 2 (liftRange 2 (U b289 2)) (addE 3 (liftRange 2 (U b289 3)) (finishP (pf5 2178) 162 4 3 (by decide +kernel)))))

private theorem s166 : R (pf63 1083522) 75139 Z 2 :=
  J 83331 (U b290 1) (J 91523 (U b291 0) (J 99715 (U b291 1) (J 107907 (U b292 0) (J 116099 (U b292 1) (J 124291 (U b293 0) (U b293 1))))))

private theorem s167 : R (pf62 34946) 397 399 3 :=
  takeP (pf62 34946) 198 2 (addE 1 (liftRange 1 (J 66947 (U b289 8) (J 75139 (U b290 0) s166))) (addE 2 (liftRange 1 (U b293 2)) (finishP (pf62 34946) 396 3 2 (by decide +kernel))))

private theorem s168 : R (pf62 34946) 395 651 3 :=
  J 523 (J 459 (J 427 (J 411 (J 403 (J 399 (J 397 (U b289 7) s167) (U b293 3)) (U b293 4)) (U b294 0)) (U b294 1)) (U b294 2)) (U b294 3)

private theorem s169 : R (pf5 2178) 181 183 4 :=
  takeP (pf5 2178) 90 3 (addE 1 (liftRange 2 (J 395 (U b289 6) (J 907 (J 651 s168 (U b294 4)) (U b294 5)))) (addE 2 (liftRange 2 (U b294 6)) (addE 3 (liftRange 2 (U b294 7)) (finishP (pf5 2178) 180 4 3 (by decide +kernel)))))

private theorem s170 : R (pf5 2178) 157 189 4 :=
  J 173 (J 165 (J 161 (J 159 s161 (U b284 3)) (J 163 (U b284 4) s165)) (U b289 4)) (J 181 (U b289 5) (J 185 (J 183 s169 (U b294 8)) (U b294 9)))

private theorem s171 : R (pf5 2178) 125 189 4 :=
  J 157 (J 141 (J 133 (J 129 (U b279 0) (U b279 1)) (U b279 2)) (J 149 (U b279 3) (J 153 (J 151 (U b279 4) s159) (U b281 4)))) s170

private theorem s172 : R (pf5 2178) 13 Z 4 :=
  J 125 (U b278 3) (J 189 s171 (J 253 (J 221 (J 205 (U b295 0) (U b296 0)) (U b297 0)) (J 317 (J 285 (U b298 0) (U b298 1)) (U b299 0))))

private theorem s173 : R (pf4 130) 11 13 5 :=
  takeP (pf4 130) 5 4 (addE 1 (liftRange 3 (U b278 2)) (addE 2 (liftRange 3 s172) (addE 3 (liftRange 3 (U b299 1)) (addE 4 (liftRange 3 (U b299 2)) (addE 5 (liftRange 3 (U b299 3)) (addE 6 (liftRange 3 (U b299 4)) (addE 7 (liftRange 3 (U b299 5)) (addE 8 (liftRange 3 (U b299 6)) (addE 9 (liftRange 3 (U b299 7)) (addE 10 (liftRange 3 (U b299 8)) (addE 11 (liftRange 3 (U b299 9)) (finishP (pf4 130) 10 12 4 (by decide +kernel)))))))))))))

private theorem s174 : R (pf4 130) 17 19 5 :=
  takeP (pf4 130) 8 4 (addE 1 (liftRange 3 (U b300 0)) (addE 2 (liftRange 3 (U b300 1)) (addE 3 (liftRange 3 (U b300 2)) (addE 4 (liftRange 3 (U b300 3)) (addE 5 (liftRange 3 (U b300 4)) (addE 6 (liftRange 3 (U b300 5)) (addE 7 (liftRange 3 (U b300 6)) (addE 8 (liftRange 3 (U b300 7)) (addE 9 (liftRange 3 (U b300 8)) (finishP (pf4 130) 16 10 4 (by decide +kernel)))))))))))

private theorem s175 : R (pf4 130) 19 21 5 :=
  takeP (pf4 130) 9 4 (addE 1 (liftRange 3 (U b301 0)) (addE 2 (liftRange 3 (U b301 1)) (addE 3 (liftRange 3 (U b301 2)) (addE 4 (liftRange 3 (U b301 3)) (addE 5 (liftRange 3 (U b301 4)) (addE 6 (liftRange 3 (U b301 5)) (addE 7 (liftRange 3 (U b301 6)) (addE 8 (liftRange 3 (U b301 7)) (addE 9 (liftRange 3 (U b301 8)) (finishP (pf4 130) 18 10 4 (by decide +kernel)))))))))))

private theorem s176 : R (pf4 130) 23 25 5 :=
  takeP (pf4 130) 11 4 (addE 1 (liftRange 3 (U b302 0)) (addE 2 (liftRange 3 (U b302 1)) (addE 3 (liftRange 3 (U b302 2)) (addE 4 (liftRange 3 (U b302 3)) (addE 5 (liftRange 3 (U b302 4)) (addE 6 (liftRange 3 (U b302 5)) (addE 7 (liftRange 3 (U b302 6)) (addE 8 (liftRange 3 (U b302 7)) (finishP (pf4 130) 22 9 4 (by decide +kernel))))))))))

private theorem s177 : R (pf4 130) 7 Z 5 :=
  J 11 (U b278 1) (J 13 s173 (J 15 (U b299 10) (J 17 (U b299 11) (J 19 s174 (J 21 s175 (J 23 (U b301 9) (J 25 s176 (U b303 0))))))))

private theorem s178 : R (pf4 162) 7 Z 5 :=
  (U b303 1)

private theorem s179 : R (pf4 194) 7 Z 5 :=
  (U b304 0)

private theorem s180 : R (pf4 226) 7 Z 5 :=
  (U b304 1)

private theorem s181 : R (pf4 258) 7 Z 5 :=
  (U b304 2)

private theorem s182 : R (pf4 290) 7 Z 5 :=
  (U b304 3)

private theorem s183 : R (pf4 322) 7 Z 5 :=
  (U b304 4)

private theorem s184 : R (pf4 354) 7 Z 5 :=
  (U b304 5)

private theorem s185 : R (pf4 386) 7 Z 5 :=
  (U b304 6)

private theorem s186 : R (pf4 418) 7 Z 5 :=
  (U b304 7)

private theorem s187 : R (pf4 450) 7 Z 5 :=
  (U b304 8)

private theorem s188 : R (pf4 482) 7 Z 5 :=
  (U b304 9)

private theorem s189 : R (pf4 514) 7 Z 5 :=
  (U b304 10)

private theorem s190 : R (pf4 546) 7 Z 5 :=
  (U b304 11)

private theorem s191 : R (pf4 578) 7 Z 5 :=
  (U b304 12)

private theorem s192 : R (pf4 610) 7 Z 5 :=
  (U b304 13)

private theorem s193 : R (pf4 642) 7 Z 5 :=
  (U b304 14)

private theorem s194 : R (pf4 674) 7 Z 5 :=
  (U b304 15)

private theorem s195 : R (pf14 34) 11 13 5 :=
  takeP (pf14 34) 5 4 (addE 1 (liftRange 3 (J 15 (U b86 13) (J 17 (U b86 14) (J 19 (U b305 0) (U b305 1))))) (addE 2 (liftRange 3 (J 15 (U b306 0) (U b307 0))) (addE 3 (liftRange 3 (U b308 0)) (addE 4 (liftRange 3 (U b308 1)) (addE 5 (liftRange 3 (U b308 2)) (addE 6 (liftRange 3 (U b308 3)) (addE 7 (liftRange 3 (U b308 4)) (addE 8 (liftRange 3 (U b308 5)) (addE 9 (liftRange 3 (U b308 6)) (addE 10 (liftRange 3 (U b308 7)) (addE 11 (liftRange 3 (U b308 8)) (addE 12 (liftRange 3 (U b308 9)) (addE 13 (liftRange 3 (U b308 10)) (finishP (pf14 34) 10 14 4 (by decide +kernel)))))))))))))))

private theorem s196 : R (pf14 34) 13 15 5 :=
  takeP (pf14 34) 6 4 (addE 1 (liftRange 3 (U b309 0)) (addE 2 (liftRange 3 (U b309 1)) (addE 3 (liftRange 3 (U b310 0)) (addE 4 (liftRange 3 (U b310 1)) (addE 5 (liftRange 3 (U b310 2)) (addE 6 (liftRange 3 (U b310 3)) (addE 7 (liftRange 3 (U b310 4)) (addE 8 (liftRange 3 (U b310 5)) (addE 9 (liftRange 3 (U b310 6)) (addE 10 (liftRange 3 (U b310 7)) (addE 11 (liftRange 3 (U b310 8)) (addE 12 (liftRange 3 (U b310 9)) (finishP (pf14 34) 12 13 4 (by decide +kernel))))))))))))))

private theorem s197 : R (pf14 66) 11 13 5 :=
  takeP (pf14 66) 5 4 (addE 1 (liftRange 3 (J 15 (U b311 0) (J 17 (U b311 1) (J 19 (U b311 2) (U b312 0))))) (addE 2 (liftRange 3 (U b313 0)) (addE 3 (liftRange 3 (U b313 1)) (addE 4 (liftRange 3 (U b313 2)) (addE 5 (liftRange 3 (U b313 3)) (addE 6 (liftRange 3 (U b313 4)) (addE 7 (liftRange 3 (U b313 5)) (addE 8 (liftRange 3 (U b313 6)) (addE 9 (liftRange 3 (U b313 7)) (addE 10 (liftRange 3 (U b313 8)) (addE 11 (liftRange 3 (U b313 9)) (addE 12 (liftRange 3 (U b313 10)) (addE 13 (liftRange 3 (U b313 11)) (finishP (pf14 66) 10 14 4 (by decide +kernel)))))))))))))))

private theorem s198 : R (pf14 66) 13 15 5 :=
  takeP (pf14 66) 6 4 (addE 1 (liftRange 3 (U b314 0)) (addE 2 (liftRange 3 (U b314 1)) (addE 3 (liftRange 3 (U b314 2)) (addE 4 (liftRange 3 (U b315 0)) (addE 5 (liftRange 3 (U b315 1)) (addE 6 (liftRange 3 (U b315 2)) (addE 7 (liftRange 3 (U b315 3)) (addE 8 (liftRange 3 (U b315 4)) (addE 9 (liftRange 3 (U b315 5)) (addE 10 (liftRange 3 (U b315 6)) (addE 11 (liftRange 3 (U b315 7)) (finishP (pf14 66) 12 12 4 (by decide +kernel)))))))))))))

private theorem s199 : R (pf14 98) 11 13 5 :=
  takeP (pf14 98) 5 4 (addE 1 (liftRange 3 (J 15 (U b315 10) (U b316 0))) (addE 2 (liftRange 3 (U b316 1)) (addE 3 (liftRange 3 (U b317 0)) (addE 4 (liftRange 3 (U b317 1)) (addE 5 (liftRange 3 (U b317 2)) (addE 6 (liftRange 3 (U b317 3)) (addE 7 (liftRange 3 (U b317 4)) (addE 8 (liftRange 3 (U b317 5)) (addE 9 (liftRange 3 (U b317 6)) (addE 10 (liftRange 3 (U b317 7)) (addE 11 (liftRange 3 (U b317 8)) (addE 12 (liftRange 3 (U b317 9)) (finishP (pf14 98) 10 13 4 (by decide +kernel))))))))))))))

private theorem s200 : R (pf15 2) 7 9 6 :=
  takeP (pf15 2) 3 5 (addE 1 (liftRange 4 (J 11 (U b86 12) (J 13 s195 (J 15 s196 (U b310 10))))) (addE 2 (liftRange 4 (J 11 (U b310 11) (J 13 s197 (J 15 s198 (U b315 8))))) (addE 3 (liftRange 4 (J 11 (U b315 9) (J 13 s199 (U b318 0)))) (addE 4 (liftRange 4 (J 11 (U b318 1) (J 13 (U b319 0) (U b319 1)))) (addE 5 (liftRange 4 (U b320 0)) (addE 6 (liftRange 4 (U b320 1)) (addE 7 (liftRange 4 (U b320 2)) (addE 8 (liftRange 4 (U b320 3)) (addE 9 (liftRange 4 (U b320 4)) (addE 10 (liftRange 4 (U b320 5)) (addE 11 (liftRange 4 (U b320 6)) (addE 12 (liftRange 4 (U b320 7)) (addE 13 (liftRange 4 (U b320 8)) (addE 14 (liftRange 4 (U b320 9)) (addE 15 (liftRange 4 (U b320 10)) (addE 16 (liftRange 4 (U b320 11)) (addE 17 (liftRange 4 (U b320 12)) (finishP (pf15 2) 6 18 5 (by decide +kernel)))))))))))))))))))

private theorem s201 : R (pf15 2) 9 13 6 :=
  (U b320 13)

private theorem s202 : R (pf15 2) 13 17 6 :=
  (U b320 14)

private theorem s203 : R (pf15 2) 17 Z 6 :=
  (U b320 15)

private theorem s204 : N (pf66 33827) 39 3 :=
  liftRange 2 (J 245 (U b320 21) (J 757 (J 501 (J 373 (J 309 (U b321 0) (U b322 0)) (U b322 1)) (U b323 0)) (U b323 1)))

private theorem s205 : R (pf5 1059) 37 39 4 :=
  takeP (pf5 1059) 18 3 (addE 1 s204 (addE 2 (liftRange 2 (U b323 2)) (addE 3 (liftRange 2 (U b323 3)) (addE 4 (liftRange 2 (U b323 4)) (addE 5 (liftRange 2 (U b323 5)) (addE 6 (liftRange 2 (U b323 6)) (addE 7 (liftRange 2 (U b323 7)) (addE 8 (liftRange 2 (U b323 8)) (finishP (pf5 1059) 36 9 3 (by decide +kernel))))))))))

private theorem s206 : N (pf67 33827) 43 3 :=
  liftRange 2 (J 151 (U b323 10) (J 663 (J 407 (J 279 (J 215 (U b324 0) (U b325 0)) (U b325 1)) (U b325 2)) (U b325 3)))

private theorem s207 : R (pf5 1059) 41 43 4 :=
  takeP (pf5 1059) 20 3 (addE 1 s206 (addE 2 (liftRange 2 (U b325 4)) (addE 3 (liftRange 2 (U b325 5)) (addE 4 (liftRange 2 (U b325 6)) (addE 5 (liftRange 2 (U b325 7)) (addE 6 (liftRange 2 (U b325 8)) (addE 7 (liftRange 2 (U b325 9)) (finishP (pf5 1059) 40 8 3 (by decide +kernel)))))))))

private theorem s208 : R (pf5 1059) 43 45 4 :=
  takeP (pf5 1059) 21 3 (addE 1 (liftRange 2 (J 129 (U b325 10) (J 641 (J 385 (J 257 (U b326 0) (U b326 1)) (U b326 2)) (U b326 3)))) (addE 2 (liftRange 2 (U b326 4)) (addE 3 (liftRange 2 (U b326 5)) (addE 4 (liftRange 2 (U b326 6)) (addE 5 (liftRange 2 (U b326 7)) (addE 6 (liftRange 2 (U b326 8)) (addE 7 (liftRange 2 (U b326 9)) (finishP (pf5 1059) 42 8 3 (by decide +kernel)))))))))

private theorem s209 : N (pf69 33827) 49 3 :=
  liftRange 2 (J 103 (U b326 11) (J 615 (J 359 (J 231 (J 167 (U b327 0) (U b327 1)) (U b327 2)) (U b327 3)) (U b327 4)))

private theorem s210 : R (pf5 1059) 47 49 4 :=
  takeP (pf5 1059) 23 3 (addE 1 s209 (addE 2 (liftRange 2 (U b327 5)) (addE 3 (liftRange 2 (U b328 0)) (addE 4 (liftRange 2 (U b328 1)) (addE 5 (liftRange 2 (U b328 2)) (addE 6 (liftRange 2 (U b328 3)) (addE 7 (liftRange 2 (U b328 4)) (finishP (pf5 1059) 46 8 3 (by decide +kernel)))))))))

private theorem s211 : R (pf5 1059) 55 Z 4 :=
  J 57 (U b328 8) (J 59 (U b328 9) (J 61 (U b329 0) (J 63 (U b329 1) (J 65 (U b329 2) (J 67 (U b329 3) (J 69 (U b330 0) (U b331 0)))))))

private theorem s212 : R (pf5 1059) 39 Z 4 :=
  J 41 (U b323 9) (J 43 s207 (J 45 s208 (J 47 (U b326 10) (J 49 s210 (J 51 (U b328 5) (J 53 (U b328 6) (J 55 (U b328 7) s211)))))))

private theorem s213 : R (pf5 2083) 73 Z 4 :=
  J 75 (U b331 17) (J 77 (U b331 18) (J 79 (U b331 19) (J 81 (U b331 20) (J 83 (U b331 21) (J 85 (U b332 0) (U b332 1))))))

private theorem s214 : R (pf5 2083) 59 Z 4 :=
  J 61 (U b331 10) (J 63 (U b331 11) (J 65 (U b331 12) (J 67 (U b331 13) (J 69 (U b331 14) (J 71 (U b331 15) (J 73 (U b331 16) s213))))))

private theorem s215 : R (pf5 2083) 45 Z 4 :=
  J 47 (U b331 3) (J 49 (U b331 4) (J 51 (U b331 5) (J 53 (U b331 6) (J 55 (U b331 7) (J 57 (U b331 8) (J 59 (U b331 9) s214))))))

private theorem s216 : R (pf4 35) 11 13 5 :=
  takeP (pf4 35) 5 4 (addE 1 (liftRange 3 (J 33 (U b320 18) (J 35 (U b320 19) (J 37 (U b320 20) (J 39 s205 s212))))) (addE 2 (liftRange 3 (J 43 (U b331 1) (J 45 (U b331 2) s215))) (addE 3 (liftRange 3 (U b333 0)) (addE 4 (liftRange 3 (U b333 1)) (addE 5 (liftRange 3 (U b333 2)) (addE 6 (liftRange 3 (U b333 3)) (addE 7 (liftRange 3 (U b333 4)) (addE 8 (liftRange 3 (U b333 5)) (addE 9 (liftRange 3 (U b333 6)) (addE 10 (liftRange 3 (U b333 7)) (addE 11 (liftRange 3 (U b333 8)) (addE 12 (liftRange 3 (U b333 9)) (addE 13 (liftRange 3 (U b333 10)) (finishP (pf4 35) 10 14 4 (by decide +kernel)))))))))))))))

private theorem s217 : R (pf12 1059) 31 Z 4 :=
  J 33 (U b334 0) (J 35 (U b334 1) (J 37 (U b334 2) (J 39 (U b334 3) (J 41 (U b334 4) (J 43 (U b335 0) (J 45 (U b335 1) (U b336 0)))))))

private theorem s218 : R (pf12 2083) 31 Z 4 :=
  J 33 (U b336 4) (J 35 (U b336 5) (J 37 (U b336 6) (J 39 (U b337 0) (J 41 (U b337 1) (J 43 (U b337 2) (J 45 (U b337 3) (U b338 0)))))))

private theorem s219 : R (pf4 35) 13 15 5 :=
  takeP (pf4 35) 6 4 (addE 1 (liftRange 3 (J 23 (U b333 11) (J 25 (U b333 12) (J 27 (U b333 13) (J 29 (U b333 14) (J 31 (U b333 15) s217)))))) (addE 2 (liftRange 3 (J 27 (U b336 1) (J 29 (U b336 2) (J 31 (U b336 3) s218)))) (addE 3 (liftRange 3 (U b338 1)) (addE 4 (liftRange 3 (U b338 2)) (addE 5 (liftRange 3 (U b338 3)) (addE 6 (liftRange 3 (U b338 4)) (addE 7 (liftRange 3 (U b338 5)) (addE 8 (liftRange 3 (U b338 6)) (addE 9 (liftRange 3 (U b338 7)) (addE 10 (liftRange 3 (U b338 8)) (addE 11 (liftRange 3 (U b338 9)) (addE 12 (liftRange 3 (U b338 10)) (finishP (pf4 35) 12 13 4 (by decide +kernel))))))))))))))

private theorem s220 : R (pf70 33827) 107 363 3 :=
  J 235 (J 171 (J 139 (J 123 (J 115 (J 111 (U b339 0) (U b339 1)) (U b339 2)) (U b340 0)) (U b340 1)) (U b340 2)) (U b340 3)

private theorem s221 : R (pf45 1059) 19 21 4 :=
  takeP (pf45 1059) 9 3 (addE 1 (liftRange 2 (J 107 (U b338 12) (J 619 (J 363 s220 (U b340 4)) (U b340 5)))) (addE 2 (liftRange 2 (U b340 6)) (addE 3 (liftRange 2 (U b340 7)) (addE 4 (liftRange 2 (U b340 8)) (addE 5 (liftRange 2 (U b340 9)) (addE 6 (liftRange 2 (U b340 10)) (addE 7 (liftRange 2 (U b340 11)) (addE 8 (liftRange 2 (U b340 12)) (addE 9 (liftRange 2 (U b340 13)) (addE 10 (liftRange 2 (U b340 14)) (finishP (pf45 1059) 18 11 3 (by decide +kernel))))))))))))

private theorem s222 : N (pf45 1059) 19 4 :=
  liftRange 3 (J 21 s221 (J 23 (U b340 15) (J 25 (U b341 0) (J 27 (U b341 1) (J 29 (U b341 2) (J 31 (U b342 0) (U b343 0)))))))

private theorem s223 : R (pf4 35) 17 19 5 :=
  takeP (pf4 35) 8 4 (addE 1 s222 (addE 2 (liftRange 3 (U b344 0)) (addE 3 (liftRange 3 (U b344 1)) (addE 4 (liftRange 3 (U b344 2)) (addE 5 (liftRange 3 (U b344 3)) (addE 6 (liftRange 3 (U b344 4)) (addE 7 (liftRange 3 (U b344 5)) (addE 8 (liftRange 3 (U b344 6)) (addE 9 (liftRange 3 (U b344 7)) (addE 10 (liftRange 3 (U b344 8)) (finishP (pf4 35) 16 11 4 (by decide +kernel))))))))))))

private theorem s224 : R (pf4 35) 19 21 5 :=
  takeP (pf4 35) 9 4 (addE 1 (liftRange 3 (J 23 (U b344 9) (J 25 (U b345 0) (U b346 0)))) (addE 2 (liftRange 3 (U b347 0)) (addE 3 (liftRange 3 (U b347 1)) (addE 4 (liftRange 3 (U b347 2)) (addE 5 (liftRange 3 (U b347 3)) (addE 6 (liftRange 3 (U b347 4)) (addE 7 (liftRange 3 (U b347 5)) (addE 8 (liftRange 3 (U b347 6)) (addE 9 (liftRange 3 (U b347 7)) (addE 10 (liftRange 3 (U b347 8)) (finishP (pf4 35) 18 11 4 (by decide +kernel))))))))))))

private theorem s225 : N (pf4 35) 7 5 :=
  liftRange 4 (J 9 (U b320 16) (J 11 (U b320 17) (J 13 s216 (J 15 s219 (J 17 (U b338 11) (J 19 s223 (J 21 s224 (U b348 0))))))))

private theorem s226 : R (pf45 1091) 61 Z 4 :=
  J 63 (U b350 0) (J 65 (U b350 1) (J 67 (U b350 2) (J 69 (U b350 3) (J 71 (U b350 4) (J 73 (U b350 5) (J 75 (U b351 0) (U b352 0)))))))

private theorem s227 : R (pf45 1091) 47 Z 4 :=
  J 49 (U b348 10) (J 51 (U b348 11) (J 53 (U b348 12) (J 55 (U b349 0) (J 57 (U b349 1) (J 59 (U b349 2) (J 61 (U b349 3) s226))))))

private theorem s228 : N (pf45 1091) 19 4 :=
  liftRange 3 (J 37 (U b348 4) (J 39 (U b348 5) (J 41 (U b348 6) (J 43 (U b348 7) (J 45 (U b348 8) (J 47 (U b348 9) s227))))))

private theorem s229 : R (pf4 67) 17 19 5 :=
  takeP (pf4 67) 8 4 (addE 1 s228 (addE 2 (liftRange 3 (U b352 1)) (addE 3 (liftRange 3 (U b352 2)) (addE 4 (liftRange 3 (U b352 3)) (addE 5 (liftRange 3 (U b352 4)) (addE 6 (liftRange 3 (U b352 5)) (addE 7 (liftRange 3 (U b352 6)) (addE 8 (liftRange 3 (U b352 7)) (addE 9 (liftRange 3 (U b352 8)) (addE 10 (liftRange 3 (U b352 9)) (finishP (pf4 67) 16 11 4 (by decide +kernel))))))))))))

private theorem s230 : R (pf56 1091) 47 Z 4 :=
  J 49 (U b354 2) (J 51 (U b354 3) (J 53 (U b354 4) (J 55 (U b354 5) (J 57 (U b354 6) (J 59 (U b354 7) (J 61 (U b355 0) (U b355 1)))))))

private theorem s231 : R (pf56 1091) 33 Z 4 :=
  J 35 (U b352 12) (J 37 (U b352 13) (J 39 (U b353 0) (J 41 (U b353 1) (J 43 (U b353 2) (J 45 (U b354 0) (J 47 (U b354 1) s230))))))

private theorem s232 : R (pf4 67) 19 21 5 :=
  takeP (pf4 67) 9 4 (addE 1 (liftRange 3 (J 31 (U b352 10) (J 33 (U b352 11) s231))) (addE 2 (liftRange 3 (U b355 2)) (addE 3 (liftRange 3 (U b355 3)) (addE 4 (liftRange 3 (U b355 4)) (addE 5 (liftRange 3 (U b355 5)) (addE 6 (liftRange 3 (U b355 6)) (addE 7 (liftRange 3 (U b355 7)) (addE 8 (liftRange 3 (U b355 8)) (addE 9 (liftRange 3 (U b355 9)) (finishP (pf4 67) 18 10 4 (by decide +kernel)))))))))))

private theorem s233 : R (pf57 1091) 25 Z 4 :=
  J 27 (U b355 11) (J 29 (U b355 12) (J 31 (U b356 0) (J 33 (U b356 1) (J 35 (U b356 2) (J 37 (U b356 3) (J 39 (U b357 0) (U b358 0)))))))

private theorem s234 : R (pf4 67) 23 25 5 :=
  takeP (pf4 67) 11 4 (addE 1 (liftRange 3 s233) (addE 2 (liftRange 3 (U b358 1)) (addE 3 (liftRange 3 (U b358 2)) (addE 4 (liftRange 3 (U b358 3)) (addE 5 (liftRange 3 (U b358 4)) (addE 6 (liftRange 3 (U b358 5)) (addE 7 (liftRange 3 (U b358 6)) (addE 8 (liftRange 3 (U b358 7)) (addE 9 (liftRange 3 (U b358 8)) (finishP (pf4 67) 22 10 4 (by decide +kernel)))))))))))

private theorem s235 : R (pf4 67) 15 Z 5 :=
  J 17 (U b348 3) (J 19 s229 (J 21 s232 (J 23 (U b355 10) (J 25 s234 (J 27 (U b358 9) (J 29 (U b358 10) (J 31 (U b359 0) (U b360 0))))))))

private theorem s236 : R (pf4 99) 19 Z 5 :=
  J 21 (U b360 5) (J 23 (U b360 6) (J 25 (U b360 7) (J 27 (U b360 8) (J 29 (U b360 9) (J 31 (U b361 0) (J 33 (U b361 1) (U b362 0)))))))

private theorem s237 : R (pf15 3) 5 7 6 :=
  takeP (pf15 3) 2 5 (addE 1 s225 (addE 2 (liftRange 4 (J 13 (U b348 1) (J 15 (U b348 2) s235))) (addE 3 (liftRange 4 (J 13 (U b360 1) (J 15 (U b360 2) (J 17 (U b360 3) (J 19 (U b360 4) s236))))) (addE 4 (liftRange 4 (U b362 1)) (addE 5 (liftRange 4 (U b362 2)) (addE 6 (liftRange 4 (U b362 3)) (addE 7 (liftRange 4 (U b362 4)) (addE 8 (liftRange 4 (U b362 5)) (addE 9 (liftRange 4 (U b362 6)) (addE 10 (liftRange 4 (U b362 7)) (addE 11 (liftRange 4 (U b362 8)) (addE 12 (liftRange 4 (U b362 9)) (addE 13 (liftRange 4 (U b362 10)) (addE 14 (liftRange 4 (U b362 11)) (addE 15 (liftRange 4 (U b362 12)) (addE 16 (liftRange 4 (U b362 13)) (addE 17 (liftRange 4 (U b362 14)) (addE 18 (liftRange 4 (U b362 15)) (addE 19 (liftRange 4 (U b362 16)) (addE 20 (liftRange 4 (U b362 17)) (finishP (pf15 3) 4 21 5 (by decide +kernel))))))))))))))))))))))

private theorem s238 : N (pf64 33827) 15 3 :=
  liftRange 2 (J 183 (U b304 17) (J 695 (J 439 (J 311 (J 247 (U b363 0) (U b363 1)) (U b364 0)) (U b364 1)) (U b364 2)))

private theorem s239 : R (pf16 1059) 13 15 4 :=
  takeP (pf16 1059) 6 3 (addE 1 s238 (addE 2 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 3 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 4 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 5 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 6 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 7 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 8 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 9 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 10 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 11 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 12 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (finishP (pf16 1059) 12 13 3 (by decide +kernel))))))))))))))

private theorem s240 : R (pf14 35) 11 13 5 :=
  takeP (pf14 35) 5 4 (addE 1 (liftRange 3 (J 15 s239 (J 17 (U b364 3) (J 19 (U b365 0) (J 21 (U b366 0) (U b367 0)))))) (addE 2 (liftRange 3 (U b368 0)) (addE 3 (liftRange 3 (U b369 0)) (addE 4 (liftRange 3 (U b369 1)) (addE 5 (liftRange 3 (U b369 2)) (addE 6 (liftRange 3 (U b369 3)) (addE 7 (liftRange 3 (U b370 0)) (addE 8 (liftRange 3 (U b370 1)) (addE 9 (liftRange 3 (U b370 2)) (addE 10 (liftRange 3 (U b370 3)) (addE 11 (liftRange 3 (U b370 4)) (addE 12 (liftRange 3 (U b370 5)) (addE 13 (liftRange 3 (U b370 6)) (finishP (pf14 35) 10 14 4 (by decide +kernel)))))))))))))))

private theorem s241 : R (pf14 35) 13 15 5 :=
  takeP (pf14 35) 6 4 (addE 1 (liftRange 3 (U b370 7)) (addE 2 (liftRange 3 (J 17 (U b370 8) (J 19 (U b371 0) (U b371 1)))) (addE 3 (liftRange 3 (U b372 0)) (addE 4 (liftRange 3 (U b372 1)) (addE 5 (liftRange 3 (U b372 2)) (addE 6 (liftRange 3 (U b372 3)) (addE 7 (liftRange 3 (U b372 4)) (addE 8 (liftRange 3 (U b372 5)) (addE 9 (liftRange 3 (U b372 6)) (addE 10 (liftRange 3 (U b372 7)) (addE 11 (liftRange 3 (U b372 8)) (addE 12 (liftRange 3 (U b372 9)) (finishP (pf14 35) 12 13 4 (by decide +kernel))))))))))))))

private theorem s242 : R (pf14 67) 11 13 5 :=
  takeP (pf14 67) 5 4 (addE 1 (liftRange 3 (J 17 (U b373 2) (J 19 (U b374 0) (J 21 (U b375 0) (U b376 0))))) (addE 2 (liftRange 3 (U b377 0)) (addE 3 (liftRange 3 (U b377 1)) (addE 4 (liftRange 3 (U b377 2)) (addE 5 (liftRange 3 (U b377 3)) (addE 6 (liftRange 3 (U b377 4)) (addE 7 (liftRange 3 (U b377 5)) (addE 8 (liftRange 3 (U b377 6)) (addE 9 (liftRange 3 (U b377 7)) (addE 10 (liftRange 3 (U b377 8)) (addE 11 (liftRange 3 (U b377 9)) (addE 12 (liftRange 3 (U b377 10)) (finishP (pf14 67) 10 13 4 (by decide +kernel))))))))))))))

private theorem s243 : R (pf14 67) 13 15 5 :=
  takeP (pf14 67) 6 4 (addE 1 (liftRange 3 (J 17 (U b377 11) (J 19 (U b377 12) (U b378 0)))) (addE 2 (liftRange 3 (U b379 0)) (addE 3 (liftRange 3 (U b379 1)) (addE 4 (liftRange 3 (U b379 2)) (addE 5 (liftRange 3 (U b379 3)) (addE 6 (liftRange 3 (U b379 4)) (addE 7 (liftRange 3 (U b379 5)) (addE 8 (liftRange 3 (U b379 6)) (addE 9 (liftRange 3 (U b379 7)) (addE 10 (liftRange 3 (U b379 8)) (addE 11 (liftRange 3 (U b379 9)) (finishP (pf14 67) 12 12 4 (by decide +kernel)))))))))))))

private theorem s244 : R (pf14 67) 17 19 5 :=
  takeP (pf14 67) 8 4 (addE 1 (liftRange 3 (U b380 0)) (addE 2 (liftRange 3 (U b380 1)) (addE 3 (liftRange 3 (U b380 2)) (addE 4 (liftRange 3 (U b380 3)) (addE 5 (liftRange 3 (U b380 4)) (addE 6 (liftRange 3 (U b380 5)) (addE 7 (liftRange 3 (U b380 6)) (addE 8 (liftRange 3 (U b380 7)) (addE 9 (liftRange 3 (U b380 8)) (addE 10 (liftRange 3 (U b380 9)) (finishP (pf14 67) 16 11 4 (by decide +kernel))))))))))))

private theorem s245 : R (pf14 99) 11 13 5 :=
  takeP (pf14 99) 5 4 (addE 1 (liftRange 3 (J 17 (U b380 12) (J 19 (U b380 13) (J 21 (U b381 0) (U b382 0))))) (addE 2 (liftRange 3 (U b382 1)) (addE 3 (liftRange 3 (U b382 2)) (addE 4 (liftRange 3 (U b382 3)) (addE 5 (liftRange 3 (U b382 4)) (addE 6 (liftRange 3 (U b382 5)) (addE 7 (liftRange 3 (U b382 6)) (addE 8 (liftRange 3 (U b382 7)) (addE 9 (liftRange 3 (U b382 8)) (addE 10 (liftRange 3 (U b382 9)) (addE 11 (liftRange 3 (U b382 10)) (finishP (pf14 99) 10 12 4 (by decide +kernel)))))))))))))

private theorem s246 : R (pf65 2147) 17 19 4 :=
  takeP (pf65 2147) 8 3 (addE 1 (liftRange 2 (U b383 2)) (addE 2 (liftRange 2 (U b383 3)) (addE 3 (liftRange 2 (U b383 4)) (addE 4 (liftRange 2 (U b383 5)) (addE 5 (liftRange 2 (U b383 6)) (addE 6 (liftRange 2 (U b383 7)) (addE 7 (liftRange 2 (U b383 8)) (addE 8 (liftRange 2 (U b383 9)) (finishP (pf65 2147) 16 9 3 (by decide +kernel))))))))))

private theorem s247 : R (pf14 99) 13 15 5 :=
  takeP (pf14 99) 6 4 (addE 1 (liftRange 3 (U b383 0)) (addE 2 (liftRange 3 (J 17 (U b383 1) (J 19 s246 (U b384 0)))) (addE 3 (liftRange 3 (U b384 1)) (addE 4 (liftRange 3 (U b384 2)) (addE 5 (liftRange 3 (U b384 3)) (addE 6 (liftRange 3 (U b384 4)) (addE 7 (liftRange 3 (U b384 5)) (addE 8 (liftRange 3 (U b384 6)) (addE 9 (liftRange 3 (U b384 7)) (addE 10 (liftRange 3 (U b384 8)) (finishP (pf14 99) 12 11 4 (by decide +kernel))))))))))))

private theorem s248 : R (pf14 99) 17 19 5 :=
  takeP (pf14 99) 8 4 (addE 1 (liftRange 3 (U b384 10)) (addE 2 (liftRange 3 (U b385 0)) (addE 3 (liftRange 3 (U b385 1)) (addE 4 (liftRange 3 (U b385 2)) (addE 5 (liftRange 3 (U b385 3)) (addE 6 (liftRange 3 (U b385 4)) (addE 7 (liftRange 3 (U b385 5)) (addE 8 (liftRange 3 (U b385 6)) (addE 9 (liftRange 3 (U b385 7)) (finishP (pf14 99) 16 10 4 (by decide +kernel)))))))))))

private theorem s249 : R (pf14 131) 11 13 5 :=
  takeP (pf14 131) 5 4 (addE 1 (liftRange 3 (U b386 0)) (addE 2 (liftRange 3 (U b386 1)) (addE 3 (liftRange 3 (U b386 2)) (addE 4 (liftRange 3 (U b386 3)) (addE 5 (liftRange 3 (U b386 4)) (addE 6 (liftRange 3 (U b386 5)) (addE 7 (liftRange 3 (U b386 6)) (addE 8 (liftRange 3 (U b386 7)) (addE 9 (liftRange 3 (U b386 8)) (addE 10 (liftRange 3 (U b386 9)) (finishP (pf14 131) 10 11 4 (by decide +kernel))))))))))))

private theorem s250 : R (pf14 131) 13 15 5 :=
  takeP (pf14 131) 6 4 (addE 1 (liftRange 3 (U b386 10)) (addE 2 (liftRange 3 (U b386 11)) (addE 3 (liftRange 3 (U b386 12)) (addE 4 (liftRange 3 (U b386 13)) (addE 5 (liftRange 3 (U b387 0)) (addE 6 (liftRange 3 (U b387 1)) (addE 7 (liftRange 3 (U b387 2)) (addE 8 (liftRange 3 (U b387 3)) (addE 9 (liftRange 3 (U b387 4)) (addE 10 (liftRange 3 (U b387 5)) (finishP (pf14 131) 12 11 4 (by decide +kernel))))))))))))

private theorem s251 : R (pf14 163) 11 13 5 :=
  takeP (pf14 163) 5 4 (addE 1 (liftRange 3 (U b388 0)) (addE 2 (liftRange 3 (U b388 1)) (addE 3 (liftRange 3 (U b388 2)) (addE 4 (liftRange 3 (U b388 3)) (addE 5 (liftRange 3 (U b388 4)) (addE 6 (liftRange 3 (U b388 5)) (addE 7 (liftRange 3 (U b388 6)) (addE 8 (liftRange 3 (U b388 7)) (addE 9 (liftRange 3 (U b388 8)) (addE 10 (liftRange 3 (U b388 9)) (finishP (pf14 163) 10 11 4 (by decide +kernel))))))))))))

private theorem s252 : R (pf14 163) 13 15 5 :=
  takeP (pf14 163) 6 4 (addE 1 (liftRange 3 (U b388 10)) (addE 2 (liftRange 3 (U b388 11)) (addE 3 (liftRange 3 (U b388 12)) (addE 4 (liftRange 3 (U b388 13)) (addE 5 (liftRange 3 (U b388 14)) (addE 6 (liftRange 3 (U b388 15)) (addE 7 (liftRange 3 (U b388 16)) (addE 8 (liftRange 3 (U b388 17)) (addE 9 (liftRange 3 (U b388 18)) (finishP (pf14 163) 12 10 4 (by decide +kernel)))))))))))

private theorem s253 : R (pf14 195) 11 13 5 :=
  takeP (pf14 195) 5 4 (addE 1 (liftRange 3 (U b388 21)) (addE 2 (liftRange 3 (U b388 22)) (addE 3 (liftRange 3 (U b388 23)) (addE 4 (liftRange 3 (U b388 24)) (addE 5 (liftRange 3 (U b388 25)) (addE 6 (liftRange 3 (U b388 26)) (addE 7 (liftRange 3 (U b388 27)) (addE 8 (liftRange 3 (U b388 28)) (addE 9 (liftRange 3 (U b388 29)) (finishP (pf14 195) 10 10 4 (by decide +kernel)))))))))))

private theorem s254 : R (pf15 3) 7 9 6 :=
  takeP (pf15 3) 3 5 (addE 1 (liftRange 4 (J 11 (U b304 16) (J 13 s240 (J 15 s241 (U b373 0))))) (addE 2 (liftRange 4 (J 11 (U b373 1) (J 13 s242 (J 15 s243 (J 17 (U b379 10) (J 19 s244 (U b380 10))))))) (addE 3 (liftRange 4 (J 11 (U b380 11) (J 13 s245 (J 15 s247 (J 17 (U b384 9) (J 19 s248 (U b385 8))))))) (addE 4 (liftRange 4 (J 11 (U b385 9) (J 13 s249 (J 15 s250 (J 17 (U b387 6) (J 19 (U b387 7) (U b387 8))))))) (addE 5 (liftRange 4 (J 11 (U b387 9) (J 13 s251 (J 15 s252 (U b388 19))))) (addE 6 (liftRange 4 (J 11 (U b388 20) (J 13 s253 (U b389 0)))) (addE 7 (liftRange 4 (U b390 0)) (addE 8 (liftRange 4 (U b390 1)) (addE 9 (liftRange 4 (U b390 2)) (addE 10 (liftRange 4 (U b390 3)) (addE 11 (liftRange 4 (U b390 4)) (addE 12 (liftRange 4 (U b390 5)) (addE 13 (liftRange 4 (U b390 6)) (addE 14 (liftRange 4 (U b390 7)) (addE 15 (liftRange 4 (U b390 8)) (addE 16 (liftRange 4 (U b390 9)) (finishP (pf15 3) 6 17 5 (by decide +kernel))))))))))))))))))

private theorem s255 : R (pf15 3) 11 13 6 :=
  takeP (pf15 3) 5 5 (addE 1 (liftRange 4 (U b391 0)) (addE 2 (liftRange 4 (U b391 1)) (addE 3 (liftRange 4 (U b391 2)) (addE 4 (liftRange 4 (U b392 0)) (addE 5 (liftRange 4 (U b392 1)) (addE 6 (liftRange 4 (U b392 2)) (addE 7 (liftRange 4 (U b392 3)) (addE 8 (liftRange 4 (U b392 4)) (addE 9 (liftRange 4 (U b392 5)) (addE 10 (liftRange 4 (U b392 6)) (addE 11 (liftRange 4 (U b392 7)) (addE 12 (liftRange 4 (U b392 8)) (finishP (pf15 3) 10 13 5 (by decide +kernel))))))))))))))

private theorem s256 : R (pf15 3) 9 13 6 :=
  J 11 (U b362 18) s255

private theorem s257 : R (pf15 3) 13 17 6 :=
  (U b392 9)

private theorem s258 : R (pf15 3) 17 Z 6 :=
  (U b392 10)

private theorem s259 : R (pf5 1060) 97 Z 4 :=
  J 99 (U b399 0) (J 101 (U b399 1) (J 165 (J 133 (J 117 (J 109 (U b399 2) (U b400 0)) (U b400 1)) (U b400 2)) (U b400 3)))

private theorem s260 : R (pf5 1060) 83 Z 4 :=
  J 85 (U b398 0) (J 87 (U b398 1) (J 89 (U b398 2) (J 91 (U b398 3) (J 93 (U b398 4) (J 95 (U b398 5) (J 97 (U b398 6) s259))))))

private theorem s261 : R (pf5 1060) 69 Z 4 :=
  J 71 (U b395 1) (J 73 (U b396 0) (J 75 (U b397 0) (J 77 (U b397 1) (J 79 (U b397 2) (J 81 (U b397 3) (J 83 (U b397 4) s260))))))

private theorem s262 : R (pf5 1060) 55 Z 4 :=
  J 57 (U b390 18) (J 59 (U b390 19) (J 61 (U b393 0) (J 63 (U b394 0) (J 65 (U b394 1) (J 67 (U b394 2) (J 69 (U b395 0) s261))))))

private theorem s263 : N (pf5 1060) 13 4 :=
  liftRange 3 (J 45 (U b390 12) (J 47 (U b390 13) (J 49 (U b390 14) (J 51 (U b390 15) (J 53 (U b390 16) (J 55 (U b390 17) s262))))))

private theorem s264 : R (pf4 36) 11 13 5 :=
  takeP (pf4 36) 5 4 (addE 1 s263 (addE 2 (liftRange 3 (U b400 4)) (addE 3 (liftRange 3 (U b400 5)) (addE 4 (liftRange 3 (U b400 6)) (addE 5 (liftRange 3 (U b400 7)) (addE 6 (liftRange 3 (U b400 8)) (addE 7 (liftRange 3 (U b400 9)) (addE 8 (liftRange 3 (U b400 10)) (addE 9 (liftRange 3 (U b400 11)) (addE 10 (liftRange 3 (U b400 12)) (addE 11 (liftRange 3 (U b400 13)) (addE 12 (liftRange 3 (U b400 14)) (addE 13 (liftRange 3 (U b400 15)) (finishP (pf4 36) 10 14 4 (by decide +kernel)))))))))))))))

private theorem s265 : R (pf12 1060) 41 Z 4 :=
  J 43 (U b402 0) (J 45 (U b402 1) (J 47 (U b402 2) (J 49 (U b403 0) (J 51 (U b403 1) (J 53 (U b403 2) (J 55 (U b403 3) (U b404 0)))))))

private theorem s266 : R (pf12 1060) 15 Z 4 :=
  J 29 (U b400 16) (J 31 (U b400 17) (J 33 (U b400 18) (J 35 (U b400 19) (J 37 (U b400 20) (J 39 (U b401 0) (J 41 (U b401 1) s265))))))

private theorem s267 : R (pf4 36) 13 15 5 :=
  takeP (pf4 36) 6 4 (addE 1 (liftRange 3 s266) (addE 2 (liftRange 3 (U b404 1)) (addE 3 (liftRange 3 (U b404 2)) (addE 4 (liftRange 3 (U b404 3)) (addE 5 (liftRange 3 (U b404 4)) (addE 6 (liftRange 3 (U b404 5)) (addE 7 (liftRange 3 (U b404 6)) (addE 8 (liftRange 3 (U b404 7)) (addE 9 (liftRange 3 (U b404 8)) (addE 10 (liftRange 3 (U b404 9)) (addE 11 (liftRange 3 (U b404 10)) (addE 12 (liftRange 3 (U b404 11)) (finishP (pf4 36) 12 13 4 (by decide +kernel))))))))))))))

private theorem s268 : R (pf45 1060) 19 Z 4 :=
  J 21 (U b404 13) (J 23 (U b404 14) (J 25 (U b405 0) (J 27 (U b405 1) (J 29 (U b405 2) (J 31 (U b405 3) (U b406 0))))))

private theorem s269 : R (pf4 36) 17 19 5 :=
  takeP (pf4 36) 8 4 (addE 1 (liftRange 3 s268) (addE 2 (liftRange 3 (U b407 0)) (addE 3 (liftRange 3 (U b407 1)) (addE 4 (liftRange 3 (U b407 2)) (addE 5 (liftRange 3 (U b407 3)) (addE 6 (liftRange 3 (U b407 4)) (addE 7 (liftRange 3 (U b407 5)) (addE 8 (liftRange 3 (U b407 6)) (addE 9 (liftRange 3 (U b407 7)) (addE 10 (liftRange 3 (U b407 8)) (finishP (pf4 36) 16 11 4 (by decide +kernel))))))))))))

private theorem s270 : R (pf4 36) 19 21 5 :=
  takeP (pf4 36) 9 4 (addE 1 (liftRange 3 (J 23 (U b407 9) (J 25 (U b407 10) (U b408 0)))) (addE 2 (liftRange 3 (U b409 0)) (addE 3 (liftRange 3 (U b409 1)) (addE 4 (liftRange 3 (U b409 2)) (addE 5 (liftRange 3 (U b409 3)) (addE 6 (liftRange 3 (U b409 4)) (addE 7 (liftRange 3 (U b409 5)) (addE 8 (liftRange 3 (U b409 6)) (addE 9 (liftRange 3 (U b409 7)) (addE 10 (liftRange 3 (U b409 8)) (finishP (pf4 36) 18 11 4 (by decide +kernel))))))))))))

private theorem s271 : R (pf4 36) 9 Z 5 :=
  J 11 (U b390 11) (J 13 s264 (J 15 s267 (J 17 (U b404 12) (J 19 s269 (J 21 s270 (J 23 (U b409 9) (J 25 (U b410 0) (U b411 0))))))))

private theorem s272 : R (pf74 33860) 24383 Z 3 :=
  J 24895 (U b412 7) (J 25407 (U b412 8) (J 25919 (U b413 0) (J 26431 (U b413 1) (J 26943 (U b413 2) (J 27455 (U b414 0) (U b415 0))))))

private theorem s273 : R (pf74 33860) 21311 Z 3 :=
  J 21823 (U b412 1) (J 22335 (U b412 2) (J 22847 (U b412 3) (J 23359 (U b412 4) (J 23871 (U b412 5) (J 24383 (U b412 6) s272)))))

private theorem s274 : R (pf74 33860) 18239 Z 3 :=
  J 18751 (U b411 14) (J 19263 (U b411 15) (J 19775 (U b411 16) (J 20287 (U b411 17) (J 20799 (U b411 18) (J 21311 (U b412 0) s273)))))

private theorem s275 : R (pf74 33860) 15167 Z 3 :=
  J 15679 (U b411 8) (J 16191 (U b411 9) (J 16703 (U b411 10) (J 17215 (U b411 11) (J 17727 (U b411 12) (J 18239 (U b411 13) s274)))))

private theorem s276 : R (pf12 1092) 397 399 4 :=
  takeP (pf12 1092) 198 3 (addE 1 (liftRange 2 (J 14143 (U b411 5) (J 14655 (U b411 6) (J 15167 (U b411 7) s275)))) (addE 2 (liftRange 2 (U b415 1)) (addE 3 (liftRange 2 (U b415 2)) (finishP (pf12 1092) 396 4 3 (by decide +kernel)))))

private theorem s277 : N (pf76 1082436) 4935 2 :=
  liftRange 1 (J 88797 (U b415 9) (J 96989 (U b416 0) (J 105181 (U b416 1) (J 113373 (U b417 0) (J 121565 (U b417 1) (U b418 0))))))

private theorem s278 : R (pf75 33860) 4931 4939 3 :=
  J 4935 (J 4933 (U b415 8) (takeP (pf75 33860) 2466 2 (addE 1 s277 (finishP (pf75 33860) 4932 2 2 (by decide +kernel))))) (U b418 1)

private theorem s279 : R (pf77 1082436) 73009 Z 2 :=
  J 81201 (U b419 0) (J 89393 (U b419 1) (J 97585 (U b420 0) (J 105777 (U b420 1) (J 113969 (U b421 0) (J 122161 (U b421 1) (U b422 0))))))

private theorem s280 : R (pf75 33860) 4993 4995 3 :=
  takeP (pf75 33860) 2496 2 (addE 1 (liftRange 1 (J 73009 (U b418 8) s279)) (finishP (pf75 33860) 4992 2 2 (by decide +kernel)))

private theorem s281 : R (pf75 33860) 4931 4995 3 :=
  J 4963 (J 4947 (J 4939 s278 (U b418 2)) (U b418 3)) (J 4979 (U b418 4) (J 4987 (U b418 5) (J 4991 (U b418 6) (J 4993 (U b418 7) s280))))

private theorem s282 : R (pf78 1082436) 69365 Z 2 :=
  J 77557 (U b423 0) (J 85749 (U b423 1) (J 93941 (U b424 0) (J 102133 (U b424 1) (J 110325 (U b425 0) (J 118517 (U b425 1) (U b426 0))))))

private theorem s283 : R (pf75 33860) 5011 5013 3 :=
  takeP (pf75 33860) 2505 2 (addE 1 (liftRange 1 (J 69365 (U b422 2) s282)) (finishP (pf75 33860) 5010 2 2 (by decide +kernel)))

private theorem s284 : R (pf79 1082436) 5109 Z 2 :=
  J 55045 (U b426 7) (J 63237 (U b426 8) (J 71429 (U b427 0) (J 79621 (U b427 1) (J 87813 (U b428 0) (J 96005 (U b428 1) (U b429 0))))))

private theorem s285 : R (pf75 33860) 5107 5111 3 :=
  J 5109 (takeP (pf75 33860) 2553 2 (addE 1 (liftRange 1 s284) (finishP (pf75 33860) 5106 2 2 (by decide +kernel)))) (U b429 1)

private theorem s286 : N (pf80 1082436) 5169 2 :=
  liftRange 1 (J 48923 (U b429 7) (J 57115 (U b429 8) (J 65307 (U b429 9) (J 73499 (U b430 0) (J 81691 (U b430 1) (U b431 0))))))

private theorem s287 : R (pf75 33860) 5163 5171 3 :=
  J 5167 (U b429 6) (J 5169 (takeP (pf75 33860) 2583 2 (addE 1 s286 (finishP (pf75 33860) 5166 2 2 (by decide +kernel)))) (U b431 1))

private theorem s288 : R (pf75 33860) 5059 5187 3 :=
  J 5123 (J 5091 (U b426 5) (J 5107 (U b426 6) (J 5115 (J 5111 s285 (U b429 2)) (U b429 3)))) (J 5155 (U b429 4) (J 5171 (J 5163 (U b429 5) s287) (U b431 2)))

private theorem s289 : R (pf75 33860) 4931 5187 3 :=
  J 5059 (J 4995 s281 (J 5027 (J 5011 (U b422 1) (J 5019 (J 5015 (J 5013 s283 (U b426 1)) (U b426 2)) (U b426 3))) (U b426 4))) s288

private theorem s290 : N (pf81 1082436) 5229 2 :=
  liftRange 1 (J 44129 (U b431 5) (J 52321 (U b431 6) (J 60513 (U b432 0) (J 68705 (U b432 1) (J 76897 (U b432 2) (U b433 0))))))

private theorem s291 : R (pf75 33860) 5227 5235 3 :=
  J 5231 (J 5229 (takeP (pf75 33860) 2613 2 (addE 1 s290 (finishP (pf75 33860) 5226 2 2 (by decide +kernel)))) (U b433 1)) (U b433 2)

private theorem s292 : R (pf75 33860) 5281 5283 3 :=
  takeP (pf75 33860) 2640 2 (addE 1 (liftRange 1 (J 40623 (U b433 8) (J 48815 (U b433 9) (J 57007 (U b433 10) (J 65199 (U b433 11) (U b434 0)))))) (finishP (pf75 33860) 5280 2 2 (by decide +kernel)))

private theorem s293 : R (pf75 33860) 5187 5315 3 :=
  J 5251 (J 5219 (U b431 3) (J 5235 (J 5227 (U b431 4) s291) (U b433 3))) (J 5283 (J 5267 (U b433 4) (J 5275 (U b433 5) (J 5279 (U b433 6) (J 5281 (U b433 7) s292)))) (U b434 1))

private theorem s294 : R (pf75 33860) 6211 Z 3 :=
  J 6723 (J 6467 (U b438 0) (U b439 0)) (J 7235 (U b440 0) (J 7747 (U b440 1) (J 8259 (U b441 0) (J 8771 (U b441 1) (J 9283 (U b442 0) (U b443 0))))))

private theorem s295 : R (pf75 33860) 4675 Z 3 :=
  J 5187 (J 4931 (U b415 7) s289) (J 5699 (J 5443 (J 5315 s293 (U b434 2)) (U b434 3)) (J 6211 (J 5955 (J 5827 (U b435 0) (U b436 0)) (U b437 0)) s294))

private theorem s296 : R (pf12 1092) 421 423 4 :=
  takeP (pf12 1092) 210 3 (addE 1 (liftRange 2 (J 4675 (U b415 6) s295)) (addE 2 (liftRange 2 (U b443 1)) (addE 3 (liftRange 2 (U b443 2)) (finishP (pf12 1092) 420 4 3 (by decide +kernel)))))

private theorem s297 : R (pf83 33860) 3673 3675 3 :=
  takeP (pf83 33860) 1836 2 (addE 1 (liftRange 1 (J 134921 (U b443 9) (J 143113 (U b444 0) (U b445 0)))) (finishP (pf83 33860) 3672 2 2 (by decide +kernel)))

private theorem s298 : R (pf85 1082436) 88065 Z 2 :=
  J 96257 (U b446 0) (J 104449 (U b446 1) (J 112641 (U b447 0) (J 120833 (U b447 1) (J 129025 (U b448 0) (J 137217 (U b448 1) (U b449 0))))))

private theorem s299 : R (pf83 33860) 3727 3729 3 :=
  takeP (pf83 33860) 1863 2 (addE 1 (liftRange 1 (J 88065 (U b445 8) s298)) (finishP (pf83 33860) 3726 2 2 (by decide +kernel)))

private theorem s300 : R (pf86 1082436) 93035 Z 2 :=
  J 101227 (U b450 1) (J 109419 (U b451 0) (J 117611 (U b451 1) (J 125803 (U b452 0) (J 133995 (U b452 1) (J 142187 (U b453 0) (U b454 0))))))

private theorem s301 : R (pf83 33860) 3733 3735 3 :=
  takeP (pf83 33860) 1866 2 (addE 1 (liftRange 1 (J 84843 (U b449 2) (J 93035 (U b450 0) s300))) (finishP (pf83 33860) 3732 2 2 (by decide +kernel)))

private theorem s302 : R (pf83 33860) 3705 3769 3 :=
  J 3737 (J 3721 (U b445 5) (J 3729 (J 3725 (U b445 6) (J 3727 (U b445 7) s299)) (J 3733 (U b449 1) (J 3735 s301 (U b454 1))))) (U b454 2)

private theorem s303 : R (pf83 33860) 3577 3833 3 :=
  J 3705 (J 3641 (U b443 7) (J 3673 (U b443 8) (J 3689 (J 3681 (J 3677 (J 3675 s297 (U b445 1)) (U b445 2)) (U b445 3)) (U b445 4)))) (J 3769 s302 (U b454 3))

private theorem s304 : R (pf83 33860) 3931 3933 3 :=
  takeP (pf83 33860) 1965 2 (addE 1 (liftRange 1 (J 39563 (U b454 7) (J 47755 (U b454 8) (U b455 0)))) (finishP (pf83 33860) 3930 2 2 (by decide +kernel)))

private theorem s305 : R (pf83 33860) 3833 4089 3 :=
  J 3961 (J 3897 (U b454 4) (J 3929 (U b454 5) (J 3945 (J 3937 (J 3933 (J 3931 (U b454 6) s304) (U b455 1)) (U b456 0)) (U b456 1)))) (J 4025 (U b457 0) (U b457 1))

private theorem s306 : R (pf83 33860) 4089 Z 3 :=
  J 4601 (J 4345 (J 4217 (U b458 0) (U b459 0)) (J 4473 (U b460 0) (U b461 0))) (J 5113 (U b462 0) (J 5625 (U b463 0) (J 6137 (U b464 0) (J 6649 (U b464 1) (U b465 0)))))

private theorem s307 : R (pf12 1092) 433 435 4 :=
  takeP (pf12 1092) 216 3 (addE 1 (liftRange 2 (J 3577 (U b443 6) (J 4089 (J 3833 s303 s305) s306))) (addE 2 (liftRange 2 (U b465 1)) (addE 3 (liftRange 2 (U b465 2)) (finishP (pf12 1092) 432 4 3 (by decide +kernel)))))

private theorem s308 : R (pf12 1092) 387 451 4 :=
  J 419 (J 403 (J 395 (U b411 3) (J 399 (J 397 (U b411 4) s276) (U b415 3))) (U b415 4)) (J 435 (J 427 (J 423 (J 421 (U b415 5) s296) (U b443 3)) (J 431 (U b443 4) (J 433 (U b443 5) s307))) (U b465 3))

private theorem s309 : R (pf89 1082436) 114701 Z 2 :=
  J 122893 (U b466 0) (J 131085 (U b466 1) (J 139277 (U b467 0) (J 147469 (U b467 1) (J 155661 (U b468 0) (J 163853 (U b468 1) (U b469 0))))))

private theorem s310 : R (pf88 33860) 2551 2553 3 :=
  takeP (pf88 33860) 1275 2 (addE 1 (liftRange 1 (J 114701 (U b465 11) s309)) (addE 2 (liftRange 1 (U b469 1)) (finishP (pf88 33860) 2550 3 2 (by decide +kernel))))

private theorem s311 : R (pf90 1082436) 120143 Z 2 :=
  J 128335 (U b471 0) (J 136527 (U b471 1) (J 144719 (U b472 0) (J 152911 (U b472 1) (J 161103 (U b473 0) (J 169295 (U b473 1) (U b474 0))))))

private theorem s312 : R (pf88 33860) 2557 2559 3 :=
  takeP (pf88 33860) 1278 2 (addE 1 (liftRange 1 (J 103759 (U b469 3) (J 111951 (U b470 0) (J 120143 (U b470 1) s311)))) (addE 2 (liftRange 1 (U b474 1)) (finishP (pf88 33860) 2556 3 2 (by decide +kernel))))

private theorem s313 : R (pf88 33860) 2497 2561 3 :=
  J 2529 (U b465 7) (J 2545 (U b465 8) (J 2553 (J 2549 (U b465 9) (J 2551 (U b465 10) s310)) (J 2557 (U b469 2) (J 2559 s312 (U b474 2)))))

private theorem s314 : R (pf91 1082436) 74571 Z 2 :=
  J 82763 (U b475 1) (J 90955 (U b476 0) (J 99147 (U b476 1) (J 107339 (U b477 0) (J 115531 (U b477 1) (J 123723 (U b478 0) (U b478 1))))))

private theorem s315 : R (pf88 33860) 2593 2595 3 :=
  takeP (pf88 33860) 1296 2 (addE 1 (liftRange 1 (J 66379 (U b474 4) (J 74571 (U b475 0) s314))) (addE 2 (liftRange 1 (U b478 2)) (finishP (pf88 33860) 2592 3 2 (by decide +kernel))))

private theorem s316 : R (pf92 1082436) 2619 Z 2 :=
  J 53761 (U b478 7) (J 61953 (U b478 8) (J 70145 (U b479 0) (J 78337 (U b479 1) (J 86529 (U b480 0) (J 94721 (U b480 1) (U b481 0))))))

private theorem s317 : R (pf88 33860) 2617 2619 3 :=
  takeP (pf88 33860) 1308 2 (addE 1 (liftRange 1 s316) (addE 2 (liftRange 1 (U b481 1)) (finishP (pf88 33860) 2616 3 2 (by decide +kernel))))

private theorem s318 : R (pf88 33860) 2593 2625 3 :=
  J 2609 (J 2601 (J 2597 (J 2595 s315 (U b478 3)) (U b478 4)) (U b478 5)) (J 2617 (U b478 6) (J 2621 (J 2619 s317 (U b481 2)) (U b481 3)))

private theorem s319 : N (pf93 1082436) 2649 2 :=
  liftRange 1 (J 43611 (U b481 7) (J 51803 (U b481 8) (J 59995 (U b481 9) (J 68187 (U b482 0) (J 76379 (U b482 1) (U b483 0))))))

private theorem s320 : R (pf88 33860) 2647 2649 3 :=
  takeP (pf88 33860) 1323 2 (addE 1 s319 (addE 2 (liftRange 1 (U b483 1)) (finishP (pf88 33860) 2646 3 2 (by decide +kernel))))

private theorem s321 : R (pf88 33860) 2625 2753 3 :=
  J 2689 (J 2657 (J 2641 (U b481 4) (J 2649 (J 2645 (U b481 5) (J 2647 (U b481 6) s320)) (U b483 2))) (J 2673 (U b484 0) (U b485 0))) (J 2721 (U b486 0) (U b486 1))

private theorem s322 : R (pf88 33860) 2497 3009 3 :=
  J 2753 (J 2625 (J 2561 s313 (J 2593 (U b474 3) s318)) s321) (J 2881 (J 2817 (J 2785 (U b487 0) (U b487 1)) (U b488 0)) (U b489 0))

private theorem s323 : R (pf88 33860) 3009 Z 3 :=
  J 3521 (J 3265 (U b490 0) (J 3393 (U b491 0) (U b492 0))) (J 4033 (U b492 1) (J 4545 (U b493 0) (J 5057 (U b494 0) (U b494 1))))

private theorem s324 : R (pf12 1092) 457 459 4 :=
  takeP (pf12 1092) 228 3 (addE 1 (liftRange 2 (J 2497 (U b465 6) (J 3009 s322 s323))) (addE 2 (liftRange 2 (U b495 0)) (addE 3 (liftRange 2 (U b495 1)) (finishP (pf12 1092) 456 4 3 (by decide +kernel)))))

private theorem s325 : N (pf95 1082436) 2373 2 :=
  liftRange 1 (J 137635 (U b495 6) (J 145827 (U b495 7) (J 154019 (U b495 8) (J 162211 (U b496 0) (J 170403 (U b496 1) (U b497 0))))))

private theorem s326 : R (pf94 33860) 2371 2373 3 :=
  takeP (pf94 33860) 1185 2 (addE 1 s325 (addE 2 (liftRange 1 (U b497 1)) (finishP (pf94 33860) 2370 3 2 (by decide +kernel))))

private theorem s327 : R (pf96 1082436) 120051 Z 2 :=
  J 128243 (U b498 0) (J 136435 (U b498 1) (J 144627 (U b499 0) (J 152819 (U b499 1) (J 161011 (U b500 0) (J 169203 (U b500 1) (U b501 0))))))

private theorem s328 : R (pf94 33860) 2377 2379 3 :=
  takeP (pf94 33860) 1188 2 (addE 1 (liftRange 1 (J 120051 (U b497 4) s327)) (addE 2 (liftRange 1 (U b501 1)) (finishP (pf94 33860) 2376 3 2 (by decide +kernel))))

private theorem s329 : R (pf97 1082436) 122897 Z 2 :=
  J 131089 (U b503 0) (J 139281 (U b503 1) (J 147473 (U b504 0) (J 155665 (U b504 1) (J 163857 (U b505 0) (J 172049 (U b505 1) (U b506 0))))))

private theorem s330 : R (pf94 33860) 2383 2385 3 :=
  takeP (pf94 33860) 1191 2 (addE 1 (liftRange 1 (J 106513 (U b501 3) (J 114705 (U b502 0) (J 122897 (U b502 1) s329)))) (addE 2 (liftRange 1 (U b506 1)) (finishP (pf94 33860) 2382 3 2 (by decide +kernel))))

private theorem s331 : R (pf94 33860) 2363 2395 3 :=
  J 2379 (J 2371 (U b495 5) (J 2375 (J 2373 s326 (U b497 2)) (J 2377 (U b497 3) s328))) (J 2387 (J 2383 (U b501 2) (J 2385 s330 (U b506 2))) (U b506 3))

private theorem s332 : R (pf98 1082436) 2439 Z 2 :=
  J 53525 (U b506 7) (J 61717 (U b506 8) (J 69909 (U b507 0) (J 78101 (U b507 1) (J 86293 (U b508 0) (J 94485 (U b508 1) (U b509 0))))))

private theorem s333 : R (pf94 33860) 2437 2439 3 :=
  takeP (pf94 33860) 1218 2 (addE 1 (liftRange 1 s332) (addE 2 (liftRange 1 (U b509 1)) (finishP (pf94 33860) 2436 3 2 (by decide +kernel))))

private theorem s334 : R (pf94 33860) 2331 2459 3 :=
  J 2395 (J 2363 (U b495 4) s331) (J 2427 (U b506 4) (J 2443 (J 2435 (U b506 5) (J 2439 (J 2437 (U b506 6) s333) (U b509 2))) (U b509 3)))

private theorem s335 : N (pf99 1082436) 2469 2 :=
  liftRange 1 (J 42245 (U b509 5) (J 50437 (U b509 6) (J 58629 (U b509 7) (J 66821 (U b509 8) (J 75013 (U b510 0) (U b510 1))))))

private theorem s336 : R (pf94 33860) 2467 2469 3 :=
  takeP (pf94 33860) 1233 2 (addE 1 s335 (addE 2 (liftRange 1 (U b510 2)) (finishP (pf94 33860) 2466 3 2 (by decide +kernel))))

private theorem s337 : R (pf94 33860) 2473 2475 3 :=
  takeP (pf94 33860) 1236 2 (addE 1 (liftRange 1 (J 40561 (U b510 5) (J 48753 (U b511 0) (J 56945 (U b511 1) (J 65137 (U b511 2) (U b512 0)))))) (addE 2 (liftRange 1 (U b512 1)) (finishP (pf94 33860) 2472 3 2 (by decide +kernel))))

private theorem s338 : R (pf94 33860) 2459 2587 3 :=
  J 2523 (J 2491 (J 2475 (J 2467 (U b509 4) (J 2471 (J 2469 s336 (U b510 3)) (J 2473 (U b510 4) s337))) (U b512 2)) (U b513 0)) (U b513 1)

private theorem s339 : R (pf94 33860) 2331 Z 3 :=
  J 2843 (J 2587 (J 2459 s334 s338) (J 2715 (J 2651 (U b514 0) (U b514 1)) (U b515 0))) (J 3355 (J 3099 (J 2971 (U b516 0) (U b516 1)) (U b517 0)) (J 3867 (J 3611 (U b518 0) (U b518 1)) (U b519 0)))

private theorem s340 : R (pf12 1092) 463 465 4 :=
  takeP (pf12 1092) 231 3 (addE 1 (liftRange 2 (J 2331 (U b495 3) s339)) (addE 2 (liftRange 2 (U b519 1)) (addE 3 (liftRange 2 (U b519 2)) (finishP (pf12 1092) 462 4 3 (by decide +kernel)))))

private theorem s341 : R (pf102 1082436) 1935 Z 2 :=
  J 55685 (U b519 8) (J 63877 (U b520 0) (J 72069 (U b520 1) (J 80261 (U b520 2) (J 88453 (U b521 0) (J 96645 (U b521 1) (U b522 0))))))

private theorem s342 : R (pf101 33860) 1933 1935 3 :=
  takeP (pf101 33860) 966 2 (addE 1 (liftRange 1 s341) (addE 2 (liftRange 1 (U b522 1)) (finishP (pf101 33860) 1932 3 2 (by decide +kernel))))

private theorem s343 : N (pf103 1082436) 1953 2 :=
  liftRange 1 (J 43997 (U b522 6) (J 52189 (U b522 7) (J 60381 (U b522 8) (J 68573 (U b523 0) (J 76765 (U b523 1) (U b524 0))))))

private theorem s344 : R (pf101 33860) 1951 1953 3 :=
  takeP (pf101 33860) 975 2 (addE 1 s343 (addE 2 (liftRange 1 (U b524 1)) (finishP (pf101 33860) 1950 3 2 (by decide +kernel))))

private theorem s345 : R (pf101 33860) 1933 1965 3 :=
  J 1949 (J 1941 (J 1937 (J 1935 s342 (U b522 2)) (U b522 3)) (U b522 4)) (J 1957 (J 1953 (J 1951 (U b522 5) s344) (U b524 2)) (U b524 3))

private theorem s346 : R (pf101 33860) 1869 Z 3 :=
  J 2381 (J 2125 (J 1997 (J 1933 (U b519 7) (J 1965 s345 (U b525 0))) (U b526 0)) (J 2253 (U b527 0) (U b528 0))) (J 2893 (J 2637 (U b529 0) (U b530 0)) (J 3405 (U b531 0) (U b532 0)))

private theorem s347 : R (pf12 1092) 487 489 4 :=
  takeP (pf12 1092) 243 3 (addE 1 (liftRange 2 (J 1869 (U b519 6) s346)) (addE 2 (liftRange 2 (U b532 1)) (addE 3 (liftRange 2 (U b532 2)) (finishP (pf12 1092) 486 4 3 (by decide +kernel)))))

private theorem s348 : R (pf12 1092) 451 515 4 :=
  J 483 (J 467 (J 459 (J 455 (U b465 4) (J 457 (U b465 5) s324)) (J 463 (U b495 2) (J 465 s340 (U b519 3)))) (U b519 4)) (J 499 (J 491 (J 487 (U b519 5) (J 489 s347 (U b532 3))) (U b532 4)) (U b533 0))

private theorem s349 : N (pf105 1082436) 1533 2 :=
  liftRange 1 (J 42987 (U b533 6) (J 51179 (U b533 7) (J 59371 (U b533 8) (J 67563 (U b533 9) (J 75755 (U b533 10) (U b534 0))))))

private theorem s350 : R (pf104 33860) 1531 1533 3 :=
  takeP (pf104 33860) 765 2 (addE 1 s349 (addE 2 (liftRange 1 (U b534 1)) (finishP (pf104 33860) 1530 3 2 (by decide +kernel))))

private theorem s351 : R (pf104 33860) 1479 1607 3 :=
  J 1543 (J 1511 (U b533 3) (J 1527 (U b533 4) (J 1535 (J 1531 (U b533 5) (J 1533 s350 (U b534 2))) (U b534 3)))) (J 1575 (U b535 0) (U b536 0))

private theorem s352 : R (pf104 33860) 1479 Z 3 :=
  J 1991 (J 1735 (J 1607 s351 (U b536 1)) (J 1863 (U b537 0) (U b538 0))) (J 2503 (J 2247 (U b538 1) (U b539 0)) (J 3015 (U b539 1) (U b540 0)))

private theorem s353 : R (pf12 1092) 523 525 4 :=
  takeP (pf12 1092) 261 3 (addE 1 (liftRange 2 (J 1479 (U b533 2) s352)) (addE 2 (liftRange 2 (U b540 1)) (addE 3 (liftRange 2 (U b540 2)) (finishP (pf12 1092) 522 4 3 (by decide +kernel)))))

private theorem s354 : R (pf107 1082436) 63035 Z 2 :=
  J 71227 (U b540 12) (J 79419 (U b541 0) (J 87611 (U b541 1) (J 95803 (U b542 0) (J 103995 (U b542 1) (J 112187 (U b543 0) (U b544 0))))))

private theorem s355 : R (pf106 33860) 1381 1383 3 :=
  takeP (pf106 33860) 690 2 (addE 1 (liftRange 1 (J 63035 (U b540 11) s354)) (addE 2 (liftRange 1 (U b544 1)) (finishP (pf106 33860) 1380 3 2 (by decide +kernel))))

private theorem s356 : R (pf106 33860) 1353 1609 3 :=
  J 1481 (J 1417 (J 1385 (J 1369 (U b540 8) (J 1377 (U b540 9) (J 1381 (U b540 10) (J 1383 s355 (U b544 2))))) (U b544 3)) (U b545 0)) (U b546 0)

private theorem s357 : R (pf12 1092) 541 543 4 :=
  takeP (pf12 1092) 270 3 (addE 1 (liftRange 2 (J 1353 (U b540 7) (J 1865 (J 1609 s356 (U b547 0)) (J 2377 (J 2121 (U b548 0) (U b549 0)) (U b550 0))))) (addE 2 (liftRange 2 (U b550 1)) (addE 3 (liftRange 2 (U b550 2)) (finishP (pf12 1092) 540 4 3 (by decide +kernel)))))

private theorem s358 : R (pf12 1092) 515 547 4 :=
  J 531 (J 523 (U b533 1) (J 527 (J 525 s353 (U b540 3)) (U b540 4))) (J 539 (U b540 5) (J 543 (J 541 (U b540 6) s357) (U b550 3)))

private theorem s359 : R (pf109 1082436) 166587 Z 2 :=
  J 174779 (U b552 0) (J 182971 (U b552 1) (J 191163 (U b553 0) (J 199355 (U b553 1) (J 207547 (U b554 0) (J 215739 (U b554 1) (U b555 0))))))

private theorem s360 : R (pf108 33860) 1327 1329 3 :=
  takeP (pf108 33860) 663 2 (addE 1 (liftRange 1 (J 150203 (U b550 7) (J 158395 (U b551 0) (J 166587 (U b551 1) s359)))) (addE 2 (liftRange 1 (U b555 1)) (finishP (pf108 33860) 1326 3 2 (by decide +kernel))))

private theorem s361 : R (pf108 33860) 1317 1573 3 :=
  J 1445 (J 1381 (J 1349 (J 1333 (J 1325 (U b550 5) (J 1329 (J 1327 (U b550 6) s360) (U b555 2))) (U b555 3)) (U b555 4)) (U b556 0)) (U b557 0)

private theorem s362 : N (pf108 33860) 549 3 :=
  liftRange 2 (J 1317 (U b550 4) (J 1829 (J 1573 s361 (U b558 0)) (J 2341 (J 2085 (U b559 0) (U b559 1)) (J 2853 (U b560 0) (U b560 1)))))

private theorem s363 : R (pf12 1092) 547 549 4 :=
  takeP (pf12 1092) 273 3 (addE 1 s362 (addE 2 (liftRange 2 (U b561 0)) (addE 3 (liftRange 2 (U b561 1)) (finishP (pf12 1092) 546 4 3 (by decide +kernel)))))

private theorem s364 : N (pf111 1082436) 1203 2 :=
  liftRange 1 (J 44361 (U b561 13) (J 52553 (U b561 14) (J 60745 (U b561 15) (J 68937 (U b561 16) (J 77129 (U b561 17) (U b562 0))))))

private theorem s365 : R (pf110 33860) 1201 1203 3 :=
  takeP (pf110 33860) 600 2 (addE 1 s364 (addE 2 (liftRange 1 (U b562 1)) (finishP (pf110 33860) 1200 3 2 (by decide +kernel))))

private theorem s366 : R (pf110 33860) 1171 1299 3 :=
  J 1235 (J 1203 (J 1187 (U b561 9) (J 1195 (U b561 10) (J 1199 (U b561 11) (J 1201 (U b561 12) s365)))) (U b563 0)) (U b564 0)

private theorem s367 : N (pf110 33860) 579 3 :=
  liftRange 2 (J 1171 (U b561 8) (J 1683 (J 1427 (J 1299 s366 (U b564 1)) (U b565 0)) (J 2195 (J 1939 (U b566 0) (U b566 1)) (U b567 0))))

private theorem s368 : R (pf12 1092) 577 579 4 :=
  takeP (pf12 1092) 288 3 (addE 1 s367 (addE 2 (liftRange 2 (U b567 1)) (addE 3 (liftRange 2 (U b567 2)) (finishP (pf12 1092) 576 4 3 (by decide +kernel)))))

private theorem s369 : R (pf12 1092) 547 579 4 :=
  J 563 (J 555 (J 551 (J 549 s363 (U b561 2)) (U b561 3)) (U b561 4)) (J 571 (U b561 5) (J 575 (U b561 6) (J 577 (U b561 7) s368)))

private theorem s370 : R (pf113 1082436) 146979 Z 2 :=
  J 155171 (U b571 1) (J 163363 (U b572 0) (J 171555 (U b572 1) (J 179747 (U b573 0) (J 187939 (U b573 1) (J 196131 (U b574 0) (U b575 0))))))

private theorem s371 : R (pf113 1082436) 1095 Z 2 :=
  J 106019 (U b568 2) (J 114211 (U b569 0) (J 122403 (U b569 1) (J 130595 (U b570 0) (J 138787 (U b570 1) (J 146979 (U b571 0) s370)))))

private theorem s372 : R (pf112 33860) 1093 1095 3 :=
  takeP (pf112 33860) 546 2 (addE 1 (liftRange 1 s371) (addE 2 (liftRange 1 (U b575 1)) (finishP (pf112 33860) 1092 3 2 (by decide +kernel))))

private theorem s373 : R (pf112 33860) 1083 1339 3 :=
  J 1211 (J 1147 (J 1115 (J 1099 (J 1091 (U b568 0) (J 1095 (J 1093 (U b568 1) s372) (U b575 2))) (U b575 3)) (U b576 0)) (U b576 1)) (U b577 0)

private theorem s374 : R (pf12 1092) 601 603 4 :=
  takeP (pf12 1092) 300 3 (addE 1 (liftRange 2 (J 1083 (U b567 6) (J 1595 (J 1339 s373 (U b578 0)) (J 2107 (J 1851 (U b578 1) (U b579 0)) (U b580 0))))) (addE 2 (liftRange 2 (U b580 1)) (finishP (pf12 1092) 600 3 3 (by decide +kernel))))

private theorem s375 : N (pf115 1082436) 1089 2 :=
  liftRange 1 (J 48063 (U b580 6) (J 56255 (U b580 7) (J 64447 (U b580 8) (J 72639 (U b581 0) (J 80831 (U b581 1) (U b582 0))))))

private theorem s376 : R (pf114 33860) 1087 1089 3 :=
  takeP (pf114 33860) 543 2 (addE 1 s375 (addE 2 (liftRange 1 (U b582 1)) (finishP (pf114 33860) 1086 3 2 (by decide +kernel))))

private theorem s377 : R (pf114 33860) 1063 1319 3 :=
  J 1191 (J 1127 (J 1095 (J 1079 (U b580 4) (J 1087 (U b580 5) (J 1091 (J 1089 s376 (U b582 2)) (U b583 0)))) (U b584 0)) (U b584 1)) (U b584 2)

private theorem s378 : R (pf12 1092) 607 609 4 :=
  takeP (pf12 1092) 303 3 (addE 1 (liftRange 2 (J 1063 (U b580 3) (J 1575 (J 1319 s377 (U b585 0)) (J 2087 (U b586 0) (U b587 0))))) (addE 2 (liftRange 2 (U b587 1)) (finishP (pf12 1092) 606 3 3 (by decide +kernel))))

private theorem s379 : R (pf117 1082436) 184393 Z 2 :=
  J 192585 (U b588 0) (J 200777 (U b588 1) (J 208969 (U b589 0) (J 217161 (U b589 1) (J 225353 (U b590 0) (J 233545 (U b590 1) (U b591 0))))))

private theorem s380 : R (pf116 33860) 1051 1053 3 :=
  takeP (pf116 33860) 525 2 (addE 1 (liftRange 1 (J 184393 (U b587 6) s379)) (addE 2 (liftRange 1 (U b591 1)) (finishP (pf116 33860) 1050 3 2 (by decide +kernel))))

private theorem s381 : R (pf118 1082436) 61905 Z 2 :=
  J 70097 (U b591 5) (J 78289 (U b592 0) (J 86481 (U b592 1) (J 94673 (U b593 0) (J 102865 (U b593 1) (J 111057 (U b594 0) (U b595 0))))))

private theorem s382 : R (pf116 33860) 1063 1065 3 :=
  takeP (pf116 33860) 531 2 (addE 1 (liftRange 1 (J 61905 (U b591 4) s381)) (addE 2 (liftRange 1 (U b595 1)) (finishP (pf116 33860) 1062 3 2 (by decide +kernel))))

private theorem s383 : R (pf116 33860) 1047 1079 3 :=
  J 1063 (J 1055 (J 1051 (U b587 5) (J 1053 s380 (U b591 2))) (U b591 3)) (J 1071 (J 1067 (J 1065 s382 (U b595 2)) (U b595 3)) (U b595 4))

private theorem s384 : R (pf116 33860) 1047 Z 3 :=
  J 1559 (J 1303 (J 1175 (J 1111 (J 1079 s383 (U b596 0)) (U b596 1)) (U b597 0)) (U b598 0)) (J 2071 (J 1815 (U b599 0) (U b599 1)) (U b600 0))

private theorem s385 : R (pf12 1092) 613 615 4 :=
  takeP (pf12 1092) 306 3 (addE 1 (liftRange 2 (J 1047 (U b587 4) s384)) (addE 2 (liftRange 2 (U b600 1)) (finishP (pf12 1092) 612 3 3 (by decide +kernel))))

private theorem s386 : N (pf120 1082436) 1023 2 :=
  liftRange 1 (J 41747 (U b600 8) (J 49939 (U b600 9) (J 58131 (U b600 10) (J 66323 (U b600 11) (J 74515 (U b601 0) (U b601 1))))))

private theorem s387 : R (pf119 33860) 1021 1023 3 :=
  takeP (pf119 33860) 510 2 (addE 1 s386 (addE 2 (liftRange 1 (U b601 2)) (finishP (pf119 33860) 1020 3 2 (by decide +kernel))))

private theorem s388 : R (pf119 33860) 997 1253 3 :=
  J 1125 (J 1061 (J 1029 (J 1013 (U b600 6) (J 1021 (U b600 7) (J 1025 (J 1023 s387 (U b601 3)) (U b601 4)))) (U b602 0)) (U b602 1)) (U b603 0)

private theorem s389 : R (pf12 1092) 631 633 4 :=
  takeP (pf12 1092) 315 3 (addE 1 (liftRange 2 (J 997 (U b600 5) (J 1509 (J 1253 s388 (U b603 1)) (J 2021 (J 1765 (U b604 0) (U b605 0)) (U b606 0))))) (addE 2 (liftRange 2 (U b606 1)) (finishP (pf12 1092) 630 3 3 (by decide +kernel))))

private theorem s390 : R (pf12 1092) 611 643 4 :=
  J 627 (J 619 (J 615 (J 613 (U b587 3) s385) (U b600 2)) (U b600 3)) (J 635 (J 631 (U b600 4) (J 633 s389 (U b606 2))) (U b606 3))

private theorem s391 : R (pf12 1092) 579 643 4 :=
  J 611 (J 595 (U b567 3) (J 603 (J 599 (U b567 4) (J 601 (U b567 5) s374)) (J 607 (U b580 2) (J 609 s378 (U b587 2))))) s390

private theorem s392 : N (pf122 1082436) 993 2 :=
  liftRange 1 (J 41907 (U b606 8) (J 50099 (U b606 9) (J 58291 (U b606 10) (J 66483 (U b606 11) (J 74675 (U b607 0) (U b607 1))))))

private theorem s393 : R (pf121 33860) 991 993 3 :=
  takeP (pf121 33860) 495 2 (addE 1 s392 (addE 2 (liftRange 1 (U b607 2)) (finishP (pf121 33860) 990 3 2 (by decide +kernel))))

private theorem s394 : R (pf121 33860) 969 1225 3 :=
  J 1097 (J 1033 (J 1001 (J 985 (U b606 5) (J 993 (J 989 (U b606 6) (J 991 (U b606 7) s393)) (U b608 0))) (U b608 1)) (U b609 0)) (U b609 1)

private theorem s395 : R (pf12 1092) 643 645 4 :=
  takeP (pf12 1092) 321 3 (addE 1 (liftRange 2 (J 969 (U b606 4) (J 1481 (J 1225 s394 (U b610 0)) (J 1993 (J 1737 (U b610 1) (U b611 0)) (U b612 0))))) (addE 2 (liftRange 2 (U b612 1)) (finishP (pf12 1092) 642 3 3 (by decide +kernel))))

private theorem s396 : R (pf124 1082436) 189683 Z 2 :=
  J 197875 (U b617 0) (J 206067 (U b617 1) (J 214259 (U b618 0) (J 222451 (U b618 1) (J 230643 (U b619 0) (J 238835 (U b619 1) (U b620 0))))))

private theorem s397 : R (pf124 1082436) 140531 Z 2 :=
  J 148723 (U b614 0) (J 156915 (U b614 1) (J 165107 (U b615 0) (J 173299 (U b615 1) (J 181491 (U b616 0) (J 189683 (U b616 1) s396)))))

private theorem s398 : R (pf123 33860) 937 939 3 :=
  takeP (pf123 33860) 468 2 (addE 1 (liftRange 1 (J 124147 (U b612 9) (J 132339 (U b613 0) (J 140531 (U b613 1) s397)))) (addE 2 (liftRange 1 (U b620 1)) (finishP (pf123 33860) 936 3 2 (by decide +kernel))))

private theorem s399 : R (pf123 33860) 931 1187 3 :=
  J 1059 (J 995 (J 963 (J 947 (J 939 (J 935 (U b612 7) (J 937 (U b612 8) s398)) (U b620 2)) (U b620 3)) (U b620 4)) (U b621 0)) (U b621 1)

private theorem s400 : R (pf12 1092) 661 663 4 :=
  takeP (pf12 1092) 330 3 (addE 1 (liftRange 2 (J 931 (U b612 6) (J 1443 (J 1187 s399 (U b622 0)) (J 1955 (J 1699 (U b622 1) (U b623 0)) (U b623 1))))) (addE 2 (liftRange 2 (U b623 2)) (finishP (pf12 1092) 660 3 3 (by decide +kernel))))

private theorem s401 : R (pf125 33860) 675 Z 3 :=
  J 909 (U b623 6) (J 1421 (J 1165 (J 1037 (U b624 0) (U b625 0)) (U b625 1)) (J 1933 (J 1677 (U b626 0) (U b626 1)) (U b627 0)))

private theorem s402 : R (pf12 1092) 673 675 4 :=
  takeP (pf12 1092) 336 3 (addE 1 (liftRange 2 s401) (addE 2 (liftRange 2 (U b627 1)) (finishP (pf12 1092) 672 3 3 (by decide +kernel))))

private theorem s403 : R (pf12 1092) 643 675 4 :=
  J 659 (J 651 (J 647 (J 645 s395 (U b612 2)) (U b612 3)) (U b612 4)) (J 667 (J 663 (J 661 (U b612 5) s400) (U b623 3)) (J 671 (U b623 4) (J 673 (U b623 5) s402)))

private theorem s404 : R (pf126 33860) 693 Z 3 :=
  J 877 (U b627 3) (J 1389 (J 1133 (J 1005 (U b628 0) (U b629 0)) (U b629 1)) (J 1901 (J 1645 (U b630 0) (U b630 1)) (U b631 0)))

private theorem s405 : R (pf12 1092) 691 693 4 :=
  takeP (pf12 1092) 345 3 (addE 1 (liftRange 2 s404) (addE 2 (liftRange 2 (U b631 1)) (finishP (pf12 1092) 690 3 3 (by decide +kernel))))

private theorem s406 : R (pf128 1082436) 163023 Z 2 :=
  J 171215 (U b634 1) (J 179407 (U b635 0) (J 187599 (U b635 1) (J 195791 (U b636 0) (J 203983 (U b636 1) (J 212175 (U b637 0) (U b638 0))))))

private theorem s407 : R (pf128 1082436) 113871 Z 2 :=
  J 122063 (U b631 11) (J 130255 (U b632 0) (J 138447 (U b632 1) (J 146639 (U b633 0) (J 154831 (U b633 1) (J 163023 (U b634 0) s406)))))

private theorem s408 : R (pf127 33860) 823 825 3 :=
  takeP (pf127 33860) 411 2 (addE 1 (liftRange 1 (J 113871 (U b631 10) s407)) (addE 2 (liftRange 1 (U b638 1)) (finishP (pf127 33860) 822 3 2 (by decide +kernel))))

private theorem s409 : R (pf127 33860) 819 1075 3 :=
  J 947 (J 883 (J 851 (J 835 (J 827 (J 823 (U b631 9) (J 825 s408 (U b638 2))) (U b638 3)) (U b638 4)) (U b639 0)) (U b639 1)) (U b639 2)

private theorem s410 : R (pf12 1092) 733 735 4 :=
  takeP (pf12 1092) 366 3 (addE 1 (liftRange 2 (J 819 (U b631 8) (J 1331 (J 1075 s409 (U b640 0)) (J 1843 (U b641 0) (U b642 0))))) (addE 2 (liftRange 2 (U b642 1)) (finishP (pf12 1092) 732 3 3 (by decide +kernel))))

private theorem s411 : N (pf130 1082436) 813 2 :=
  liftRange 1 (J 42591 (U b642 9) (J 50783 (U b642 10) (J 58975 (U b642 11) (J 67167 (U b642 12) (J 75359 (U b643 0) (U b643 1))))))

private theorem s412 : R (pf129 33860) 811 813 3 :=
  takeP (pf129 33860) 405 2 (addE 1 s411 (addE 2 (liftRange 1 (U b643 2)) (finishP (pf129 33860) 810 3 2 (by decide +kernel))))

private theorem s413 : R (pf129 33860) 797 1053 3 :=
  J 925 (J 861 (J 829 (J 813 (J 805 (U b642 6) (J 809 (U b642 7) (J 811 (U b642 8) s412))) (U b644 0)) (U b644 1)) (U b644 2)) (U b644 3)

private theorem s414 : R (pf12 1092) 751 753 4 :=
  takeP (pf12 1092) 375 3 (addE 1 (liftRange 2 (J 797 (U b642 5) (J 1309 (J 1053 s413 (U b645 0)) (J 1821 (U b646 0) (U b647 0))))) (addE 2 (liftRange 2 (U b647 1)) (finishP (pf12 1092) 750 3 3 (by decide +kernel))))

private theorem s415 : N (pf131 33860) 759 3 :=
  liftRange 2 (J 791 (U b647 4) (J 1303 (J 1047 (J 919 (U b647 5) (U b648 0)) (U b648 1)) (J 1815 (U b649 0) (U b650 0))))

private theorem s416 : R (pf12 1092) 757 759 4 :=
  takeP (pf12 1092) 378 3 (addE 1 s415 (addE 2 (liftRange 2 (U b650 1)) (finishP (pf12 1092) 756 3 3 (by decide +kernel))))

private theorem s417 : R (pf12 1092) 739 771 4 :=
  J 755 (J 747 (U b642 3) (J 751 (U b642 4) (J 753 s414 (U b647 2)))) (J 763 (J 759 (J 757 (U b647 3) s416) (U b650 2)) (U b650 3))

private theorem s418 : R (pf12 1092) 787 789 4 :=
  takeP (pf12 1092) 393 3 (addE 1 (liftRange 2 (J 1301 (J 1045 (U b650 5) (U b651 0)) (J 1813 (U b652 0) (U b652 1)))) (addE 2 (liftRange 2 (U b652 2)) (finishP (pf12 1092) 786 3 3 (by decide +kernel))))

private theorem s419 : R (pf12 1092) 811 813 4 :=
  takeP (pf12 1092) 405 3 (addE 1 (liftRange 2 (J 1325 (J 1069 (U b653 0) (U b654 0)) (U b655 0))) (addE 2 (liftRange 2 (U b655 1)) (finishP (pf12 1092) 810 3 3 (by decide +kernel))))

private theorem s420 : R (pf12 1092) 823 825 4 :=
  takeP (pf12 1092) 411 3 (addE 1 (liftRange 2 (J 1337 (J 1081 (U b656 0) (U b657 0)) (U b658 0))) (addE 2 (liftRange 2 (U b658 1)) (finishP (pf12 1092) 822 3 3 (by decide +kernel))))

private theorem s421 : R (pf12 1092) 803 835 4 :=
  J 819 (J 811 (U b652 6) (J 815 (J 813 s419 (U b655 2)) (U b655 3))) (J 827 (J 823 (U b655 4) (J 825 s420 (U b658 2))) (U b658 3))

private theorem s422 : R (pf12 1092) 853 855 4 :=
  takeP (pf12 1092) 426 3 (addE 1 (liftRange 2 (J 1367 (J 1111 (U b659 0) (U b660 0)) (U b660 1))) (addE 2 (liftRange 2 (U b660 2)) (finishP (pf12 1092) 852 3 3 (by decide +kernel))))

private theorem s423 : R (pf12 1092) 877 879 4 :=
  takeP (pf12 1092) 438 3 (addE 1 (liftRange 2 (J 1391 (J 1135 (U b661 0) (U b662 0)) (U b662 1))) (addE 2 (liftRange 2 (U b662 2)) (finishP (pf12 1092) 876 3 3 (by decide +kernel))))

private theorem s424 : R (pf12 1092) 835 899 4 :=
  J 867 (J 851 (U b658 4) (J 859 (J 855 (J 853 (U b658 5) s422) (U b660 3)) (U b660 4))) (J 883 (J 875 (U b660 5) (J 879 (J 877 (U b660 6) s423) (U b662 3))) (U b662 4))

private theorem s425 : R (pf12 1092) 907 909 4 :=
  takeP (pf12 1092) 453 3 (addE 1 (liftRange 2 (J 1421 (J 1165 (U b663 0) (U b663 1)) (U b664 0))) (addE 2 (liftRange 2 (U b664 1)) (finishP (pf12 1092) 906 3 3 (by decide +kernel))))

private theorem s426 : R (pf12 1092) 937 939 4 :=
  takeP (pf12 1092) 468 3 (addE 1 (liftRange 2 (J 1451 (J 1195 (U b664 7) (U b665 0)) (U b665 1))) (addE 2 (liftRange 2 (U b665 2)) (finishP (pf12 1092) 936 3 3 (by decide +kernel))))

private theorem s427 : R (pf12 1092) 899 963 4 :=
  J 931 (J 915 (J 907 (U b662 5) (J 911 (J 909 s425 (U b664 2)) (U b664 3))) (U b664 4)) (J 947 (J 939 (J 935 (U b664 5) (J 937 (U b664 6) s426)) (U b665 3)) (U b665 4))

private theorem s428 : R (pf12 1092) 967 969 4 :=
  takeP (pf12 1092) 483 3 (addE 1 (liftRange 2 (J 1481 (J 1225 (U b666 0) (U b666 1)) (U b667 0))) (addE 2 (liftRange 2 (U b667 1)) (finishP (pf12 1092) 966 3 3 (by decide +kernel))))

private theorem s429 : R (pf12 1092) 991 993 4 :=
  takeP (pf12 1092) 495 3 (addE 1 (liftRange 2 (J 1505 (U b668 0) (U b668 1))) (addE 2 (liftRange 2 (U b668 2)) (finishP (pf12 1092) 990 3 3 (by decide +kernel))))

private theorem s430 : R (pf12 1092) 963 995 4 :=
  J 979 (J 971 (J 967 (U b665 5) (J 969 s428 (U b667 2))) (U b667 3)) (J 987 (U b667 4) (J 991 (U b667 5) (J 993 s429 (U b668 3))))

private theorem s431 : R (pf12 1092) 1027 Z 4 :=
  J 1091 (J 1059 (J 1043 (U b671 0) (U b672 0)) (J 1075 (U b673 0) (U b673 1))) (J 1155 (J 1123 (U b674 0) (U b674 1)) (J 1219 (U b675 0) (U b676 0)))

private theorem s432 : R (pf12 1092) 771 Z 4 :=
  J 835 (J 803 (J 787 (U b650 4) (J 795 (J 791 (J 789 s418 (U b652 3)) (U b652 4)) (U b652 5))) s421) (J 899 s424 (J 963 s427 (J 1027 (J 995 s430 (J 1011 (U b669 0) (U b670 0))) s431)))

private theorem s433 : R (pf12 1092) 643 Z 4 :=
  J 707 (J 675 s403 (J 691 (U b627 2) (J 699 (J 695 (J 693 s405 (U b631 2)) (U b631 3)) (U b631 4)))) (J 771 (J 739 (J 723 (U b631 5) (J 731 (U b631 6) (J 735 (J 733 (U b631 7) s410) (U b642 2)))) s417) s432)

private theorem s434 : R (pf4 68) 13 15 5 :=
  takeP (pf4 68) 6 4 (addE 1 (liftRange 3 (J 387 (U b411 2) (J 451 s308 (J 515 s348 (J 579 (J 547 s358 s369) (J 643 s391 s433)))))) (addE 2 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 3 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 4 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 5 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 6 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 7 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 8 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 9 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 10 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 11 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (finishP (pf4 68) 12 12 4 (by decide +kernel)))))))))))))

private theorem s435 : R (pf142 1083460) 125743 Z 2 :=
  J 133935 (U b680 1) (J 142127 (U b681 0) (J 150319 (U b681 1) (J 158511 (U b682 0) (J 166703 (U b682 1) (J 174895 (U b683 0) (U b684 0))))))

private theorem s436 : N (pf142 1083460) 153 2 :=
  liftRange 1 (J 92975 (U b678 4) (J 101167 (U b678 5) (J 109359 (U b679 0) (J 117551 (U b679 1) (J 125743 (U b680 0) s435)))))

private theorem s437 : R (pf141 34884) 151 153 3 :=
  takeP (pf141 34884) 75 2 (addE 1 s436 (addE 2 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 3 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (addE 4 (nodeClosed_of_nondeficient (by decide) (by decide +kernel)) (finishP (pf141 34884) 150 5 2 (by decide +kernel))))))

private theorem s438 : R (pf141 34884) 151 407 3 :=
  J 279 (J 215 (J 183 (J 167 (J 159 (J 155 (J 153 s437 (U b684 1)) (U b684 2)) (U b684 3)) (U b684 4)) (U b684 5)) (U b684 6)) (U b684 7)

private theorem s439 : R (pf45 2116) 103 105 4 :=
  takeP (pf45 2116) 51 3 (addE 1 (liftRange 2 (J 151 (U b678 3) (J 663 (J 407 s438 (U b684 8)) (U b684 9)))) (addE 2 (liftRange 2 (U b684 10)) (addE 3 (liftRange 2 (U b684 11)) (addE 4 (liftRange 2 (U b684 12)) (finishP (pf45 2116) 102 5 3 (by decide +kernel))))))

private theorem s440 : R (pf45 2116) 99 Z 4 :=
  J 101 (U b678 1) (J 165 (J 133 (J 117 (J 109 (J 105 (J 103 (U b678 2) s439) (U b684 13)) (U b684 14)) (U b685 0)) (U b685 1)) (U b685 2))

private theorem s441 : R (pf45 2116) 85 Z 4 :=
  J 87 (U b677 6) (J 89 (U b677 7) (J 91 (U b677 8) (J 93 (U b677 9) (J 95 (U b677 10) (J 97 (U b677 11) (J 99 (U b678 0) s440))))))

private theorem s442 : R (pf45 2116) 71 Z 4 :=
  J 73 (U b676 9) (J 75 (U b677 0) (J 77 (U b677 1) (J 79 (U b677 2) (J 81 (U b677 3) (J 83 (U b677 4) (J 85 (U b677 5) s441))))))

private theorem s443 : N (pf45 2116) 19 4 :=
  liftRange 3 (J 61 (U b676 3) (J 63 (U b676 4) (J 65 (U b676 5) (J 67 (U b676 6) (J 69 (U b676 7) (J 71 (U b676 8) s442))))))

private theorem s444 : R (pf4 68) 17 19 5 :=
  takeP (pf4 68) 8 4 (addE 1 (liftRange 3 (U b676 2)) (addE 2 s443 (addE 3 (liftRange 3 (U b685 3)) (addE 4 (liftRange 3 (U b685 4)) (addE 5 (liftRange 3 (U b685 5)) (addE 6 (liftRange 3 (U b685 6)) (addE 7 (liftRange 3 (U b685 7)) (addE 8 (liftRange 3 (U b685 8)) (addE 9 (liftRange 3 (U b685 9)) (addE 10 (liftRange 3 (U b685 10)) (finishP (pf4 68) 16 11 4 (by decide +kernel))))))))))))

private theorem s445 : R (pf4 68) 23 25 5 :=
  takeP (pf4 68) 11 4 (addE 1 (liftRange 3 (U b686 0)) (addE 2 (liftRange 3 (U b687 0)) (addE 3 (liftRange 3 (U b687 1)) (addE 4 (liftRange 3 (U b687 2)) (addE 5 (liftRange 3 (U b687 3)) (addE 6 (liftRange 3 (U b687 4)) (addE 7 (liftRange 3 (U b687 5)) (addE 8 (liftRange 3 (U b687 6)) (finishP (pf4 68) 22 9 4 (by decide +kernel))))))))))

private theorem s446 : R (pf4 68) 29 31 5 :=
  takeP (pf4 68) 14 4 (addE 1 (liftRange 3 (U b688 0)) (addE 2 (liftRange 3 (U b689 0)) (addE 3 (liftRange 3 (U b689 1)) (addE 4 (liftRange 3 (U b689 2)) (addE 5 (liftRange 3 (U b689 3)) (addE 6 (liftRange 3 (U b689 4)) (addE 7 (liftRange 3 (U b689 5)) (finishP (pf4 68) 28 8 4 (by decide +kernel)))))))))

private theorem s447 : R (pf4 68) 19 Z 5 :=
  J 21 (U b685 11) (J 23 (U b685 12) (J 25 s445 (J 27 (U b687 7) (J 29 (U b687 8) (J 31 s446 (J 33 (U b689 6) (U b690 0)))))))

private theorem s448 : R (pf15 4) 5 7 6 :=
  takeP (pf15 4) 2 5 (addE 1 (liftRange 4 (J 9 (U b390 10) s271)) (addE 2 (liftRange 4 (J 13 (U b411 1) (J 15 s434 (J 17 (U b676 1) (J 19 s444 s447))))) (addE 3 (liftRange 4 (U b690 1)) (addE 4 (liftRange 4 (J 15 (U b690 2) (J 17 (U b690 3) (J 19 (U b691 0) (U b692 0))))) (addE 5 (liftRange 4 (U b692 1)) (addE 6 (liftRange 4 (U b693 0)) (addE 7 (liftRange 4 (U b693 1)) (addE 8 (liftRange 4 (U b693 2)) (addE 9 (liftRange 4 (U b693 3)) (addE 10 (liftRange 4 (U b693 4)) (addE 11 (liftRange 4 (U b693 5)) (addE 12 (liftRange 4 (U b693 6)) (addE 13 (liftRange 4 (U b693 7)) (addE 14 (liftRange 4 (U b693 8)) (addE 15 (liftRange 4 (U b693 9)) (addE 16 (liftRange 4 (U b693 10)) (addE 17 (liftRange 4 (U b693 11)) (addE 18 (liftRange 4 (U b693 12)) (addE 19 (liftRange 4 (U b693 13)) (finishP (pf15 4) 4 20 5 (by decide +kernel)))))))))))))))))))))

private theorem s449 : R (pf14 36) 11 13 5 :=
  takeP (pf14 36) 5 4 (addE 1 (liftRange 3 (J 15 (U b392 12) (J 17 (U b392 13) (J 19 (U b392 14) (J 21 (U b694 0) (U b695 0)))))) (addE 2 (liftRange 3 (U b696 0)) (addE 3 (liftRange 3 (U b696 1)) (addE 4 (liftRange 3 (U b696 2)) (addE 5 (liftRange 3 (U b696 3)) (addE 6 (liftRange 3 (U b696 4)) (addE 7 (liftRange 3 (U b696 5)) (addE 8 (liftRange 3 (U b696 6)) (addE 9 (liftRange 3 (U b696 7)) (addE 10 (liftRange 3 (U b696 8)) (addE 11 (liftRange 3 (U b696 9)) (addE 12 (liftRange 3 (U b696 10)) (finishP (pf14 36) 10 13 4 (by decide +kernel))))))))))))))

private theorem s450 : R (pf14 36) 13 15 5 :=
  takeP (pf14 36) 6 4 (addE 1 (liftRange 3 (J 17 (U b696 11) (J 19 (U b697 0) (U b698 0)))) (addE 2 (liftRange 3 (J 17 (U b698 1) (J 19 (U b698 2) (U b699 0)))) (addE 3 (liftRange 3 (U b699 1)) (addE 4 (liftRange 3 (U b700 0)) (addE 5 (liftRange 3 (U b700 1)) (addE 6 (liftRange 3 (U b700 2)) (addE 7 (liftRange 3 (U b700 3)) (addE 8 (liftRange 3 (U b700 4)) (addE 9 (liftRange 3 (U b700 5)) (addE 10 (liftRange 3 (U b700 6)) (addE 11 (liftRange 3 (U b700 7)) (finishP (pf14 36) 12 12 4 (by decide +kernel)))))))))))))

private theorem s451 : R (pf14 68) 11 13 5 :=
  takeP (pf14 68) 5 4 (addE 1 (liftRange 3 (J 19 (U b701 2) (J 21 (U b701 3) (J 23 (U b701 4) (J 25 (U b701 5) (U b702 0)))))) (addE 2 (liftRange 3 (U b702 1)) (addE 3 (liftRange 3 (U b702 2)) (addE 4 (liftRange 3 (U b702 3)) (addE 5 (liftRange 3 (U b702 4)) (addE 6 (liftRange 3 (U b702 5)) (addE 7 (liftRange 3 (U b702 6)) (addE 8 (liftRange 3 (U b702 7)) (addE 9 (liftRange 3 (U b702 8)) (addE 10 (liftRange 3 (U b702 9)) (addE 11 (liftRange 3 (U b702 10)) (addE 12 (liftRange 3 (U b702 11)) (finishP (pf14 68) 10 13 4 (by decide +kernel))))))))))))))

private theorem s452 : R (pf14 68) 13 15 5 :=
  takeP (pf14 68) 6 4 (addE 1 (liftRange 3 (J 17 (U b702 12) (J 19 (U b703 0) (U b703 1)))) (addE 2 (liftRange 3 (U b704 0)) (addE 3 (liftRange 3 (U b704 1)) (addE 4 (liftRange 3 (U b704 2)) (addE 5 (liftRange 3 (U b704 3)) (addE 6 (liftRange 3 (U b704 4)) (addE 7 (liftRange 3 (U b704 5)) (addE 8 (liftRange 3 (U b704 6)) (addE 9 (liftRange 3 (U b704 7)) (addE 10 (liftRange 3 (U b704 8)) (addE 11 (liftRange 3 (U b704 9)) (finishP (pf14 68) 12 12 4 (by decide +kernel)))))))))))))

private theorem s453 : R (pf14 100) 13 15 5 :=
  takeP (pf14 100) 6 4 (addE 1 (liftRange 3 (U b706 1)) (addE 2 (liftRange 3 (U b707 0)) (addE 3 (liftRange 3 (U b707 1)) (addE 4 (liftRange 3 (U b707 2)) (addE 5 (liftRange 3 (U b707 3)) (addE 6 (liftRange 3 (U b707 4)) (addE 7 (liftRange 3 (U b707 5)) (addE 8 (liftRange 3 (U b707 6)) (addE 9 (liftRange 3 (U b707 7)) (addE 10 (liftRange 3 (U b707 8)) (finishP (pf14 100) 12 11 4 (by decide +kernel))))))))))))

private theorem s454 : R (pf14 100) 17 19 5 :=
  takeP (pf14 100) 8 4 (addE 1 (liftRange 3 (U b708 0)) (addE 2 (liftRange 3 (U b708 1)) (addE 3 (liftRange 3 (U b708 2)) (addE 4 (liftRange 3 (U b708 3)) (addE 5 (liftRange 3 (U b708 4)) (addE 6 (liftRange 3 (U b708 5)) (addE 7 (liftRange 3 (U b708 6)) (addE 8 (liftRange 3 (U b708 7)) (addE 9 (liftRange 3 (U b708 8)) (finishP (pf14 100) 16 10 4 (by decide +kernel)))))))))))

private theorem s455 : R (pf14 132) 13 15 5 :=
  takeP (pf14 132) 6 4 (addE 1 (liftRange 3 (U b708 12)) (addE 2 (liftRange 3 (U b709 0)) (addE 3 (liftRange 3 (U b709 1)) (addE 4 (liftRange 3 (U b709 2)) (addE 5 (liftRange 3 (U b709 3)) (addE 6 (liftRange 3 (U b709 4)) (addE 7 (liftRange 3 (U b709 5)) (addE 8 (liftRange 3 (U b709 6)) (addE 9 (liftRange 3 (U b709 7)) (finishP (pf14 132) 12 10 4 (by decide +kernel)))))))))))

private theorem s456 : R (pf15 4) 7 9 6 :=
  takeP (pf15 4) 3 5 (addE 1 (liftRange 4 (J 11 (U b392 11) (J 13 s449 (J 15 s450 (J 17 (U b700 8) (J 19 (U b700 9) (U b701 0))))))) (addE 2 (liftRange 4 (J 11 (U b701 1) (J 13 s451 (J 15 s452 (J 17 (U b704 10) (J 19 (U b705 0) (U b705 1))))))) (addE 3 (liftRange 4 (J 11 (U b705 2) (J 13 (U b706 0) (J 15 s453 (J 17 (U b707 9) (J 19 s454 (U b708 9))))))) (addE 4 (liftRange 4 (J 11 (U b708 10) (J 13 (U b708 11) (J 15 s455 (J 17 (U b709 8) (J 19 (U b710 0) (U b710 1))))))) (addE 5 (liftRange 4 (U b711 0)) (addE 6 (liftRange 4 (U b712 0)) (addE 7 (liftRange 4 (U b712 1)) (addE 8 (liftRange 4 (U b712 2)) (addE 9 (liftRange 4 (U b712 3)) (addE 10 (liftRange 4 (U b712 4)) (addE 11 (liftRange 4 (U b712 5)) (addE 12 (liftRange 4 (U b712 6)) (addE 13 (liftRange 4 (U b712 7)) (addE 14 (liftRange 4 (U b712 8)) (addE 15 (liftRange 4 (U b712 9)) (addE 16 (liftRange 4 (U b712 10)) (finishP (pf15 4) 6 17 5 (by decide +kernel))))))))))))))))))

private theorem s457 : R (pf15 4) 9 13 6 :=
  (U b713 0)

private theorem s458 : R (pf15 4) 13 17 6 :=
  (U b713 1)

private theorem s459 : R (pf15 4) 17 Z 6 :=
  (U b713 2)

private theorem s460 : R (pf15 31) 5 7 6 :=
  (U b713 3)

private theorem s461 : R (pf15 31) 7 9 6 :=
  (U b713 4)

private theorem s462 : R (pf15 31) 9 13 6 :=
  (U b713 5)

private theorem s463 : R (pf15 31) 13 17 6 :=
  (U b713 6)

private theorem s464 : R (pf15 31) 17 Z 6 :=
  (U b713 7)

private theorem s465 : R (pf15 30) 5 7 6 :=
  (U b713 8)

private theorem s466 : R (pf15 30) 7 9 6 :=
  (U b713 9)

private theorem s467 : R (pf15 30) 9 13 6 :=
  (U b713 10)

private theorem s468 : R (pf15 30) 13 17 6 :=
  (U b713 11)

private theorem s469 : R (pf15 30) 17 Z 6 :=
  (U b713 12)

private theorem s470 : R (pf15 29) 5 7 6 :=
  (U b713 13)

private theorem s471 : R (pf15 29) 7 9 6 :=
  (U b713 14)

private theorem s472 : R (pf15 29) 9 13 6 :=
  (U b713 15)

private theorem s473 : R (pf15 29) 13 17 6 :=
  (U b713 16)

private theorem s474 : R (pf15 29) 17 Z 6 :=
  (U b713 17)

private theorem s475 : R (pf15 28) 5 7 6 :=
  (U b713 18)

private theorem s476 : R (pf15 28) 7 9 6 :=
  (U b713 19)

private theorem s477 : R (pf15 28) 9 13 6 :=
  (U b713 20)

private theorem s478 : R (pf15 28) 13 17 6 :=
  (U b713 21)

private theorem s479 : R (pf15 28) 17 Z 6 :=
  (U b713 22)

private theorem s480 : R (pf15 27) 5 7 6 :=
  (U b713 23)

private theorem s481 : R (pf15 27) 7 9 6 :=
  (U b713 24)

private theorem s482 : R (pf15 27) 9 13 6 :=
  (U b713 25)

private theorem s483 : R (pf15 27) 13 17 6 :=
  (U b713 26)

private theorem s484 : R (pf15 27) 17 Z 6 :=
  (U b713 27)

private theorem s485 : R (pf15 26) 5 7 6 :=
  (U b713 28)

private theorem s486 : R (pf15 26) 7 9 6 :=
  (U b713 29)

private theorem s487 : R (pf15 26) 9 13 6 :=
  (U b713 30)

private theorem s488 : R (pf15 26) 13 17 6 :=
  (U b713 31)

private theorem s489 : R (pf15 26) 17 Z 6 :=
  (U b713 32)

private theorem s490 : R (pf15 25) 5 7 6 :=
  (U b713 33)

private theorem s491 : R (pf15 25) 7 9 6 :=
  (U b713 34)

private theorem s492 : R (pf15 25) 9 13 6 :=
  (U b713 35)

private theorem s493 : R (pf15 25) 13 17 6 :=
  (U b713 36)

private theorem s494 : R (pf15 25) 17 Z 6 :=
  (U b713 37)

private theorem s495 : R (pf15 24) 5 7 6 :=
  (U b713 38)

private theorem s496 : R (pf15 24) 7 9 6 :=
  (U b713 39)

private theorem s497 : R (pf15 24) 9 13 6 :=
  (U b714 0)

private theorem s498 : R (pf15 24) 13 17 6 :=
  (U b714 1)

private theorem s499 : R (pf15 24) 17 Z 6 :=
  (U b714 2)

private theorem s500 : R (pf15 23) 5 7 6 :=
  (U b714 3)

private theorem s501 : R (pf15 23) 7 9 6 :=
  (U b714 4)

private theorem s502 : R (pf15 23) 9 13 6 :=
  (U b714 5)

private theorem s503 : R (pf15 23) 13 17 6 :=
  (U b714 6)

private theorem s504 : R (pf15 23) 17 Z 6 :=
  (U b714 7)

private theorem s505 : R (pf15 22) 5 7 6 :=
  (U b714 8)

private theorem s506 : R (pf15 22) 7 9 6 :=
  (U b714 9)

private theorem s507 : R (pf15 22) 9 13 6 :=
  (U b714 10)

private theorem s508 : R (pf15 22) 13 17 6 :=
  (U b714 11)

private theorem s509 : R (pf15 22) 17 Z 6 :=
  (U b714 12)

private theorem s510 : R (pf15 21) 5 7 6 :=
  (U b714 13)

private theorem s511 : R (pf15 21) 7 9 6 :=
  (U b714 14)

private theorem s512 : R (pf15 21) 9 13 6 :=
  (U b714 15)

private theorem s513 : R (pf15 21) 13 17 6 :=
  (U b714 16)

private theorem s514 : R (pf15 21) 17 Z 6 :=
  (U b714 17)

private theorem s515 : R (pf15 20) 5 7 6 :=
  (U b714 18)

private theorem s516 : R (pf15 20) 7 9 6 :=
  (U b714 19)

private theorem s517 : R (pf15 20) 9 13 6 :=
  (U b714 20)

private theorem s518 : R (pf15 20) 13 17 6 :=
  (U b714 21)

private theorem s519 : R (pf15 20) 17 Z 6 :=
  (U b714 22)

private theorem s520 : R (pf15 19) 5 7 6 :=
  (U b714 23)

private theorem s521 : R (pf15 19) 7 9 6 :=
  (U b714 24)

private theorem s522 : R (pf15 19) 9 13 6 :=
  (U b714 25)

private theorem s523 : R (pf15 19) 13 17 6 :=
  (U b714 26)

private theorem s524 : R (pf15 19) 17 Z 6 :=
  (U b714 27)

private theorem s525 : R (pf15 18) 5 7 6 :=
  (U b714 28)

private theorem s526 : R (pf15 18) 7 9 6 :=
  (U b714 29)

private theorem s527 : R (pf15 18) 9 13 6 :=
  (U b714 30)

private theorem s528 : R (pf15 18) 13 17 6 :=
  (U b714 31)

private theorem s529 : R (pf15 18) 17 Z 6 :=
  (U b714 32)

private theorem s530 : R (pf15 17) 5 7 6 :=
  (U b714 33)

private theorem s531 : R (pf15 17) 7 9 6 :=
  (U b714 34)

private theorem s532 : R (pf15 17) 9 13 6 :=
  (U b714 35)

private theorem s533 : R (pf15 17) 13 17 6 :=
  (U b714 36)

private theorem s534 : R (pf15 17) 17 Z 6 :=
  (U b714 37)

private theorem s535 : R (pf15 16) 5 7 6 :=
  (U b714 38)

private theorem s536 : R (pf15 16) 7 9 6 :=
  (U b714 39)

private theorem s537 : R (pf15 16) 9 13 6 :=
  (U b715 0)

private theorem s538 : R (pf15 16) 13 17 6 :=
  (U b715 1)

private theorem s539 : R (pf15 16) 17 Z 6 :=
  (U b715 2)

private theorem s540 : R (pf15 15) 5 7 6 :=
  (U b715 3)

private theorem s541 : R (pf15 15) 7 9 6 :=
  (U b715 4)

private theorem s542 : R (pf15 15) 9 13 6 :=
  (U b715 5)

private theorem s543 : R (pf15 15) 13 17 6 :=
  (U b715 6)

private theorem s544 : R (pf15 15) 17 Z 6 :=
  (U b715 7)

private theorem s545 : R (pf15 14) 5 7 6 :=
  (U b715 8)

private theorem s546 : R (pf15 14) 7 9 6 :=
  (U b715 9)

private theorem s547 : R (pf15 14) 9 13 6 :=
  (U b715 10)

private theorem s548 : R (pf15 14) 13 17 6 :=
  (U b715 11)

private theorem s549 : R (pf15 14) 17 Z 6 :=
  (U b715 12)

private theorem s550 : R (pf15 13) 5 7 6 :=
  (U b715 13)

private theorem s551 : R (pf15 13) 7 9 6 :=
  (U b715 14)

private theorem s552 : R (pf15 13) 9 13 6 :=
  (U b715 15)

private theorem s553 : R (pf15 13) 13 17 6 :=
  (U b715 16)

private theorem s554 : R (pf15 13) 17 Z 6 :=
  (U b715 17)

private theorem s555 : R (pf15 12) 5 7 6 :=
  (U b715 18)

private theorem s556 : R (pf15 12) 7 9 6 :=
  (U b716 0)

private theorem s557 : R (pf15 12) 9 13 6 :=
  (U b716 1)

private theorem s558 : R (pf15 12) 13 17 6 :=
  (U b716 2)

private theorem s559 : R (pf15 12) 17 Z 6 :=
  (U b716 3)

private theorem s560 : R (pf15 11) 5 7 6 :=
  (U b716 4)

private theorem s561 : R (pf15 11) 7 9 6 :=
  (U b717 0)

private theorem s562 : R (pf15 11) 9 13 6 :=
  (U b717 1)

private theorem s563 : R (pf15 11) 13 17 6 :=
  (U b717 2)

private theorem s564 : R (pf15 11) 17 Z 6 :=
  (U b717 3)

private theorem s565 : R (pf15 10) 5 7 6 :=
  (U b717 4)

private theorem s566 : R (pf15 10) 7 9 6 :=
  takeP (pf15 10) 3 5 (addE 1 (liftRange 4 (U b718 0)) (addE 2 (liftRange 4 (U b719 0)) (addE 3 (liftRange 4 (U b720 0)) (addE 4 (liftRange 4 (U b720 1)) (addE 5 (liftRange 4 (U b720 2)) (addE 6 (liftRange 4 (U b720 3)) (addE 7 (liftRange 4 (U b720 4)) (addE 8 (liftRange 4 (U b720 5)) (addE 9 (liftRange 4 (U b720 6)) (addE 10 (liftRange 4 (U b720 7)) (addE 11 (liftRange 4 (U b720 8)) (addE 12 (liftRange 4 (U b720 9)) (finishP (pf15 10) 6 13 5 (by decide +kernel))))))))))))))

private theorem s567 : R (pf15 10) 9 13 6 :=
  (U b720 10)

private theorem s568 : R (pf15 10) 13 17 6 :=
  (U b720 11)

private theorem s569 : R (pf15 10) 17 Z 6 :=
  (U b720 12)

private theorem s570 : R (pf15 9) 5 7 6 :=
  (U b721 0)

private theorem s571 : R (pf15 9) 7 9 6 :=
  takeP (pf15 9) 3 5 (addE 1 (liftRange 4 (U b721 1)) (addE 2 (liftRange 4 (U b722 0)) (addE 3 (liftRange 4 (U b723 0)) (addE 4 (liftRange 4 (U b723 1)) (addE 5 (liftRange 4 (U b724 0)) (addE 6 (liftRange 4 (U b724 1)) (addE 7 (liftRange 4 (U b724 2)) (addE 8 (liftRange 4 (U b724 3)) (addE 9 (liftRange 4 (U b724 4)) (addE 10 (liftRange 4 (U b724 5)) (addE 11 (liftRange 4 (U b724 6)) (addE 12 (liftRange 4 (U b724 7)) (addE 13 (liftRange 4 (U b724 8)) (finishP (pf15 9) 6 14 5 (by decide +kernel)))))))))))))))

private theorem s572 : R (pf15 9) 9 13 6 :=
  (U b724 9)

private theorem s573 : R (pf15 9) 13 17 6 :=
  (U b724 10)

private theorem s574 : R (pf15 9) 17 Z 6 :=
  (U b724 11)

private theorem s575 : R (pf15 8) 5 7 6 :=
  (U b724 12)

private theorem s576 : R (pf14 72) 11 13 5 :=
  takeP (pf14 72) 5 4 (addE 1 (liftRange 3 (U b726 2)) (addE 2 (liftRange 3 (U b726 3)) (addE 3 (liftRange 3 (U b726 4)) (addE 4 (liftRange 3 (U b726 5)) (addE 5 (liftRange 3 (U b726 6)) (addE 6 (liftRange 3 (U b726 7)) (addE 7 (liftRange 3 (U b726 8)) (addE 8 (liftRange 3 (U b726 9)) (addE 9 (liftRange 3 (U b726 10)) (addE 10 (liftRange 3 (U b726 11)) (finishP (pf14 72) 10 11 4 (by decide +kernel))))))))))))

private theorem s577 : R (pf14 104) 11 13 5 :=
  takeP (pf14 104) 5 4 (addE 1 (liftRange 3 (U b726 14)) (addE 2 (liftRange 3 (U b726 15)) (addE 3 (liftRange 3 (U b726 16)) (addE 4 (liftRange 3 (U b726 17)) (addE 5 (liftRange 3 (U b726 18)) (addE 6 (liftRange 3 (U b726 19)) (addE 7 (liftRange 3 (U b726 20)) (addE 8 (liftRange 3 (U b726 21)) (addE 9 (liftRange 3 (U b726 22)) (finishP (pf14 104) 10 10 4 (by decide +kernel)))))))))))

private theorem s578 : R (pf15 8) 7 9 6 :=
  takeP (pf15 8) 3 5 (addE 1 (liftRange 4 (J 11 (U b724 13) (J 13 (U b725 0) (U b726 0)))) (addE 2 (liftRange 4 (J 11 (U b726 1) (J 13 s576 (U b726 12)))) (addE 3 (liftRange 4 (J 11 (U b726 13) (J 13 s577 (U b727 0)))) (addE 4 (liftRange 4 (U b727 1)) (addE 5 (liftRange 4 (U b727 2)) (addE 6 (liftRange 4 (U b727 3)) (addE 7 (liftRange 4 (U b727 4)) (addE 8 (liftRange 4 (U b727 5)) (addE 9 (liftRange 4 (U b727 6)) (addE 10 (liftRange 4 (U b727 7)) (addE 11 (liftRange 4 (U b727 8)) (addE 12 (liftRange 4 (U b727 9)) (addE 13 (liftRange 4 (U b727 10)) (finishP (pf15 8) 6 14 5 (by decide +kernel)))))))))))))))

private theorem s579 : R (pf15 8) 9 13 6 :=
  (U b728 0)

private theorem s580 : R (pf15 8) 13 17 6 :=
  (U b728 1)

private theorem s581 : R (pf15 8) 17 Z 6 :=
  (U b728 2)

private theorem s582 : R (pf15 7) 5 7 6 :=
  (U b728 3)

private theorem s583 : R (pf14 39) 11 13 5 :=
  takeP (pf14 39) 5 4 (addE 1 (liftRange 3 (J 15 (U b728 5) (J 17 (U b728 6) (J 19 (U b729 0) (U b730 0))))) (addE 2 (liftRange 3 (U b730 1)) (addE 3 (liftRange 3 (U b730 2)) (addE 4 (liftRange 3 (U b730 3)) (addE 5 (liftRange 3 (U b730 4)) (addE 6 (liftRange 3 (U b730 5)) (addE 7 (liftRange 3 (U b730 6)) (addE 8 (liftRange 3 (U b730 7)) (addE 9 (liftRange 3 (U b730 8)) (addE 10 (liftRange 3 (U b730 9)) (addE 11 (liftRange 3 (U b730 10)) (finishP (pf14 39) 10 12 4 (by decide +kernel)))))))))))))

private theorem s584 : R (pf14 39) 13 15 5 :=
  takeP (pf14 39) 6 4 (addE 1 (liftRange 3 (U b731 0)) (addE 2 (liftRange 3 (U b731 1)) (addE 3 (liftRange 3 (U b731 2)) (addE 4 (liftRange 3 (U b731 3)) (addE 5 (liftRange 3 (U b731 4)) (addE 6 (liftRange 3 (U b731 5)) (addE 7 (liftRange 3 (U b731 6)) (addE 8 (liftRange 3 (U b731 7)) (addE 9 (liftRange 3 (U b731 8)) (addE 10 (liftRange 3 (U b731 9)) (finishP (pf14 39) 12 11 4 (by decide +kernel))))))))))))

private theorem s585 : R (pf14 71) 11 13 5 :=
  takeP (pf14 71) 5 4 (addE 1 (liftRange 3 (U b732 3)) (addE 2 (liftRange 3 (U b732 4)) (addE 3 (liftRange 3 (U b732 5)) (addE 4 (liftRange 3 (U b732 6)) (addE 5 (liftRange 3 (U b732 7)) (addE 6 (liftRange 3 (U b732 8)) (addE 7 (liftRange 3 (U b732 9)) (addE 8 (liftRange 3 (U b732 10)) (addE 9 (liftRange 3 (U b732 11)) (addE 10 (liftRange 3 (U b732 12)) (finishP (pf14 71) 10 11 4 (by decide +kernel))))))))))))

private theorem s586 : R (pf14 71) 13 15 5 :=
  takeP (pf14 71) 6 4 (addE 1 (liftRange 3 (U b732 13)) (addE 2 (liftRange 3 (U b733 0)) (addE 3 (liftRange 3 (U b733 1)) (addE 4 (liftRange 3 (U b733 2)) (addE 5 (liftRange 3 (U b733 3)) (addE 6 (liftRange 3 (U b733 4)) (addE 7 (liftRange 3 (U b733 5)) (addE 8 (liftRange 3 (U b733 6)) (addE 9 (liftRange 3 (U b733 7)) (finishP (pf14 71) 12 10 4 (by decide +kernel)))))))))))

private theorem s587 : R (pf14 103) 11 13 5 :=
  takeP (pf14 103) 5 4 (addE 1 (liftRange 3 (U b733 10)) (addE 2 (liftRange 3 (U b733 11)) (addE 3 (liftRange 3 (U b733 12)) (addE 4 (liftRange 3 (U b733 13)) (addE 5 (liftRange 3 (U b733 14)) (addE 6 (liftRange 3 (U b733 15)) (addE 7 (liftRange 3 (U b733 16)) (addE 8 (liftRange 3 (U b733 17)) (addE 9 (liftRange 3 (U b733 18)) (finishP (pf14 103) 10 10 4 (by decide +kernel)))))))))))

private theorem s588 : R (pf14 103) 13 15 5 :=
  takeP (pf14 103) 6 4 (addE 1 (liftRange 3 (U b733 19)) (addE 2 (liftRange 3 (U b733 20)) (addE 3 (liftRange 3 (U b733 21)) (addE 4 (liftRange 3 (U b733 22)) (addE 5 (liftRange 3 (U b733 23)) (addE 6 (liftRange 3 (U b733 24)) (addE 7 (liftRange 3 (U b733 25)) (addE 8 (liftRange 3 (U b733 26)) (addE 9 (liftRange 3 (U b733 27)) (finishP (pf14 103) 12 10 4 (by decide +kernel)))))))))))

private theorem s589 : R (pf15 7) 7 9 6 :=
  takeP (pf15 7) 3 5 (addE 1 (liftRange 4 (J 11 (U b728 4) (J 13 s583 (J 15 s584 (J 17 (U b731 10) (J 19 (U b732 0) (U b732 1))))))) (addE 2 (liftRange 4 (J 11 (U b732 2) (J 13 s585 (J 15 s586 (U b733 8))))) (addE 3 (liftRange 4 (J 11 (U b733 9) (J 13 s587 (J 15 s588 (U b734 0))))) (addE 4 (liftRange 4 (J 11 (U b734 1) (J 13 (U b735 0) (J 15 (U b736 0) (U b737 0))))) (addE 5 (liftRange 4 (U b737 1)) (addE 6 (liftRange 4 (U b737 2)) (addE 7 (liftRange 4 (U b737 3)) (addE 8 (liftRange 4 (U b737 4)) (addE 9 (liftRange 4 (U b737 5)) (addE 10 (liftRange 4 (U b737 6)) (addE 11 (liftRange 4 (U b737 7)) (addE 12 (liftRange 4 (U b737 8)) (addE 13 (liftRange 4 (U b737 9)) (addE 14 (liftRange 4 (U b737 10)) (finishP (pf15 7) 6 15 5 (by decide +kernel))))))))))))))))

private theorem s590 : R (pf15 7) 9 13 6 :=
  (U b738 0)

private theorem s591 : R (pf15 7) 13 17 6 :=
  (U b738 1)

private theorem s592 : R (pf15 7) 17 Z 6 :=
  (U b738 2)

private theorem s593 : R (pf4 38) 17 19 5 :=
  takeP (pf4 38) 8 4 (addE 1 (liftRange 3 (U b739 0)) (addE 2 (liftRange 3 (U b739 1)) (addE 3 (liftRange 3 (U b739 2)) (addE 4 (liftRange 3 (U b739 3)) (addE 5 (liftRange 3 (U b739 4)) (addE 6 (liftRange 3 (U b739 5)) (addE 7 (liftRange 3 (U b739 6)) (addE 8 (liftRange 3 (U b739 7)) (addE 9 (liftRange 3 (U b739 8)) (finishP (pf4 38) 16 10 4 (by decide +kernel)))))))))))

private theorem s594 : R (pf4 38) 7 Z 5 :=
  J 9 (U b738 3) (J 11 (U b738 4) (J 13 (U b738 5) (J 15 (U b738 6) (J 17 (U b738 7) (J 19 s593 (J 21 (U b740 0) (U b741 0)))))))

private theorem s595 : R (pf15 6) 5 7 6 :=
  takeP (pf15 6) 2 5 (addE 1 (liftRange 4 s594) (addE 2 (liftRange 4 (J 15 (U b741 1) (J 17 (U b741 2) (J 19 (U b741 3) (U b742 0))))) (addE 3 (liftRange 4 (U b742 1)) (addE 4 (liftRange 4 (U b743 0)) (addE 5 (liftRange 4 (U b743 1)) (addE 6 (liftRange 4 (U b743 2)) (addE 7 (liftRange 4 (U b743 3)) (addE 8 (liftRange 4 (U b743 4)) (addE 9 (liftRange 4 (U b743 5)) (addE 10 (liftRange 4 (U b743 6)) (addE 11 (liftRange 4 (U b743 7)) (addE 12 (liftRange 4 (U b743 8)) (addE 13 (liftRange 4 (U b743 9)) (addE 14 (liftRange 4 (U b743 10)) (addE 15 (liftRange 4 (U b743 11)) (addE 16 (liftRange 4 (U b743 12)) (addE 17 (liftRange 4 (U b743 13)) (addE 18 (liftRange 4 (U b743 14)) (finishP (pf15 6) 4 19 5 (by decide +kernel))))))))))))))))))))

private theorem s596 : R (pf14 38) 11 13 5 :=
  takeP (pf14 38) 5 4 (addE 1 (liftRange 3 (J 15 (U b743 16) (J 17 (U b743 17) (J 19 (U b744 0) (J 21 (U b745 0) (U b746 0)))))) (addE 2 (liftRange 3 (U b746 1)) (addE 3 (liftRange 3 (U b746 2)) (addE 4 (liftRange 3 (U b746 3)) (addE 5 (liftRange 3 (U b746 4)) (addE 6 (liftRange 3 (U b746 5)) (addE 7 (liftRange 3 (U b746 6)) (addE 8 (liftRange 3 (U b746 7)) (addE 9 (liftRange 3 (U b746 8)) (addE 10 (liftRange 3 (U b746 9)) (addE 11 (liftRange 3 (U b746 10)) (finishP (pf14 38) 10 12 4 (by decide +kernel)))))))))))))

private theorem s597 : R (pf14 38) 13 15 5 :=
  takeP (pf14 38) 6 4 (addE 1 (liftRange 3 (U b747 0)) (addE 2 (liftRange 3 (U b748 0)) (addE 3 (liftRange 3 (U b748 1)) (addE 4 (liftRange 3 (U b748 2)) (addE 5 (liftRange 3 (U b748 3)) (addE 6 (liftRange 3 (U b748 4)) (addE 7 (liftRange 3 (U b748 5)) (addE 8 (liftRange 3 (U b748 6)) (addE 9 (liftRange 3 (U b748 7)) (addE 10 (liftRange 3 (U b748 8)) (addE 11 (liftRange 3 (U b748 9)) (finishP (pf14 38) 12 12 4 (by decide +kernel)))))))))))))

private theorem s598 : R (pf14 38) 17 19 5 :=
  takeP (pf14 38) 8 4 (addE 1 (liftRange 3 (U b748 11)) (addE 2 (liftRange 3 (U b749 0)) (addE 3 (liftRange 3 (U b749 1)) (addE 4 (liftRange 3 (U b749 2)) (addE 5 (liftRange 3 (U b749 3)) (addE 6 (liftRange 3 (U b749 4)) (addE 7 (liftRange 3 (U b749 5)) (addE 8 (liftRange 3 (U b749 6)) (addE 9 (liftRange 3 (U b749 7)) (finishP (pf14 38) 16 10 4 (by decide +kernel)))))))))))

private theorem s599 : R (pf14 70) 11 13 5 :=
  takeP (pf14 70) 5 4 (addE 1 (liftRange 3 (U b749 10)) (addE 2 (liftRange 3 (U b749 11)) (addE 3 (liftRange 3 (U b749 12)) (addE 4 (liftRange 3 (U b749 13)) (addE 5 (liftRange 3 (U b749 14)) (addE 6 (liftRange 3 (U b749 15)) (addE 7 (liftRange 3 (U b749 16)) (addE 8 (liftRange 3 (U b749 17)) (addE 9 (liftRange 3 (U b749 18)) (addE 10 (liftRange 3 (U b749 19)) (addE 11 (liftRange 3 (U b749 20)) (finishP (pf14 70) 10 12 4 (by decide +kernel)))))))))))))

private theorem s600 : R (pf14 70) 13 15 5 :=
  takeP (pf14 70) 6 4 (addE 1 (liftRange 3 (U b749 21)) (addE 2 (liftRange 3 (U b749 22)) (addE 3 (liftRange 3 (U b749 23)) (addE 4 (liftRange 3 (U b749 24)) (addE 5 (liftRange 3 (U b749 25)) (addE 6 (liftRange 3 (U b749 26)) (addE 7 (liftRange 3 (U b749 27)) (addE 8 (liftRange 3 (U b749 28)) (addE 9 (liftRange 3 (U b749 29)) (addE 10 (liftRange 3 (U b749 30)) (finishP (pf14 70) 12 11 4 (by decide +kernel))))))))))))

private theorem s601 : R (pf14 70) 17 19 5 :=
  takeP (pf14 70) 8 4 (addE 1 (liftRange 3 (U b750 0)) (addE 2 (liftRange 3 (U b750 1)) (addE 3 (liftRange 3 (U b750 2)) (addE 4 (liftRange 3 (U b750 3)) (addE 5 (liftRange 3 (U b750 4)) (addE 6 (liftRange 3 (U b750 5)) (addE 7 (liftRange 3 (U b750 6)) (addE 8 (liftRange 3 (U b750 7)) (addE 9 (liftRange 3 (U b750 8)) (finishP (pf14 70) 16 10 4 (by decide +kernel)))))))))))

private theorem s602 : R (pf14 102) 11 13 5 :=
  takeP (pf14 102) 5 4 (addE 1 (liftRange 3 (U b750 11)) (addE 2 (liftRange 3 (U b750 12)) (addE 3 (liftRange 3 (U b750 13)) (addE 4 (liftRange 3 (U b750 14)) (addE 5 (liftRange 3 (U b750 15)) (addE 6 (liftRange 3 (U b750 16)) (addE 7 (liftRange 3 (U b750 17)) (addE 8 (liftRange 3 (U b750 18)) (addE 9 (liftRange 3 (U b750 19)) (addE 10 (liftRange 3 (U b750 20)) (finishP (pf14 102) 10 11 4 (by decide +kernel))))))))))))

private theorem s603 : R (pf14 102) 13 15 5 :=
  takeP (pf14 102) 6 4 (addE 1 (liftRange 3 (U b750 21)) (addE 2 (liftRange 3 (U b751 0)) (addE 3 (liftRange 3 (U b751 1)) (addE 4 (liftRange 3 (U b751 2)) (addE 5 (liftRange 3 (U b751 3)) (addE 6 (liftRange 3 (U b751 4)) (addE 7 (liftRange 3 (U b751 5)) (addE 8 (liftRange 3 (U b751 6)) (addE 9 (liftRange 3 (U b751 7)) (finishP (pf14 102) 12 10 4 (by decide +kernel)))))))))))

private theorem s604 : R (pf14 134) 11 13 5 :=
  takeP (pf14 134) 5 4 (addE 1 (liftRange 3 (U b753 2)) (addE 2 (liftRange 3 (U b753 3)) (addE 3 (liftRange 3 (U b753 4)) (addE 4 (liftRange 3 (U b753 5)) (addE 5 (liftRange 3 (U b753 6)) (addE 6 (liftRange 3 (U b753 7)) (addE 7 (liftRange 3 (U b753 8)) (addE 8 (liftRange 3 (U b753 9)) (addE 9 (liftRange 3 (U b753 10)) (finishP (pf14 134) 10 10 4 (by decide +kernel)))))))))))

private theorem s605 : R (pf14 134) 13 15 5 :=
  takeP (pf14 134) 6 4 (addE 1 (liftRange 3 (U b753 11)) (addE 2 (liftRange 3 (U b753 12)) (addE 3 (liftRange 3 (U b753 13)) (addE 4 (liftRange 3 (U b753 14)) (addE 5 (liftRange 3 (U b753 15)) (addE 6 (liftRange 3 (U b753 16)) (addE 7 (liftRange 3 (U b753 17)) (addE 8 (liftRange 3 (U b753 18)) (finishP (pf14 134) 12 9 4 (by decide +kernel))))))))))

private theorem s606 : R (pf15 6) 7 9 6 :=
  takeP (pf15 6) 3 5 (addE 1 (liftRange 4 (J 11 (U b743 15) (J 13 s596 (J 15 s597 (J 17 (U b748 10) (J 19 s598 (U b749 8))))))) (addE 2 (liftRange 4 (J 11 (U b749 9) (J 13 s599 (J 15 s600 (J 17 (U b749 31) (J 19 s601 (U b750 9))))))) (addE 3 (liftRange 4 (J 11 (U b750 10) (J 13 s602 (J 15 s603 (J 17 (U b751 8) (J 19 (U b752 0) (U b753 0))))))) (addE 4 (liftRange 4 (J 11 (U b753 1) (J 13 s604 (J 15 s605 (U b754 0))))) (addE 5 (liftRange 4 (U b754 1)) (addE 6 (liftRange 4 (U b754 2)) (addE 7 (liftRange 4 (U b755 0)) (addE 8 (liftRange 4 (U b755 1)) (addE 9 (liftRange 4 (U b755 2)) (addE 10 (liftRange 4 (U b755 3)) (addE 11 (liftRange 4 (U b755 4)) (addE 12 (liftRange 4 (U b755 5)) (addE 13 (liftRange 4 (U b755 6)) (addE 14 (liftRange 4 (U b755 7)) (finishP (pf15 6) 6 15 5 (by decide +kernel))))))))))))))))

private theorem s607 : R (pf15 6) 9 13 6 :=
  (U b755 8)

private theorem s608 : R (pf15 6) 13 17 6 :=
  (U b755 9)

private theorem s609 : R (pf15 6) 17 Z 6 :=
  (U b755 10)

private theorem s610 : R (pf12 1061) 47 Z 4 :=
  J 49 (U b757 0) (J 51 (U b757 1) (J 53 (U b757 2) (J 55 (U b757 3) (J 57 (U b757 4) (J 59 (U b757 5) (J 61 (U b757 6) (U b758 0)))))))

private theorem s611 : R (pf12 1061) 33 Z 4 :=
  J 35 (U b756 3) (J 37 (U b756 4) (J 39 (U b756 5) (J 41 (U b756 6) (J 43 (U b756 7) (J 45 (U b756 8) (J 47 (U b756 9) s610))))))

private theorem s612 : R (pf4 37) 13 15 5 :=
  takeP (pf4 37) 6 4 (addE 1 (liftRange 3 (J 31 (U b756 1) (J 33 (U b756 2) s611))) (addE 2 (liftRange 3 (U b758 1)) (addE 3 (liftRange 3 (U b758 2)) (addE 4 (liftRange 3 (U b758 3)) (addE 5 (liftRange 3 (U b758 4)) (addE 6 (liftRange 3 (U b758 5)) (addE 7 (liftRange 3 (U b758 6)) (addE 8 (liftRange 3 (U b758 7)) (addE 9 (liftRange 3 (U b758 8)) (addE 10 (liftRange 3 (U b758 9)) (addE 11 (liftRange 3 (U b758 10)) (finishP (pf4 37) 12 12 4 (by decide +kernel)))))))))))))

private theorem s613 : R (pf45 1061) 19 Z 4 :=
  J 21 (U b758 12) (J 23 (U b758 13) (J 25 (U b759 0) (J 27 (U b759 1) (J 29 (U b759 2) (J 31 (U b759 3) (U b760 0))))))

private theorem s614 : R (pf4 37) 17 19 5 :=
  takeP (pf4 37) 8 4 (addE 1 (liftRange 3 s613) (addE 2 (liftRange 3 (U b760 1)) (addE 3 (liftRange 3 (U b760 2)) (addE 4 (liftRange 3 (U b760 3)) (addE 5 (liftRange 3 (U b760 4)) (addE 6 (liftRange 3 (U b760 5)) (addE 7 (liftRange 3 (U b760 6)) (addE 8 (liftRange 3 (U b760 7)) (addE 9 (liftRange 3 (U b760 8)) (addE 10 (liftRange 3 (U b760 9)) (finishP (pf4 37) 16 11 4 (by decide +kernel))))))))))))

private theorem s615 : R (pf4 37) 19 21 5 :=
  takeP (pf4 37) 9 4 (addE 1 (liftRange 3 (J 23 (U b760 10) (J 25 (U b761 0) (U b761 1)))) (addE 2 (liftRange 3 (U b761 2)) (addE 3 (liftRange 3 (U b762 0)) (addE 4 (liftRange 3 (U b762 1)) (addE 5 (liftRange 3 (U b762 2)) (addE 6 (liftRange 3 (U b762 3)) (addE 7 (liftRange 3 (U b762 4)) (addE 8 (liftRange 3 (U b762 5)) (addE 9 (liftRange 3 (U b762 6)) (finishP (pf4 37) 18 10 4 (by decide +kernel)))))))))))

private theorem s616 : N (pf4 37) 7 5 :=
  liftRange 4 (J 9 (U b755 11) (J 11 (U b755 12) (J 13 (U b756 0) (J 15 s612 (J 17 (U b758 11) (J 19 s614 (J 21 s615 (U b762 7))))))))

private theorem s617 : R (pf4 69) 17 19 5 :=
  takeP (pf4 69) 8 4 (addE 1 (liftRange 3 (U b762 10)) (addE 2 (liftRange 3 (U b763 0)) (addE 3 (liftRange 3 (U b763 1)) (addE 4 (liftRange 3 (U b763 2)) (addE 5 (liftRange 3 (U b763 3)) (addE 6 (liftRange 3 (U b763 4)) (addE 7 (liftRange 3 (U b763 5)) (addE 8 (liftRange 3 (U b763 6)) (addE 9 (liftRange 3 (U b763 7)) (finishP (pf4 69) 16 10 4 (by decide +kernel)))))))))))

private theorem s618 : N (pf4 69) 7 5 :=
  liftRange 4 (J 15 (U b762 8) (J 17 (U b762 9) (J 19 s617 (J 21 (U b763 8) (J 23 (U b763 9) (J 25 (U b764 0) (U b765 0)))))))

private theorem s619 : R (pf15 5) 5 7 6 :=
  takeP (pf15 5) 2 5 (addE 1 s616 (addE 2 s618 (addE 3 (liftRange 4 (U b765 1)) (addE 4 (liftRange 4 (J 15 (U b765 2) (J 17 (U b765 3) (J 19 (U b766 0) (U b767 0))))) (addE 5 (liftRange 4 (U b767 1)) (addE 6 (liftRange 4 (U b767 2)) (addE 7 (liftRange 4 (U b767 3)) (addE 8 (liftRange 4 (U b767 4)) (addE 9 (liftRange 4 (U b767 5)) (addE 10 (liftRange 4 (U b767 6)) (addE 11 (liftRange 4 (U b767 7)) (addE 12 (liftRange 4 (U b767 8)) (addE 13 (liftRange 4 (U b767 9)) (addE 14 (liftRange 4 (U b767 10)) (addE 15 (liftRange 4 (U b767 11)) (addE 16 (liftRange 4 (U b767 12)) (addE 17 (liftRange 4 (U b767 13)) (addE 18 (liftRange 4 (U b767 14)) (addE 19 (liftRange 4 (U b767 15)) (finishP (pf15 5) 4 20 5 (by decide +kernel)))))))))))))))))))))

private theorem s620 : R (pf14 37) 11 13 5 :=
  takeP (pf14 37) 5 4 (addE 1 (liftRange 3 (J 15 (U b767 17) (J 17 (U b767 18) (J 19 (U b768 0) (U b769 0))))) (addE 2 (liftRange 3 (U b770 0)) (addE 3 (liftRange 3 (U b770 1)) (addE 4 (liftRange 3 (U b770 2)) (addE 5 (liftRange 3 (U b770 3)) (addE 6 (liftRange 3 (U b770 4)) (addE 7 (liftRange 3 (U b770 5)) (addE 8 (liftRange 3 (U b770 6)) (addE 9 (liftRange 3 (U b770 7)) (addE 10 (liftRange 3 (U b770 8)) (addE 11 (liftRange 3 (U b770 9)) (addE 12 (liftRange 3 (U b770 10)) (finishP (pf14 37) 10 13 4 (by decide +kernel))))))))))))))

private theorem s621 : R (pf14 37) 13 15 5 :=
  takeP (pf14 37) 6 4 (addE 1 (liftRange 3 (U b771 0)) (addE 2 (liftRange 3 (U b772 0)) (addE 3 (liftRange 3 (U b772 1)) (addE 4 (liftRange 3 (U b772 2)) (addE 5 (liftRange 3 (U b772 3)) (addE 6 (liftRange 3 (U b772 4)) (addE 7 (liftRange 3 (U b772 5)) (addE 8 (liftRange 3 (U b772 6)) (addE 9 (liftRange 3 (U b772 7)) (addE 10 (liftRange 3 (U b772 8)) (addE 11 (liftRange 3 (U b772 9)) (finishP (pf14 37) 12 12 4 (by decide +kernel)))))))))))))

private theorem s622 : R (pf14 69) 11 13 5 :=
  takeP (pf14 69) 5 4 (addE 1 (liftRange 3 (U b774 0)) (addE 2 (liftRange 3 (U b774 1)) (addE 3 (liftRange 3 (U b774 2)) (addE 4 (liftRange 3 (U b774 3)) (addE 5 (liftRange 3 (U b774 4)) (addE 6 (liftRange 3 (U b774 5)) (addE 7 (liftRange 3 (U b774 6)) (addE 8 (liftRange 3 (U b774 7)) (addE 9 (liftRange 3 (U b774 8)) (addE 10 (liftRange 3 (U b774 9)) (addE 11 (liftRange 3 (U b774 10)) (finishP (pf14 69) 10 12 4 (by decide +kernel)))))))))))))

private theorem s623 : R (pf14 101) 11 13 5 :=
  takeP (pf14 101) 5 4 (addE 1 (liftRange 3 (U b776 2)) (addE 2 (liftRange 3 (U b776 3)) (addE 3 (liftRange 3 (U b776 4)) (addE 4 (liftRange 3 (U b776 5)) (addE 5 (liftRange 3 (U b776 6)) (addE 6 (liftRange 3 (U b776 7)) (addE 7 (liftRange 3 (U b776 8)) (addE 8 (liftRange 3 (U b776 9)) (addE 9 (liftRange 3 (U b776 10)) (addE 10 (liftRange 3 (U b776 11)) (finishP (pf14 101) 10 11 4 (by decide +kernel))))))))))))

private theorem s624 : R (pf14 133) 11 13 5 :=
  takeP (pf14 133) 5 4 (addE 1 (liftRange 3 (U b777 2)) (addE 2 (liftRange 3 (U b777 3)) (addE 3 (liftRange 3 (U b777 4)) (addE 4 (liftRange 3 (U b777 5)) (addE 5 (liftRange 3 (U b777 6)) (addE 6 (liftRange 3 (U b777 7)) (addE 7 (liftRange 3 (U b777 8)) (addE 8 (liftRange 3 (U b777 9)) (addE 9 (liftRange 3 (U b777 10)) (addE 10 (liftRange 3 (U b777 11)) (finishP (pf14 133) 10 11 4 (by decide +kernel))))))))))))

private theorem s625 : R (pf15 5) 7 9 6 :=
  takeP (pf15 5) 3 5 (addE 1 (liftRange 4 (J 11 (U b767 16) (J 13 s620 (J 15 s621 (U b773 0))))) (addE 2 (liftRange 4 (J 11 (U b773 1) (J 13 s622 (J 15 (U b775 0) (U b776 0))))) (addE 3 (liftRange 4 (J 11 (U b776 1) (J 13 s623 (U b777 0)))) (addE 4 (liftRange 4 (J 11 (U b777 1) (J 13 s624 (U b778 0)))) (addE 5 (liftRange 4 (U b778 1)) (addE 6 (liftRange 4 (U b778 2)) (addE 7 (liftRange 4 (U b778 3)) (addE 8 (liftRange 4 (U b778 4)) (addE 9 (liftRange 4 (U b778 5)) (addE 10 (liftRange 4 (U b778 6)) (addE 11 (liftRange 4 (U b778 7)) (addE 12 (liftRange 4 (U b778 8)) (addE 13 (liftRange 4 (U b778 9)) (addE 14 (liftRange 4 (U b778 10)) (addE 15 (liftRange 4 (U b778 11)) (finishP (pf15 5) 6 16 5 (by decide +kernel)))))))))))))))))

private theorem s626 : R (pf15 5) 9 13 6 :=
  (U b779 0)

private theorem s627 : R (pf15 5) 13 17 6 :=
  (U b779 1)

private theorem s628 : R (pf15 5) 17 Z 6 :=
  (U b779 2)

private theorem s629 : R (pf15 1) 5 Z 6 :=
  J 7 s37 (J 9 s38 (J 13 s39 (J 17 s40 s41)))

private theorem s630 : R (pf15 2) 5 7 6 :=
  takeP (pf15 2) 2 5 (addE 1 (liftRange 4 s109) (addE 2 (liftRange 4 s146) (addE 3 (liftRange 4 s158) (addE 4 (liftRange 4 s177) (addE 5 (liftRange 4 s178) (addE 6 (liftRange 4 s179) (addE 7 (liftRange 4 s180) (addE 8 (liftRange 4 s181) (addE 9 (liftRange 4 s182) (addE 10 (liftRange 4 s183) (addE 11 (liftRange 4 s184) (addE 12 (liftRange 4 s185) (addE 13 (liftRange 4 s186) (addE 14 (liftRange 4 s187) (addE 15 (liftRange 4 s188) (addE 16 (liftRange 4 s189) (addE 17 (liftRange 4 s190) (addE 18 (liftRange 4 s191) (addE 19 (liftRange 4 s192) (addE 20 (liftRange 4 s193) (addE 21 (liftRange 4 s194) (finishP (pf15 2) 4 22 5 (by decide +kernel)))))))))))))))))))))))

private theorem s631 : R (pf15 2) 5 Z 6 :=
  J 7 s630 (J 9 s200 (J 13 s201 (J 17 s202 s203)))

private theorem s632 : R (pf15 3) 5 Z 6 :=
  J 7 s237 (J 9 s254 (J 13 s256 (J 17 s257 s258)))

private theorem s633 : R (pf15 4) 5 Z 6 :=
  J 7 s448 (J 9 s456 (J 13 s457 (J 17 s458 s459)))

private theorem s634 : R (pf15 5) 5 Z 6 :=
  J 7 s619 (J 9 s625 (J 13 s626 (J 17 s627 s628)))

private theorem s635 : R (pf15 6) 5 Z 6 :=
  J 7 s595 (J 9 s606 (J 13 s607 (J 17 s608 s609)))

private theorem s636 : R (pf15 7) 5 Z 6 :=
  J 7 s582 (J 9 s589 (J 13 s590 (J 17 s591 s592)))

private theorem s637 : R (pf15 8) 5 Z 6 :=
  J 7 s575 (J 9 s578 (J 13 s579 (J 17 s580 s581)))

private theorem s638 : R (pf15 9) 5 Z 6 :=
  J 7 s570 (J 9 s571 (J 13 s572 (J 17 s573 s574)))

private theorem s639 : R (pf15 10) 5 Z 6 :=
  J 7 s565 (J 9 s566 (J 13 s567 (J 17 s568 s569)))

private theorem s640 : R (pf15 11) 5 Z 6 :=
  J 7 s560 (J 9 s561 (J 13 s562 (J 17 s563 s564)))

private theorem s641 : R (pf15 12) 5 Z 6 :=
  J 7 s555 (J 9 s556 (J 13 s557 (J 17 s558 s559)))

private theorem s642 : R (pf15 13) 5 Z 6 :=
  J 7 s550 (J 9 s551 (J 13 s552 (J 17 s553 s554)))

private theorem s643 : R (pf15 14) 5 Z 6 :=
  J 7 s545 (J 9 s546 (J 13 s547 (J 17 s548 s549)))

private theorem s644 : R (pf15 15) 5 Z 6 :=
  J 7 s540 (J 9 s541 (J 13 s542 (J 17 s543 s544)))

private theorem s645 : R (pf15 16) 5 Z 6 :=
  J 7 s535 (J 9 s536 (J 13 s537 (J 17 s538 s539)))

private theorem s646 : R (pf15 17) 5 Z 6 :=
  J 7 s530 (J 9 s531 (J 13 s532 (J 17 s533 s534)))

private theorem s647 : R (pf15 18) 5 Z 6 :=
  J 7 s525 (J 9 s526 (J 13 s527 (J 17 s528 s529)))

private theorem s648 : R (pf15 19) 5 Z 6 :=
  J 7 s520 (J 9 s521 (J 13 s522 (J 17 s523 s524)))

private theorem s649 : R (pf15 20) 5 Z 6 :=
  J 7 s515 (J 9 s516 (J 13 s517 (J 17 s518 s519)))

private theorem s650 : R (pf15 21) 5 Z 6 :=
  J 7 s510 (J 9 s511 (J 13 s512 (J 17 s513 s514)))

private theorem s651 : R (pf15 22) 5 Z 6 :=
  J 7 s505 (J 9 s506 (J 13 s507 (J 17 s508 s509)))

private theorem s652 : R (pf15 23) 5 Z 6 :=
  J 7 s500 (J 9 s501 (J 13 s502 (J 17 s503 s504)))

private theorem s653 : R (pf15 24) 5 Z 6 :=
  J 7 s495 (J 9 s496 (J 13 s497 (J 17 s498 s499)))

private theorem s654 : R (pf15 25) 5 Z 6 :=
  J 7 s490 (J 9 s491 (J 13 s492 (J 17 s493 s494)))

private theorem s655 : R (pf15 26) 5 Z 6 :=
  J 7 s485 (J 9 s486 (J 13 s487 (J 17 s488 s489)))

private theorem s656 : R (pf15 27) 5 Z 6 :=
  J 7 s480 (J 9 s481 (J 13 s482 (J 17 s483 s484)))

private theorem s657 : R (pf15 28) 5 Z 6 :=
  J 7 s475 (J 9 s476 (J 13 s477 (J 17 s478 s479)))

private theorem s658 : R (pf15 29) 5 Z 6 :=
  J 7 s470 (J 9 s471 (J 13 s472 (J 17 s473 s474)))

private theorem s659 : R (pf15 30) 5 Z 6 :=
  J 7 s465 (J 9 s466 (J 13 s467 (J 17 s468 s469)))

private theorem s660 : R (pf15 31) 5 Z 6 :=
  J 7 s460 (J 9 s461 (J 13 s462 (J 17 s463 s464)))

theorem sevenRoots : ∀ e, 0 < e → R [(3,e)] 5 Z 6 :=
  rootExponent 1 s629 (rootExponent 2 s631 (rootExponent 3 s632 (rootExponent 4 s633 (rootExponent 5 s634 (rootExponent 6 s635 (rootExponent 7 s636 (rootExponent 8 s637 (rootExponent 9 s638 (rootExponent 10 s639 (rootExponent 11 s640 (rootExponent 12 s641 (rootExponent 13 s642 (rootExponent 14 s643 (rootExponent 15 s644 (rootExponent 16 s645 (rootExponent 17 s646 (rootExponent 18 s647 (rootExponent 19 s648 (rootExponent 20 s649 (rootExponent 21 s650 (rootExponent 22 s651 (rootExponent 23 s652 (rootExponent 24 s653 (rootExponent 25 s654 (rootExponent 26 s655 (rootExponent 27 s656 (rootExponent 28 s657 (rootExponent 29 s658 (rootExponent 30 s659 (rootExponent 31 s660 (rangeClosed_exp_of_size (fs := []) (p := 3) (E := 32) (P := 5) (stop := Z) (r := 6) (by decide) (by decide +kernel))))))))))))))))))))))))))))))))


end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1.H2 := by
  intro n hn ho ha hprim hthree hcard
  obtain ⟨L, hsh, _⟩ := primeCoordinates_three ho hthree
  have hx : (3,n.factorization 3) ∈ primeCoordinates n := by simp [hsh]
  exact sevenRoot hn ho ha hprim hcard hthree (sevenRoots _ (primeCoordinates_prime_pos hx).2)
