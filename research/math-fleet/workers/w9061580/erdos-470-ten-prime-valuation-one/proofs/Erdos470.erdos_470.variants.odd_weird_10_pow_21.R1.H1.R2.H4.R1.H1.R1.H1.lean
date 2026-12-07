import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1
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
Erdős 470, ten distinct prime factors, exact 3-adic valuation one.

Formalization of a case of Fang (2022), arXiv:2207.12906. The generic search,
coverage lemmas, and k10_root below are by @brandontomlin2, from the Apache-2.0
implementation in lefttosolve2/open-math-agents PR #184095, immutable fork
994f22da26ff8949fd8ab884a9defdceecd88a3e, blob
82f3bd65aa6459737434b84c2885c3a77323a05f. Copyright 2026 Guillaume Baud
and the Left to Solve contributors. The upstream formal statements are
copyright The Formal Conjectures Authors. See LICENSE and NOTICE.

Modification by @tharunekam: replace the exponent-two certificates with
new exhaustive exponent-one certificates and the direct registered adapter.
The canonical parent reduction is credited to @joe-salamy.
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

/-- The prime factorization of n as an increasing list of prime and exponent pairs. -/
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

/-- The ordered prime coordinates of an odd multiple of three begin with
the exact valuation at three. -/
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

/-- The product of the least possible distinct odd primes after the slots. -/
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

/-- Multiplication by a new prime gives an affine equation for the excess over twice the number. -/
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

/-- A core subset sum may be extended by one multiple of the new prime to
represent the excess of the squarefree extension. -/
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

/-- A certified interval of core subset sums excludes all supported prime extensions. -/
theorem squarefreePseudoperfectOfInterval {m q s h a b : ℕ} (hq : q.Prime)
    (hfresh : ¬ q ∣ m) (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.divisors, ∑ d ∈ t, d = x)
    (hlo : a + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + (2 * m - s + h) * q) : (m * q).Pseudoperfect := by
  obtain ⟨t, ht, hsum⟩ := hcover (s - (2 * m - s + h) * q) (by omega) (by omega)
  exact squarefreePseudoperfectOfSubset hq hfresh hs hdef hh ht (by omega)

/-- A fresh divisor extends a covered interval whenever its two translates touch. -/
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

/-- Complementing within the divisor set reflects an interval of covered sums. -/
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

/-- A proper-divisor interval may be shifted by the core before adjoining the prime. -/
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

/-- When the fresh prime is small, the minimum with exponent one is already
nondeficient. A pseudoperfect certificate for that minimum closes the entire
box, including all greater exponents of the fresh or old primes. -/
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

/-- A structurally recursive composite test for certificate replay. Finding
any proper factor is sufficient to omit a prime branch. -/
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

/-- Verify that each next divisor touches the current interval, then extend. -/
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

/-- A supplied seed and its adjoining weights certify an interval without
recomputing or sorting every proper divisor of the core. -/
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

/-- A verified split may skip the odd exponents at one existing slot. -/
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

/-- A branch certificate whose soundness may use the current cutoff. -/
structure BoundedBranchPruning (B : ℕ) where
  verify : Box → List ℕ → Option (Bool × List ℕ)
  sound : ∀ {b data tail}, verify b data = some (true, tail) → b.ClosedBelow B

def BranchPruning.bounded (prune : BranchPruning) (B : ℕ) : BoundedBranchPruning B where
  verify := prune.verify
  sound h := closedBelow_of_closed (prune.sound h) B

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

/-- Each weight is at most G plus the sum of the preceding weights. -/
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

/-- Append fresh weights in order to a covered central interval. The budget
allows each weight to exceed its preceding weights' sum by at most G. -/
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

/-- Raise the exponent of p by appending the scaled proper divisors of u,
then the old full number m. The two budget tests express the first interval
lift with additive inequalities over naturals. -/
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

/-- If the first interval lift succeeds with a positive lower endpoint, the
same ordered cofactor divisors and budget tests certify all higher exponents. -/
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

/-- Each proper divisor is at most g plus the sum of the smaller proper divisors. -/
def GapUpTo (n g : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ g + ∑ x ∈ n.properDivisors.filter (· < d), x

instance (n g : ℕ) : Decidable (GapUpTo n g) := by
  unfold GapUpTo
  infer_instance

/-- Multiplying by any prime propagates the proper-divisor gap bound,
including when the prime already divides the core. -/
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

/-- Sorting the proper divisors gives a duplicate-free increasing list
whose prefix gap is bounded by g. -/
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

/-- A gap certificate in any order, including prime-power layers, bounds
the gap after sorting the same proper divisors. -/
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

/-- Saturating at most \(r\) fresh prime factors above \(t\) bounds the
deficiency of the current prefix. -/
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

/-- The bound on the next prime and the accompanying lower bound on the sum
of the proper divisors, written without rational denominators. -/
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

/-- The fresh-prime budget for a deficient prefix, given a saturated upper
bound from its smallest possible new prime. -/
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

/-- The divisor-sum ratio of a fresh cofactor with at most (r) prime
factors is at most the product obtained by saturating each at (t). -/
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

/-- Apply the budget to an actual abundant coprime extension whose fresh
primes are at least (t). -/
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

/-- A covered interval reaching the midpoint of the full divisor total
extends to its reflection by taking complements. -/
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

/-- The two initial rational budget tests, cleared of denominators. -/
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

/-- Append the fresh prime first, then the old full number, then the
remaining scaled proper divisors. The three budgets persist at all powers. -/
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

/-- Sufficient conditions at the box minimum for either of the two central
interval lifts to apply at every later deficient prefix. -/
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

/-- Cover invariant for an exact number u: a central interval of subset sums of proper
divisors, a density bound below C, and a list NS containing every non-sum below C. -/
def CoverInv (u C G : ℕ) (NS : List ℕ) : Prop :=
  0 < C ∧ 0 < G ∧ C ≤ u ∧ 2 * C ≤ ∑ d ∈ u.properDivisors, d ∧
    Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C) ∧
    DenseLowSums u.properDivisors C G ∧
    ∀ x, x < C → x ∉ NS → HasSubsetSum u.properDivisors x

/-- The non-sums of the seed below C. -/
def coverNS (seed : List ℕ) (C : ℕ) : List ℕ :=
  (List.range C).filter fun x => !(subsetBits seed).testBit x

/-- Checker for a cover context built from verified central-cover data. -/
def coverCtxOk (fs : Coordinates) (data : CentralCoverData) (G : ℕ) : Bool :=
  let u := number fs
  let T := divisorSum fs - u
  data.ok u T && decide (0 < data.low ∧ 0 < G ∧ data.low ≤ u ∧ 2 * data.low ≤ T) &&
    lowDensityOk data.seed data.low G

/-- Size-aware lift check along rem further primes. base is a lower bound for the current
prefix, Tl a lower bound for its proper-divisor sum, P a lower bound for the next prime. -/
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

/-- Exponent 1 of the last prime: no hole is hit. -/
def x1HolesOk (B u s P : ℕ) (NS : List ℕ) : Bool :=
  NS.all fun x =>
    !(decide (x ≤ s) && decide ((2 * u - s) ∣ (s - x)) &&
      decide (P ≤ (s - x) / (2 * u - s)) && decide (u * ((s - x) / (2 * u - s)) < B))

/-- Exponents at least 2 of the last prime: the prime is forced to be qz. -/
def zoneLoopOk (B u s qz : ℕ) (NS : List ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, b =>
    if B ≤ u * qz ^ b then true
    else !(decide (s * powerSum qz b - 2 * (u * qz ^ b) ∈ NS)) &&
      zoneLoopOk B u s qz NS fuel (b + 1)

/-- The last-prime rule for the exact prefix u with s = sigma(u). -/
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

/-- Unverified modular inverse search (extended Euclid, coefficients kept modulo m). -/
def invLoop : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, t0, _ => t0
  | fuel + 1, m, r0, r1, t0, t1 =>
    if r1 = 0 then t0
    else invLoop fuel m r1 (r0 % r1) t1 ((t0 + (m - (r0 / r1 * t1) % m)) % m)

def modInv (m a : ℕ) : ℕ := invLoop 200 m m (a % m) 0 1

/-- Every hole divisible by g = gcd(2u, s) forces the cofactor into a residue class modulo
s / g whose least element is already too large. -/
def xsHolesOk (B u s : ℕ) (NS : List ℕ) : Bool :=
  let g := Nat.gcd (2 * u) s
  let hs := NS.filter fun x => decide (g ∣ x)
  hs.isEmpty ||
    (let A := s / g
     let D := 2 * u / g
     let inv := modInv A D
     decide ((D * inv) % A = 1 % A) &&
       hs.all fun x => decide (B ≤ u * (((A - (x / g) % A) * inv) % A)))

/-- The residue rule for the exact prefix u with s = sigma(u) and r further primes. -/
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

/-- Every abundant primitive member below B of the exact prefix fs with r further primes,
all at least P, is pseudoperfect. -/
def NodeClosed (B : ℕ) (fs : Coordinates) (P r : ℕ) : Prop :=
  ∀ ys : Coordinates, TailFits P ys → ys.length = r → PrimeCoordinates (fs ++ ys) →
    number (fs ++ ys) < B → (number (fs ++ ys)).Abundant →
    (∀ d ∈ (number (fs ++ ys)).properDivisors, d.Deficient) →
    (number (fs ++ ys)).Pseudoperfect

/-- The same for the members whose first further prime is below stop. -/
def RangeClosed (B : ℕ) (fs : Coordinates) (P stop r : ℕ) : Prop :=
  ∀ (q e : ℕ) (ys : Coordinates), q < stop → TailFits P ((q, e) :: ys) →
    ((q, e) :: ys).length = r → PrimeCoordinates (fs ++ (q, e) :: ys) →
    number (fs ++ (q, e) :: ys) < B → (number (fs ++ (q, e) :: ys)).Abundant →
    (∀ d ∈ (number (fs ++ (q, e) :: ys)).properDivisors, d.Deficient) →
    (number (fs ++ (q, e) :: ys)).Pseudoperfect

/-- The constants of a cover invariant. -/
structure CoverCtx where
  C : ℕ
  G : ℕ
  NS : List ℕ

/-- A cover context, if present, is a cover invariant of u. -/
def CtxValid (u : ℕ) : Option CoverCtx → Prop
  | none => True
  | some c => CoverInv u c.C c.G c.NS

/-- Evaluate a number before passing it on. -/
noncomputable def force {α : Type} (v : ℕ) (k : ℕ → α) : α :=
  Nat.casesOn (motive := fun _ => α) v (k 0) (fun p => k (p + 1))

theorem force_eq {α : Type} (v : ℕ) (k : ℕ → α) : force v k = k v := by
  cases v <;> rfl

/-- Evaluate the entries of a list before passing it on. -/
noncomputable def forceList {α : Type} : List ℕ → (List ℕ → α) → α
  | [], k => k []
  | x :: xs, k => force x fun x1 => forceList xs fun xs1 => k (x1 :: xs1)

theorem forceList_eq {α : Type} (l : List ℕ) (k : List ℕ → α) : forceList l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih => simp only [forceList, force_eq, ih]

/-! Sieve -/

/-- Bits at the multiples of p below p * 2 ^ k. -/
def multMask (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => bitsStep (multMask p k) (p * 2 ^ k)

/-- Add the multiples of the odd number 2 * j + 3, from the second one on. -/
def sieveStep (lg acc j : ℕ) : ℕ :=
  acc ||| ((multMask (2 * j + 3) (lg - Nat.log2 (2 * j + 3)) >>> (2 * (2 * j + 3))) <<<
    (2 * (2 * j + 3)))

/-- A set bit q means that q is a proper multiple of an odd number at least 3. Every odd
composite number below 2 ^ lg is marked. -/
def sieveMask (lg : ℕ) : ℕ := (List.range (2 ^ (lg / 2) / 2)).foldl (sieveStep lg) 0

/-! Cover builder -/

/-- One plus the highest position up to W / 2 that is missing from bits, zero if none. -/
def lowOf (bits W : ℕ) : ℕ :=
  let mask := 2 ^ (W / 2 + 1) - 1
  let missing := mask ^^^ (mask &&& bits)
  if missing = 0 then 0 else Nat.log2 missing + 1

/-- Least window length G, by search. The third argument is denseFold bits G. -/
def findG (bits C : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, G, _ => G
  | fuel + 1, G, fold =>
    if fold &&& (2 ^ (C + 1 - G) - 1) = 2 ^ (C + 1 - G) - 1 then G
    else findG bits C fuel (G + 1) (fold ||| (bits >>> G))

/-- The positions of the set bits of m, in increasing order. -/
def nsLoop : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | fuel + 1, m, acc =>
    if m = 0 then acc else nsLoop fuel (m ^^^ (1 <<< Nat.log2 m)) (Nat.log2 m :: acc)

def nsMask : List ℕ → ℕ
  | [] => 0
  | x :: xs => (1 <<< x) ||| nsMask xs

/-- Every position below C is a set bit of bits or a member of NS. -/
def nsOk (bits C : ℕ) (NS : List ℕ) : Bool :=
  decide ((bits ||| nsMask NS) &&& (2 ^ C - 1) = 2 ^ C - 1)

/-- Checker for a cover context with an explicit list of the small non-sums. -/
def coverCtxOk3 (u T : ℕ) (data : CentralCoverData) (G : ℕ) (NS : List ℕ) : Bool :=
  data.ok u T && decide (0 < data.low ∧ 0 < G ∧ data.low ≤ u ∧ 2 * data.low ≤ T) &&
    denseBitsOk (subsetBits data.seed) data.low G && nsOk (subsetBits data.seed) data.low NS

/-- Merge of two ascending lists. -/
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

/-- The ascending merge of acc with cur * p, cur * p ^ 2, ..., cur * p ^ e. -/
noncomputable def mergePowers (p : ℕ) : ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | e + 1, cur, acc =>
    forceList (cur.map fun d => d * p) fun nxt =>
      forceList (mergeAsc 100000 acc nxt) fun acc1 => mergePowers p e nxt acc1

/-- The divisors of number fs in ascending order. Unverified: the results are checked. -/
noncomputable def sortedDivs : Coordinates → List ℕ
  | [] => [1]
  | (p, e) :: fs => forceList (sortedDivs fs) fun ds => mergePowers p e ds ds

/-- Ascending growth: every further divisor that keeps the interval connected, until the
target is reached. -/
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

/-- Unverified construction of the data of a cover context, in continuation style: the seed,
the growth, the lower end, the upper end of the seed interval, the window and the small
non-sums. K bounds the sum of the seed and T is the sum of the proper divisors. -/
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

/-- Build and check a cover context for the exact prefix fs with number u and divisor sum s.
K bounds the sum of the seed. -/
noncomputable def mkCover (K : ℕ) (fs : Coordinates) (u s : ℕ) : Option CoverCtx :=
  force (s - u) fun T =>
  coverBuild K fs u T fun seed growth C hi G NS =>
    if coverCtxOk3 u T ⟨seed, growth, C, hi⟩ G NS = true then some ⟨C, G, NS⟩ else none

/-! Engine -/

/-- The least odd number above s / (2 * u - s). -/
def thr (u s : ℕ) : ℕ := 2 * ((s / (2 * u - s) + 1) / 2) + 1

/-- The cover context of u survives multiplication by powers of the new prime q. -/
def liftOk (u s q : ℕ) (c : CoverCtx) : Bool :=
  decide (q * c.G + 2 * c.C ≤ (s - u) + 1) && decide (u + 2 * c.C ≤ (q + 1) * (s - u) + 1)

/-- One further prime, with a cover context. -/
def ctxLeafOk (B u s P : ℕ) (c : CoverCtx) : Bool :=
  x1Ok B u s P c.C c.G c.NS || xsOk B u s P 1 c.C c.G c.NS

/-- A node with one further prime. -/
noncomputable def leafOk (B K : ℕ) (fs : Coordinates) (u s P : ℕ) (cc : Option CoverCtx) :
    Bool :=
  decide (2 * u ≤ s) || decide (s * tailNum P 1 ≤ 2 * (u * tailDen P 1)) ||
    (match cc with
     | some c => ctxLeafOk B u s P c
     | none =>
       match mkCover K fs u s with
       | some c => ctxLeafOk B u s P c
       | none => false)

/-- The exponents a, a + 1, ... of the new prime q. Here u2 = u * q ^ a and
s2 = s * powerSum q a, and tm = tailMinimum (q + 2) r1 for the children. -/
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

/-- All members whose next prime is q. The children have r1 further primes. -/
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

/-- The next primes q, q + 2, ... below stop of a node with r1 + 1 further primes. -/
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

/-- The branch of a node with r1 + 1 further primes once its cover context is settled. -/
noncomputable def ctxBranchOk (B r1 skip : ℕ)
    (child : Coordinates → ℕ → ℕ → ℕ → Option CoverCtx → Bool)
    (fs : Coordinates) (u s P1 : ℕ) : Option CoverCtx → Bool
  | some c =>
    xsOk B u s P1 (r1 + 1) c.C c.G c.NS ||
      branchLoop B r1 skip child fs u s (some c) B 4000000 P1
  | none => branchLoop B r1 skip child fs u s none B 4000000 P1

/-- A node with r1 + 1 further primes, where r1 is positive. -/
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

/-- The members of the node (fs, q0, r1 + 1) whose next prime is below stop. Here r1 is
positive, u = number fs and s = divisorSum fs. -/
noncomputable def rangeStep (B K r1 skip : ℕ)
    (child : Coordinates → ℕ → ℕ → ℕ → Option CoverCtx → Bool)
    (fs : Coordinates) (u s q0 stop : ℕ) : Bool :=
  decide (s < 2 * u) && decide (q0 % 2 = 1) && decide (1 < q0) &&
    force (max q0 (thr u s)) fun P1 =>
      match mkCover K fs u s with
      | some c => branchLoop B r1 skip child fs u s (some c) stop 4000000 P1
      | none => branchLoop B r1 skip child fs u s none stop 4000000 P1

/-- Block check: the members of the node (fs, q0, r) whose next prime is below stop.
K bounds the seed sums of the covers, and 2 ^ lg is the size of the sieve. -/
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

/-- What a node check must guarantee. -/
def ChildSound (B r1 : ℕ) (child : Coordinates → ℕ → ℕ → ℕ → Option CoverCtx → Bool) : Prop :=
  ∀ (fs : Coordinates) (u s P : ℕ) (cc : Option CoverCtx), number fs = u → divisorSum fs = s →
    1 < P → Odd P → (PrimeCoordinates fs → CtxValid u cc) → child fs u s P cc = true →
    NodeClosed B fs P r1

/-! Group RULES -/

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

/-! Group SIEVE -/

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

/-! Group COVERB -/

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

/-! Group LEAF -/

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

/-! Group ENGINE -/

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

/-! Group DECODE -/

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

/-! Fast kernel path. The same checks as before, written with primitive operations on
natural numbers and strict evaluation, so that the kernel needs few reduction steps. -/

/-- Strict evaluation of a natural number argument: the continuation receives the value as a
numeral. -/
noncomputable def fc {α : Type} (v : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun p _ => k p) (Nat.succ v)

/-- Strict evaluation of a list of natural numbers. -/
noncomputable def fcList {α : Type} (l : List ℕ) (k : List ℕ → α) : α :=
  List.rec (motive := fun _ => (List ℕ → α) → α) (fun k => k [])
    (fun x _ ih k => fc x fun x1 => ih fun r => k (x1 :: r)) l k

/-- Bit test with primitive operations. -/
def tb (m x : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m x) 1) 1

/-! ## Last prime, exponent one and exponents at least two -/

/-- Hole scan for exponent one: x runs through the residue class of s modulo d below
bound, qx is the corresponding last prime. -/
noncomputable def holesF (B u d P M bound : ℕ) (fuel : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun _ _ => false)
    (fun _ ih x qx =>
      bif Nat.ble bound x then true
      else bif (tb M x && (Nat.ble P qx && Nat.ble (Nat.succ (Nat.mul u qx)) B)) then false
      else fc (Nat.add x d) fun x1 => fc (Nat.sub qx 1) fun q1 => ih x1 q1)
    fuel

/-- Exponents at least two: pw is the power of the forced prime, sig its power sum. -/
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

/-- The last-prime rule with the holes given as a bit mask below bound. -/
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

/-- The last-prime rule. The mask of the hole list is evaluated once per list. -/
noncomputable def x1F (B u s P C G : ℕ) (NS : List ℕ) : Bool :=
  fc (nsMask NS) fun M => x1M B u s P C G M (Nat.succ (Nat.log2 M))

/-! ## Residue rule -/

noncomputable def sizeLiftF (B C2 G : ℕ) (rem : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
    (fun _ _ _ => true)
    (fun n ih base Tl P =>
      Nat.ble B (Nat.mul base
          (Nat.pow (Nat.succ (Nat.div (Nat.sub (Nat.succ Tl) C2) G)) (Nat.succ n))) &&
        (fc (Nat.mul base P) fun b1 => fc (Nat.mul Tl P) fun t1 => fc (Nat.add P 2) fun p1 =>
          ih b1 t1 p1))
    rem

/-- Unverified search for a modular inverse (Euclid, cofactors kept nonnegative, the sign
alternates and is tracked in sg). -/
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

/-- The residue rule. -/
noncomputable def xsF (B u s P r C G : ℕ) (NS : List ℕ) : Bool :=
  fc (Nat.sub s u) fun T =>
  fc (Nat.mul 2 C) fun c2 =>
  Nat.ble (Nat.add u c2) (Nat.succ (Nat.mul (Nat.succ P) T)) &&
    (sizeLiftF B c2 G r u T P && xsHolesF B u s NS)

/-! ## Cover construction and its checker -/

/-- Conjunction by the recursor: the second argument is evaluated only if the first is true. -/
noncomputable def andB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false y x

/-- Strictly increasing proper divisors of u, all at least lo, then the check fin at one above
the last of them. -/
noncomputable def divChainF (u : ℕ) (fin : ℕ → Bool) (l : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) fin
    (fun d _ ih lo =>
      andB (Nat.ble lo d) (andB (Nat.beq (Nat.mod u d) 0)
        (andB (Nat.ble (Nat.succ d) u) (ih (Nat.succ d))))) l

/-- Growth of the covered interval, with the final bounds checked at the end. -/
noncomputable def growChainF (C T : ℕ) (l : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool)
    (fun hi => andB (Nat.ble C hi) (andB (Nat.ble hi T) (Nat.ble (Nat.div T 2) hi)))
    (fun w _ ih b => andB (Nat.ble (Nat.add C w) (Nat.succ b)) (ih (Nat.add b w))) l

/-- Sum of a list with primitive operations. -/
noncomputable def sumF : List ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => Nat.add d ih)

/-- The subset-sum bits of a list with primitive operations. -/
noncomputable def subsetBitsF : List ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ) 1 (fun w _ ih => Nat.lor ih (Nat.shiftLeft ih w))

/-- Fast checker for a cover context. The window G and the list NS are used last, so that
they are not evaluated when an earlier check fails. -/
noncomputable def coverOkF (u T : ℕ) (seed growth : List ℕ) (C hi G : ℕ) (NS : List ℕ) : Bool :=
  andB (divChainF u (divChainF u (fun _ => true) growth) seed 0)
  (fc (subsetBitsF seed) fun bits =>
    fc (Nat.sub (Nat.pow 2 (Nat.sub (Nat.succ hi) C)) 1) fun mask =>
    andB (Nat.beq (Nat.land (Nat.shiftRight bits C) mask) mask)
    (andB (growChainF C T growth hi)
    (andB (Nat.ble 1 C) (andB (Nat.ble 1 G) (andB (Nat.ble C u) (andB (Nat.ble (Nat.mul 2 C) T)
    (andB (denseBitsOk bits C G) (nsOk bits C NS))))))))

/-- Every entry times p (lazy). -/
noncomputable def scaleF (p : ℕ) : List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun y _ ih => Nat.mul p y :: ih)

/-- Ascending merge of xs with p times ys, for ascending xs and ys (lazy, unverified). -/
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

/-- Ascending merge of acc with pw * R, pw * p * R, and so on, e lists in all. -/
noncomputable def powMergeF (p : ℕ) (R : List ℕ) (e : ℕ) : ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → List ℕ)
    (fun _ acc => acc)
    (fun _ ih pw acc => ih (Nat.mul pw p) (mergeMulF pw acc R))
    e

/-- All divisors in ascending order (lazy, unverified). -/
noncomputable def sortedDivsF (fs : Coordinates) : List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ) (fun acc => acc)
    (fun pe _ ih acc => ih (powMergeF pe.1 acc pe.2 pe.1 acc)) fs [1]

/-- Longest prefix of proper divisors with sum at most room, and the rest. -/
noncomputable def splitK {α : Type} (u : ℕ) (l : List ℕ) : ℕ → (List ℕ → List ℕ → α) → α :=
  List.rec (motive := fun _ => ℕ → (List ℕ → List ℕ → α) → α)
    (fun _ k => k [] [])
    (fun d t ih room k =>
      Bool.rec (motive := fun _ => α) (k [] (d :: t))
        (ih (Nat.sub room d) fun sd rest => k (d :: sd) rest)
        (andB (Nat.ble d room) (Nat.ble (Nat.succ d) u))) l

/-- Ascending growth (lazy): every further proper divisor that keeps the interval connected,
until the target is reached. -/
noncomputable def growAscF (u C target : ℕ) (l : List ℕ) : ℕ → List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ)
    (fun _ => [])
    (fun d _ ih hi =>
      Bool.rec (motive := fun _ => List ℕ) [] (d :: ih (Nat.add hi d))
        (andB (Nat.ble (Nat.succ hi) target)
          (andB (Nat.ble (Nat.add C d) (Nat.succ hi)) (Nat.ble (Nat.succ d) u)))) l

/-- Binary logarithm of a positive number below 2 ^ (2 ^ n), by bisection (unverified). -/
noncomputable def log2F (m : ℕ) (n : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun r => r)
    (fun j ih r =>
      ih (Bool.rec (motive := fun _ => ℕ) (Nat.add r (Nat.pow 2 j)) r
        (Nat.beq (Nat.shiftRight m (Nat.add r (Nat.pow 2 j))) 0)))
    n

/-- One plus the highest position up to W / 2 that is missing from bits, zero if none. -/
noncomputable def lowOfF (bits W : ℕ) : ℕ :=
  fc (Nat.sub (Nat.pow 2 (Nat.succ (Nat.div W 2))) 1) fun mask =>
  fc (Nat.xor mask (Nat.land mask bits)) fun missing =>
  Bool.rec (motive := fun _ => ℕ) (Nat.succ (log2F missing 14 0)) 0 (Nat.beq missing 0)

/-- Least window length, by search. The last argument is the fold of the shifted bits. -/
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

/-- The positions below n of the set bits of m, in increasing order, in front of acc. -/
noncomputable def nsScanF (m : ℕ) (n : ℕ) : List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => List ℕ → List ℕ)
    (fun acc => acc)
    (fun x ih acc => ih (Bool.rec (motive := fun _ => List ℕ) acc (x :: acc) (tb m x)))
    n

/-- Unverified construction of the cover data. The growth, the window and the list of the
small non-sums are passed on unevaluated. -/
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

/-! ## The search -/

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

/-- The products of r consecutive odd numbers from p on, and of their predecessors. -/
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

/-- One block: all members with exact prefix fs, r further primes, first of them in
[q0, stop). -/
noncomputable def rangeF (B K skip r : ℕ) (fs : Coordinates) (q0 stop : ℕ) : Bool :=
  fc (number fs) fun u => fc (divisorSum fs) fun s =>
    match r with
    | 2 => rangeStepF B K 1 skip (nodeF1 B K) fs u s q0 stop
    | 3 => rangeStepF B K 2 skip (nodeF2 B K skip) fs u s q0 stop
    | 4 => rangeStepF B K 3 skip (nodeF3 B K skip) fs u s q0 stop
    | 5 => rangeStepF B K 4 skip (nodeF4 B K skip) fs u s q0 stop
    | 6 => rangeStepF B K 5 skip (nodeF5 B K skip) fs u s q0 stop
    | _ => false

/-- A list of blocks (r, fs, q0, stop), with one sieve for all of them. -/
noncomputable def blocksF (B K lg : ℕ) (l : List (ℕ × Coordinates × ℕ × ℕ)) : Bool :=
  fc (sieveMask lg) fun skip =>
    List.rec (motive := fun _ => Bool) true
      (fun b _ ih => rangeF B K skip b.1 b.2.1 b.2.2.1 b.2.2.2 && ih) l

/-- What a successful list of blocks proves. -/
def BlocksClosed (B : ℕ) : List (ℕ × Coordinates × ℕ × ℕ) → Prop
  | [] => True
  | b :: l => RangeClosed B b.2.1 b.2.2.1 b.2.2.2 b.1 ∧ BlocksClosed B l

/-!
Wave 4: soundness of the fast kernel path.
-/

/-! Group FX1 -/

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

/-! Helpers for the last-prime rule. -/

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

/-! Group FXS -/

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

/-! Group FCOVER -/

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

/-! Group FLEAF -/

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

/-! Group FENGINE -/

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

/-!
Seven prime factors, three and seven divide n, five does not: from closed search roots to the
four cases of the split by the exponent of three.
-/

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

theorem k7_apply2 {n a b q e stop : ℕ} {L3 : List (ℕ × ℕ)} (hn : n < 10 ^ 21) (ho : Odd n)
    (ha : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hc : n.primeFactors.card = 7)
    (hsh : primeCoordinates n = (3, a) :: (7, b) :: (q, e) :: L3)
    (h11 : ∀ x ∈ (q, e) :: L3, 11 ≤ x.1) (hq : q < stop)
    (hR : RangeClosed (10 ^ 21) [(3, a), (7, b)] 11 stop 5) : n.Pseudoperfect := by
  have hn0 : n ≠ 0 := ho.pos.ne'
  have hpair := primeCoordinates_pairwise n
  rw [hsh] at hpair
  have hpair2 := (List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2).2
  have hlen : L3.length = 4 := by
    have h := primeCoordinates_length n
    rw [hc, hsh] at h
    simp at h
    omega
  have hsub : ∀ x ∈ (q, e) :: L3, x ∈ primeCoordinates n := fun x hx => by
    rw [hsh]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
  have hfit : TailFits 11 ((q, e) :: L3) := decode_tailFits ho _ 11 hpair2 hsub h11
  exact k7_apply hn ha hprim hn0 (by rw [hsh]; try rfl) hfit (by simp [hlen]) hq hR

theorem k7h2_of_root3 {n : ℕ} (hn : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) (hc : n.primeFactors.card = 7)
    (h3 : 3 ∣ n) (h5 : ¬ 5 ∣ n) (h7 : 7 ∣ n)
    (hR : RangeClosed (10 ^ 21) [(3, n.factorization 3)] 7 9 6) : n.Pseudoperfect := by
  have hn0 : n ≠ 0 := ho.pos.ne'
  obtain ⟨L2, hsh, h11L⟩ := decode_shape ho h3 h5 h7 hn0
  have hpair := primeCoordinates_pairwise n
  rw [hsh] at hpair
  have hlen : L2.length = 5 := by
    have h := primeCoordinates_length n
    rw [hc, hsh] at h
    simp at h
    omega
  have hsub : ∀ x ∈ L2, x ∈ primeCoordinates n := fun x hx => by
    rw [hsh]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
  have hmem7 : (7, n.factorization 7) ∈ primeCoordinates n := by
    rw [hsh]; simp
  have hpair1 := (List.pairwise_cons.mp hpair).2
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
  exact k7_apply hn ha hprim hn0 (by rw [hsh]; try rfl) hfit (by simp [hlen]) (by norm_num) hR

theorem k7h2_of_root37 {n : ℕ} (hn : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) (hc : n.primeFactors.card = 7)
    (h3 : 3 ∣ n) (h5 : ¬ 5 ∣ n) (h7 : 7 ∣ n)
    (hs : ∃ p ∈ ({11, 13, 17, 19, 23, 29} : Finset ℕ), p ∣ n)
    (hR : RangeClosed (10 ^ 21) [(3, n.factorization 3), (7, n.factorization 7)] 11 31 5) :
    n.Pseudoperfect := by
  have hn0 : n ≠ 0 := ho.pos.ne'
  obtain ⟨L2, hsh, h11L⟩ := decode_shape ho h3 h5 h7 hn0
  obtain ⟨p, hpS, hpn⟩ := hs
  have hp29 : p ≤ 29 ∧ 11 ≤ p := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
    omega
  have hpm : (p, n.factorization p) ∈ primeCoordinates n := by
    refine mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨?_, hpn, hn0⟩, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
    rcases hpS with h | h | h | h | h | h <;> subst h <;> norm_num
  have hpL2 : (p, n.factorization p) ∈ L2 := by
    rw [hsh] at hpm
    rcases List.mem_cons.mp hpm with h | h
    · have := (Prod.mk.inj h).1; omega
    · rcases List.mem_cons.mp h with h | h
      · have := (Prod.mk.inj h).1; omega
      · exact h
  have hpair := primeCoordinates_pairwise n
  rw [hsh] at hpair
  have hpair2 := (List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2).2
  cases L2 with
  | nil => simp at hpL2
  | cons x L3 =>
    obtain ⟨q, e⟩ := x
    have hq : q ≤ p := by
      rw [List.pairwise_cons] at hpair2
      rcases List.mem_cons.mp hpL2 with h | h
      · have := (Prod.mk.inj h).1; omega
      · have := hpair2.1 _ h; simp at this; omega
    have hq11 : 11 ≤ q := h11L (q, e) (by simp)
    exact k7_apply2 hn ho ha hprim hc hsh h11L (by omega) hR

theorem k7h2_of_root17 {n : ℕ} (hn : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) (hc : n.primeFactors.card = 7)
    (h3 : 3 ∣ n) (h5 : ¬ 5 ∣ n) (h7 : 7 ∣ n)
    (h1 : n.factorization 3 = 1) (h1113 : 11 ∣ n ∨ 13 ∣ n)
    (hR : RangeClosed (10 ^ 21) [(3, 1), (7, n.factorization 7)] 11 15 5) : n.Pseudoperfect := by
  have hn0 : n ≠ 0 := ho.pos.ne'
  obtain ⟨L2, hsh, h11L⟩ := decode_shape ho h3 h5 h7 hn0
  have hpair := primeCoordinates_pairwise n
  rw [hsh] at hpair
  have hpair2 := (List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2).2
  rw [h1] at hsh
  have hmem : ∀ p, p.Prime → p ∣ n → p ≠ 3 → p ≠ 7 → (p, n.factorization p) ∈ L2 := by
    intro p hp hpn h3' h7'
    have hpm : (p, n.factorization p) ∈ primeCoordinates n :=
      mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩, rfl⟩
    rw [hsh] at hpm
    rcases List.mem_cons.mp hpm with h | h
    · exact absurd (Prod.mk.inj h).1 h3'
    · rcases List.mem_cons.mp h with h | h
      · exact absurd (Prod.mk.inj h).1 h7'
      · exact h
  by_cases h11 : 11 ∣ n
  · have hm := hmem 11 (by norm_num) h11 (by norm_num) (by norm_num)
    obtain ⟨L3, hL2, -⟩ := decode_head hpair2 h11L hm
    rw [hL2] at hsh h11L
    exact k7_apply2 hn ho ha hprim hc hsh h11L (by norm_num) hR
  · have h : 13 ∣ n := h1113.resolve_left h11
    have hm := hmem 13 (by norm_num) h (by norm_num) (by norm_num)
    have hge : ∀ x ∈ L2, 13 ≤ x.1 := by
      intro x hx
      have hxm : x ∈ primeCoordinates n := by
        rw [hsh]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
      have hxp := mem_primeCoordinates.mp hxm
      have hod := primeCoordinates_odd ho hxm
      have h11x := h11L x hx
      have hne : x.1 ≠ 11 := by
        intro hx11
        apply h11
        have := hxp.1
        rw [hx11] at this
        exact Nat.dvd_of_mem_primeFactors this
      obtain ⟨k, hk⟩ := hod
      omega
    obtain ⟨L3, hL2, -⟩ := decode_head hpair2 hge hm
    rw [hL2] at hsh h11L
    exact k7_apply2 hn ho ha hprim hc hsh h11L (by norm_num) hR

theorem k7_pos7 {n : ℕ} (ho : Odd n) (h7 : 7 ∣ n) : 0 < n.factorization 7 :=
  Nat.Prime.factorization_pos_of_dvd (by norm_num) ho.pos.ne' h7

theorem k7h2_step1
    (hA : RangeClosed (10 ^ 21) [(3, 3), (7, 2)] 11 31 5)
    (hB : RangeClosed (10 ^ 21) [(3, 5)] 7 9 6)
    (hC : ∀ a, 9 ≤ a → RangeClosed (10 ^ 21) [(3, a)] 7 9 6) :
    ∀ n : ℕ, n < 10 ^ 21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
      n.primeFactors.card = 7 → 3 ∣ n → ¬ 5 ∣ n → 7 ∣ n →
      (∃ p ∈ ({11, 13, 17, 19, 23, 29} : Finset ℕ), p ∣ n) →
      ((n.factorization 3 = 3 ∧ n.factorization 7 = 2) ∨ n.factorization 3 = 5 ∨
        9 ≤ n.factorization 3) → n.Pseudoperfect := by
  intro n hn ho ha hprim hc h3 h5 h7 hs hcase
  rcases hcase with ⟨h, h'⟩ | h | h
  · exact k7h2_of_root37 hn ho ha hprim hc h3 h5 h7 hs (by rw [h, h']; exact hA)
  · exact k7h2_of_root3 hn ho ha hprim hc h3 h5 h7 (by rw [h]; exact hB)
  · exact k7h2_of_root3 hn ho ha hprim hc h3 h5 h7 (hC _ h)

theorem k7h2_step2
    (hA1 : RangeClosed (10 ^ 21) [(3, 3), (7, 1)] 11 31 5)
    (hA3 : ∀ b, 3 ≤ b → RangeClosed (10 ^ 21) [(3, 3), (7, b)] 11 31 5)
    (hB : RangeClosed (10 ^ 21) [(3, 8)] 7 9 6) :
    ∀ n : ℕ, n < 10 ^ 21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
      n.primeFactors.card = 7 → 3 ∣ n → ¬ 5 ∣ n → 7 ∣ n →
      (∃ p ∈ ({11, 13, 17, 19, 23, 29} : Finset ℕ), p ∣ n) →
      ((n.factorization 3 = 3 ∧ n.factorization 7 ≠ 2) ∨ n.factorization 3 = 8) →
      n.Pseudoperfect := by
  intro n hn ho ha hprim hc h3 h5 h7 hs hcase
  have hp7 := k7_pos7 ho h7
  rcases hcase with ⟨h, h'⟩ | h
  · rcases (by omega : n.factorization 7 = 1 ∨ 3 ≤ n.factorization 7) with h1 | h1
    · exact k7h2_of_root37 hn ho ha hprim hc h3 h5 h7 hs (by rw [h, h1]; exact hA1)
    · exact k7h2_of_root37 hn ho ha hprim hc h3 h5 h7 hs (by rw [h]; exact hA3 _ h1)
  · exact k7h2_of_root3 hn ho ha hprim hc h3 h5 h7 (by rw [h]; exact hB)

theorem k7h2_step3
    (hA : ∀ b, 1 ≤ b → RangeClosed (10 ^ 21) [(3, 1), (7, b)] 11 15 5)
    (hB : RangeClosed (10 ^ 21) [(3, 6)] 7 9 6) :
    ∀ n : ℕ, n < 10 ^ 21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
      n.primeFactors.card = 7 → 3 ∣ n → ¬ 5 ∣ n → 7 ∣ n →
      (∃ p ∈ ({11, 13, 17, 19, 23, 29} : Finset ℕ), p ∣ n) →
      (n.factorization 3 = 1 → 11 ∣ n ∨ 13 ∣ n) →
      (n.factorization 3 = 1 ∨ n.factorization 3 = 6) → n.Pseudoperfect := by
  intro n hn ho ha hprim hc h3 h5 h7 hs h1113 hcase
  have hp7 := k7_pos7 ho h7
  rcases hcase with h | h
  · exact k7h2_of_root17 hn ho ha hprim hc h3 h5 h7 h (h1113 h) (hA _ hp7)
  · exact k7h2_of_root3 hn ho ha hprim hc h3 h5 h7 (by rw [h]; exact hB)

theorem k7h2_step4
    (h2 : RangeClosed (10 ^ 21) [(3, 2)] 7 9 6)
    (h4 : RangeClosed (10 ^ 21) [(3, 4)] 7 9 6)
    (h7 : RangeClosed (10 ^ 21) [(3, 7)] 7 9 6) :
    ∀ n : ℕ, n < 10 ^ 21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
      n.primeFactors.card = 7 → 3 ∣ n → ¬ 5 ∣ n → 7 ∣ n →
      (∃ p ∈ ({11, 13, 17, 19, 23, 29} : Finset ℕ), p ∣ n) →
      (n.factorization 3 = 2 ∨ n.factorization 3 = 4 ∨ n.factorization 3 = 7) →
      n.Pseudoperfect := by
  intro n hn ho ha hprim hc h3 h5 h7' hs hcase
  rcases hcase with h | h | h
  · exact k7h2_of_root3 hn ho ha hprim hc h3 h5 h7' (by rw [h]; exact h2)
  · exact k7h2_of_root3 hn ho ha hprim hc h3 h5 h7' (by rw [h]; exact h4)
  · exact k7h2_of_root3 hn ho ha hprim hc h3 h5 h7' (by rw [h]; exact h7)

/-!
Wave 5: the fast kernel path extended to at most nine remaining primes.
-/

noncomputable def nodeF6 (B K skip : ℕ) := nodeStepF B K 5 skip (nodeF5 B K skip)
noncomputable def nodeF7 (B K skip : ℕ) := nodeStepF B K 6 skip (nodeF6 B K skip)
noncomputable def nodeF8 (B K skip : ℕ) := nodeStepF B K 7 skip (nodeF7 B K skip)

/-- One block, as rangeF but for up to nine further primes. -/
noncomputable def rangeF9 (B K skip r : ℕ) (fs : Coordinates) (q0 stop : ℕ) : Bool :=
  fc (number fs) fun u => fc (divisorSum fs) fun s =>
    match r with
    | 2 => rangeStepF B K 1 skip (nodeF1 B K) fs u s q0 stop
    | 3 => rangeStepF B K 2 skip (nodeF2 B K skip) fs u s q0 stop
    | 4 => rangeStepF B K 3 skip (nodeF3 B K skip) fs u s q0 stop
    | 5 => rangeStepF B K 4 skip (nodeF4 B K skip) fs u s q0 stop
    | 6 => rangeStepF B K 5 skip (nodeF5 B K skip) fs u s q0 stop
    | 7 => rangeStepF B K 6 skip (nodeF6 B K skip) fs u s q0 stop
    | 8 => rangeStepF B K 7 skip (nodeF7 B K skip) fs u s q0 stop
    | 9 => rangeStepF B K 8 skip (nodeF8 B K skip) fs u s q0 stop
    | _ => false

/-- A list of blocks (r, fs, q0, stop), with one sieve for all of them. -/
noncomputable def blocksF9 (B K lg : ℕ) (l : List (ℕ × Coordinates × ℕ × ℕ)) : Bool :=
  fc (sieveMask lg) fun skip =>
    List.rec (motive := fun _ => Bool) true
      (fun b _ ih => rangeF9 B K skip b.1 b.2.1 b.2.2.1 b.2.2.2 && ih) l

theorem rangeF9_sound {B K lg r : ℕ} {fs : Coordinates} {q0 stop : ℕ}
    (h : rangeF9 B K (sieveMask lg) r fs q0 stop = true) : RangeClosed B fs q0 stop r := by
  unfold rangeF9 at h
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
  have c6 : ChildSound B 6 (nodeF6 B K skip) := nodeStepF_sound (by norm_num) c5 hskip
  have c7 : ChildSound B 7 (nodeF7 B K skip) := nodeStepF_sound (by norm_num) c6 hskip
  have c8 : ChildSound B 8 (nodeF8 B K skip) := nodeStepF_sound (by norm_num) c7 hskip
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r
  · cases h
  · cases h
  · exact rangeStepF_sound (r1 := 1) (by norm_num) c1 hskip rfl rfl h
  · exact rangeStepF_sound (r1 := 2) (by norm_num) c2 hskip rfl rfl h
  · exact rangeStepF_sound (r1 := 3) (by norm_num) c3 hskip rfl rfl h
  · exact rangeStepF_sound (r1 := 4) (by norm_num) c4 hskip rfl rfl h
  · exact rangeStepF_sound (r1 := 5) (by norm_num) c5 hskip rfl rfl h
  · exact rangeStepF_sound (r1 := 6) (by norm_num) c6 hskip rfl rfl h
  · exact rangeStepF_sound (r1 := 7) (by norm_num) c7 hskip rfl rfl h
  · exact rangeStepF_sound (r1 := 8) (by norm_num) c8 hskip rfl rfl h
  · cases h

theorem fengine_blocks9 (B K lg : ℕ) (l : List (ℕ × Coordinates × ℕ × ℕ))
    (h : List.rec (motive := fun _ => Bool) true
      (fun b _ ih => rangeF9 B K (sieveMask lg) b.1 b.2.1 b.2.2.1 b.2.2.2 && ih) l = true) :
    BlocksClosed B l := by
  induction l with
  | nil => exact True.intro
  | cons b l ih =>
    have h' : (rangeF9 B K (sieveMask lg) b.1 b.2.1 b.2.2.1 b.2.2.2 &&
        List.rec (motive := fun _ => Bool) true
          (fun b _ ih => rangeF9 B K (sieveMask lg) b.1 b.2.1 b.2.2.1 b.2.2.2 && ih) l)
        = true := h
    rw [Bool.and_eq_true] at h'
    exact ⟨rangeF9_sound h'.1, ih h'.2⟩

theorem blocksF9_sound {B K lg : ℕ} {l : List (ℕ × Coordinates × ℕ × ℕ)}
    (h : blocksF9 B K lg l = true) : BlocksClosed B l := by
  unfold blocksF9 at h
  rw [fc_eq] at h
  exact fengine_blocks9 B K lg l h

/-!
Ten prime factors, three divides n: from a closed search root for the exact exponent of three
to the corresponding case of the split by that exponent.
-/

theorem k10_root {n : ℕ} (hn : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) (hc : n.primeFactors.card = 10)
    (h3 : 3 ∣ n)
    (hR : RangeClosed (10 ^ 21) [(3, n.factorization 3)] 5 (10 ^ 21) 9) : n.Pseudoperfect := by
  have hn0 : n ≠ 0 := ho.pos.ne'
  obtain ⟨L, hsh, h5L⟩ := primeCoordinates_three ho h3
  have hpair := primeCoordinates_pairwise n
  rw [hsh] at hpair
  have hpair1 := (List.pairwise_cons.mp hpair).2
  have hlen : L.length = 9 := by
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

private abbrev CaseRange := RangeClosed (10 ^ 21)
private abbrev CaseNode := NodeClosed (10 ^ 21)

private theorem checkedRange {fs : Coordinates} {r p stop : ℕ}
    (h : blocksF9 (10 ^ 21) 8192 16 [(r, fs, p, stop)] = true) :
    CaseRange fs p stop r :=
  blocksClosed_head (l := []) (blocksF9_sound (K := 8192) (lg := 16) h)


private theorem nextExponent (fs : Coordinates) (q E P r : ℕ)
    (current : CaseNode (fs ++ [(q, E)]) P r)
    (higher : ∀ e, E + 1 ≤ e → CaseNode (fs ++ [(q, e)]) P r) :
    ∀ e, E ≤ e → CaseNode (fs ++ [(q, e)]) P r :=
  nodeClosed_exp_cons (fs := fs) (q := q) (E := E) (P := P) (r := r) current higher

private theorem finalExponent (fs : Coordinates) (q E P r : ℕ)
    (positive : 0 < q) (large : 10 ^ 21 ≤ number fs * q ^ E * tailMinimum P r) :
    ∀ e, E ≤ e → CaseNode (fs ++ [(q, e)]) P r :=
  nodeClosed_exp_of_size (fs := fs) (q := q) (E := E) (P := P) (r := r) positive large

private theorem onePrime (fs : Coordinates) (q r : ℕ) (odd : Odd q)
    (admissible : ∀ e, 0 < e → CaseNode (fs ++ [(q, e)]) (q + 2) r) :
    CaseRange fs q (q + 2) (r + 1) :=
  rangeClosed_single (fs := fs) (q := q) (r := r) odd admissible

private abbrev prefix0 : Coordinates := [(3, 1), (5, 1)]
private abbrev prefix1 : Coordinates := [(3, 1), (5, 1), (13, 1)]
private abbrev prefix2 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (19, 1)]
private abbrev prefix3 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (19, 2)]
private abbrev prefix4 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (19, 3)]
private abbrev prefix5 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (19, 4)]
private abbrev prefix6 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (19, 5)]
private abbrev prefix7 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (19, 6)]
private abbrev prefix8 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (19, 7)]
private abbrev prefix9 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (19, 8)]
private abbrev prefix10 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1)]
private abbrev prefix11 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 1)]
private abbrev prefix12 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 1), (31, 1)]
private abbrev prefix13 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 1), (31, 2)]
private abbrev prefix14 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 1), (31, 3)]
private abbrev prefix15 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 1), (31, 4)]
private abbrev prefix16 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 1), (31, 5)]
private abbrev prefix17 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 1), (31, 6)]
private abbrev prefix18 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 1), (37, 1)]
private abbrev prefix19 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 1), (37, 2)]
private abbrev prefix20 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 1), (37, 3)]
private abbrev prefix21 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 1), (37, 4)]
private abbrev prefix22 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 1), (37, 5)]
private abbrev prefix23 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 1), (37, 6)]
private abbrev prefix24 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 1), (41, 1)]
private abbrev prefix25 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 1), (41, 1), (47, 1)]
private abbrev prefix26 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 1), (41, 1), (47, 2)]
private abbrev prefix27 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 1), (41, 1), (47, 3)]
private abbrev prefix28 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 1), (41, 1), (47, 4)]
private abbrev prefix29 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 1), (41, 1), (47, 5)]
private abbrev prefix30 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 1), (41, 2)]
private abbrev prefix31 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 1), (41, 3)]
private abbrev prefix32 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 1), (41, 4)]
private abbrev prefix33 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 1), (41, 5)]
private abbrev prefix34 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 1), (43, 1)]
private abbrev prefix35 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 1), (43, 2)]
private abbrev prefix36 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 1), (43, 3)]
private abbrev prefix37 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 1), (43, 4)]
private abbrev prefix38 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 1), (43, 5)]
private abbrev prefix39 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 1), (47, 1)]
private abbrev prefix40 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 1), (47, 2)]
private abbrev prefix41 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 1), (47, 3)]
private abbrev prefix42 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 1), (47, 4)]
private abbrev prefix43 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 1), (47, 5)]
private abbrev prefix44 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 2)]
private abbrev prefix45 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 3)]
private abbrev prefix46 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 4)]
private abbrev prefix47 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 5)]
private abbrev prefix48 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 6)]
private abbrev prefix49 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (23, 7)]
private abbrev prefix50 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (31, 1)]
private abbrev prefix51 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (31, 2)]
private abbrev prefix52 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (31, 3)]
private abbrev prefix53 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (31, 4)]
private abbrev prefix54 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (31, 5)]
private abbrev prefix55 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 1), (31, 6)]
private abbrev prefix56 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 2)]
private abbrev prefix57 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 3)]
private abbrev prefix58 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 4)]
private abbrev prefix59 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 5)]
private abbrev prefix60 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 6)]
private abbrev prefix61 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 7)]
private abbrev prefix62 : Coordinates := [(3, 1), (5, 1), (13, 1), (17, 8)]
private abbrev prefix63 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1)]
private abbrev prefix64 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1)]
private abbrev prefix65 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (29, 1)]
private abbrev prefix66 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (29, 2)]
private abbrev prefix67 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (29, 3)]
private abbrev prefix68 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (29, 4)]
private abbrev prefix69 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (29, 5)]
private abbrev prefix70 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (29, 6)]
private abbrev prefix71 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1)]
private abbrev prefix72 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1), (43, 1)]
private abbrev prefix73 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1), (43, 2)]
private abbrev prefix74 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1), (43, 3)]
private abbrev prefix75 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1), (43, 4)]
private abbrev prefix76 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1), (43, 5)]
private abbrev prefix77 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1), (47, 1)]
private abbrev prefix78 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1), (47, 2)]
private abbrev prefix79 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1), (47, 3)]
private abbrev prefix80 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1), (47, 4)]
private abbrev prefix81 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1), (47, 5)]
private abbrev prefix82 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 2)]
private abbrev prefix83 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 3)]
private abbrev prefix84 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 4)]
private abbrev prefix85 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 5)]
private abbrev prefix86 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 6)]
private abbrev prefix87 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (41, 1)]
private abbrev prefix88 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (41, 1), (61, 1)]
private abbrev prefix89 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (41, 1), (61, 1), (67, 1)]
private abbrev prefix90 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (41, 1), (61, 1), (67, 2)]
private abbrev prefix91 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (41, 1), (61, 1), (67, 3)]
private abbrev prefix92 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (41, 1), (61, 1), (67, 4)]
private abbrev prefix93 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (41, 1), (61, 2)]
private abbrev prefix94 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (41, 1), (61, 3)]
private abbrev prefix95 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (41, 1), (61, 4)]
private abbrev prefix96 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (41, 1), (61, 5)]
private abbrev prefix97 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (41, 2)]
private abbrev prefix98 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (41, 3)]
private abbrev prefix99 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (41, 4)]
private abbrev prefix100 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (41, 5)]
private abbrev prefix101 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (43, 1)]
private abbrev prefix102 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (43, 2)]
private abbrev prefix103 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (43, 3)]
private abbrev prefix104 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (43, 4)]
private abbrev prefix105 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (43, 5)]
private abbrev prefix106 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 2)]
private abbrev prefix107 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 3)]
private abbrev prefix108 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 4)]
private abbrev prefix109 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 5)]
private abbrev prefix110 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 6)]
private abbrev prefix111 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 7)]
private abbrev prefix112 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (29, 1)]
private abbrev prefix113 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (29, 2)]
private abbrev prefix114 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (29, 3)]
private abbrev prefix115 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (29, 4)]
private abbrev prefix116 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (29, 5)]
private abbrev prefix117 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (29, 6)]
private abbrev prefix118 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 1)]
private abbrev prefix119 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 2)]
private abbrev prefix120 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 3)]
private abbrev prefix121 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 4)]
private abbrev prefix122 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 5)]
private abbrev prefix123 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 1), (31, 6)]
private abbrev prefix124 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 2)]
private abbrev prefix125 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 2), (23, 1)]
private abbrev prefix126 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 2), (23, 2)]
private abbrev prefix127 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 2), (23, 3)]
private abbrev prefix128 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 2), (23, 4)]
private abbrev prefix129 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 2), (23, 5)]
private abbrev prefix130 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 2), (23, 6)]
private abbrev prefix131 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 3)]
private abbrev prefix132 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 4)]
private abbrev prefix133 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 5)]
private abbrev prefix134 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 6)]
private abbrev prefix135 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 7)]
private abbrev prefix136 : Coordinates := [(3, 1), (5, 1), (13, 1), (19, 8)]
private abbrev prefix137 : Coordinates := [(3, 1), (5, 1), (13, 1), (23, 1)]
private abbrev prefix138 : Coordinates := [(3, 1), (5, 1), (13, 1), (23, 1), (29, 1)]
private abbrev prefix139 : Coordinates := [(3, 1), (5, 1), (13, 1), (23, 1), (29, 2)]
private abbrev prefix140 : Coordinates := [(3, 1), (5, 1), (13, 1), (23, 1), (29, 3)]
private abbrev prefix141 : Coordinates := [(3, 1), (5, 1), (13, 1), (23, 1), (29, 4)]
private abbrev prefix142 : Coordinates := [(3, 1), (5, 1), (13, 1), (23, 1), (29, 5)]
private abbrev prefix143 : Coordinates := [(3, 1), (5, 1), (13, 1), (23, 1), (29, 6)]
private abbrev prefix144 : Coordinates := [(3, 1), (5, 1), (13, 1), (23, 2)]
private abbrev prefix145 : Coordinates := [(3, 1), (5, 1), (13, 1), (23, 3)]
private abbrev prefix146 : Coordinates := [(3, 1), (5, 1), (13, 1), (23, 4)]
private abbrev prefix147 : Coordinates := [(3, 1), (5, 1), (13, 1), (23, 5)]
private abbrev prefix148 : Coordinates := [(3, 1), (5, 1), (13, 1), (23, 6)]
private abbrev prefix149 : Coordinates := [(3, 1), (5, 1), (13, 1), (23, 7)]
private abbrev prefix150 : Coordinates := [(3, 1), (5, 1), (13, 2)]
private abbrev prefix151 : Coordinates := [(3, 1), (5, 1), (13, 2), (17, 1)]
private abbrev prefix152 : Coordinates := [(3, 1), (5, 1), (13, 2), (17, 2)]
private abbrev prefix153 : Coordinates := [(3, 1), (5, 1), (13, 2), (17, 3)]
private abbrev prefix154 : Coordinates := [(3, 1), (5, 1), (13, 2), (17, 4)]
private abbrev prefix155 : Coordinates := [(3, 1), (5, 1), (13, 2), (17, 5)]
private abbrev prefix156 : Coordinates := [(3, 1), (5, 1), (13, 2), (17, 6)]
private abbrev prefix157 : Coordinates := [(3, 1), (5, 1), (13, 2), (17, 7)]
private abbrev prefix158 : Coordinates := [(3, 1), (5, 1), (13, 2), (19, 1)]
private abbrev prefix159 : Coordinates := [(3, 1), (5, 1), (13, 2), (19, 1), (23, 1)]
private abbrev prefix160 : Coordinates := [(3, 1), (5, 1), (13, 2), (19, 1), (23, 2)]
private abbrev prefix161 : Coordinates := [(3, 1), (5, 1), (13, 2), (19, 1), (23, 3)]
private abbrev prefix162 : Coordinates := [(3, 1), (5, 1), (13, 2), (19, 1), (23, 4)]
private abbrev prefix163 : Coordinates := [(3, 1), (5, 1), (13, 2), (19, 1), (23, 5)]
private abbrev prefix164 : Coordinates := [(3, 1), (5, 1), (13, 2), (19, 1), (23, 6)]
private abbrev prefix165 : Coordinates := [(3, 1), (5, 1), (13, 2), (19, 1), (29, 1)]
private abbrev prefix166 : Coordinates := [(3, 1), (5, 1), (13, 2), (19, 1), (29, 2)]
private abbrev prefix167 : Coordinates := [(3, 1), (5, 1), (13, 2), (19, 1), (29, 3)]
private abbrev prefix168 : Coordinates := [(3, 1), (5, 1), (13, 2), (19, 1), (29, 4)]
private abbrev prefix169 : Coordinates := [(3, 1), (5, 1), (13, 2), (19, 1), (29, 5)]
private abbrev prefix170 : Coordinates := [(3, 1), (5, 1), (13, 2), (19, 2)]
private abbrev prefix171 : Coordinates := [(3, 1), (5, 1), (13, 2), (19, 3)]
private abbrev prefix172 : Coordinates := [(3, 1), (5, 1), (13, 2), (19, 4)]
private abbrev prefix173 : Coordinates := [(3, 1), (5, 1), (13, 2), (19, 5)]
private abbrev prefix174 : Coordinates := [(3, 1), (5, 1), (13, 2), (19, 6)]
private abbrev prefix175 : Coordinates := [(3, 1), (5, 1), (13, 2), (19, 7)]
private abbrev prefix176 : Coordinates := [(3, 1), (5, 1), (13, 2), (23, 1)]
private abbrev prefix177 : Coordinates := [(3, 1), (5, 1), (13, 2), (23, 2)]
private abbrev prefix178 : Coordinates := [(3, 1), (5, 1), (13, 2), (23, 3)]
private abbrev prefix179 : Coordinates := [(3, 1), (5, 1), (13, 2), (23, 4)]
private abbrev prefix180 : Coordinates := [(3, 1), (5, 1), (13, 2), (23, 5)]
private abbrev prefix181 : Coordinates := [(3, 1), (5, 1), (13, 2), (23, 6)]
private abbrev prefix182 : Coordinates := [(3, 1), (5, 1), (13, 3)]
private abbrev prefix183 : Coordinates := [(3, 1), (5, 1), (13, 3), (19, 1)]
private abbrev prefix184 : Coordinates := [(3, 1), (5, 1), (13, 3), (19, 2)]
private abbrev prefix185 : Coordinates := [(3, 1), (5, 1), (13, 3), (19, 3)]
private abbrev prefix186 : Coordinates := [(3, 1), (5, 1), (13, 3), (19, 4)]
private abbrev prefix187 : Coordinates := [(3, 1), (5, 1), (13, 3), (19, 5)]
private abbrev prefix188 : Coordinates := [(3, 1), (5, 1), (13, 3), (19, 6)]
private abbrev prefix189 : Coordinates := [(3, 1), (5, 1), (13, 4)]
private abbrev prefix190 : Coordinates := [(3, 1), (5, 1), (13, 5)]
private abbrev prefix191 : Coordinates := [(3, 1), (5, 1), (13, 6)]
private abbrev prefix192 : Coordinates := [(3, 1), (5, 1), (13, 7)]
private abbrev prefix193 : Coordinates := [(3, 1), (5, 1), (13, 8)]
private abbrev prefix194 : Coordinates := [(3, 1), (5, 1), (13, 9)]
private abbrev prefix195 : Coordinates := [(3, 1), (5, 1), (17, 1), (19, 1)]
private abbrev prefix196 : Coordinates := [(3, 1), (5, 1), (17, 1), (19, 1), (23, 1)]
private abbrev prefix197 : Coordinates := [(3, 1), (5, 1), (17, 1), (19, 1), (23, 1), (29, 1)]
private abbrev prefix198 : Coordinates := [(3, 1), (5, 1), (17, 1), (19, 1), (23, 1), (29, 2)]
private abbrev prefix199 : Coordinates := [(3, 1), (5, 1), (17, 1), (19, 1), (23, 1), (29, 3)]
private abbrev prefix200 : Coordinates := [(3, 1), (5, 1), (17, 1), (19, 1), (23, 1), (29, 4)]
private abbrev prefix201 : Coordinates := [(3, 1), (5, 1), (17, 1), (19, 1), (23, 1), (29, 5)]
private abbrev prefix202 : Coordinates := [(3, 1), (5, 1), (17, 1), (19, 1), (23, 1), (29, 6)]
private abbrev prefix203 : Coordinates := [(3, 1), (5, 1), (17, 1), (19, 1), (23, 2)]
private abbrev prefix204 : Coordinates := [(3, 1), (5, 1), (17, 1), (19, 1), (23, 3)]
private abbrev prefix205 : Coordinates := [(3, 1), (5, 1), (17, 1), (19, 1), (23, 4)]
private abbrev prefix206 : Coordinates := [(3, 1), (5, 1), (17, 1), (19, 1), (23, 5)]
private abbrev prefix207 : Coordinates := [(3, 1), (5, 1), (17, 1), (19, 1), (23, 6)]
private abbrev prefix208 : Coordinates := [(3, 1), (5, 1), (17, 1), (19, 1), (23, 7)]
private abbrev prefix209 : Coordinates := [(3, 1), (5, 1), (17, 1), (19, 2)]
private abbrev prefix210 : Coordinates := [(3, 1), (5, 1), (17, 1), (19, 3)]
private abbrev prefix211 : Coordinates := [(3, 1), (5, 1), (17, 1), (19, 4)]
private abbrev prefix212 : Coordinates := [(3, 1), (5, 1), (17, 1), (19, 5)]
private abbrev prefix213 : Coordinates := [(3, 1), (5, 1), (17, 1), (19, 6)]
private abbrev prefix214 : Coordinates := [(3, 1), (5, 1), (17, 1), (19, 7)]
private abbrev prefix215 : Coordinates := [(3, 1), (5, 1), (17, 1)]
private abbrev prefix216 : Coordinates := [(3, 1), (5, 1), (17, 2), (19, 1)]
private abbrev prefix217 : Coordinates := [(3, 1), (5, 1), (17, 2), (19, 1), (23, 1)]
private abbrev prefix218 : Coordinates := [(3, 1), (5, 1), (17, 2), (19, 1), (23, 2)]
private abbrev prefix219 : Coordinates := [(3, 1), (5, 1), (17, 2), (19, 1), (23, 3)]
private abbrev prefix220 : Coordinates := [(3, 1), (5, 1), (17, 2), (19, 1), (23, 4)]
private abbrev prefix221 : Coordinates := [(3, 1), (5, 1), (17, 2), (19, 1), (23, 5)]
private abbrev prefix222 : Coordinates := [(3, 1), (5, 1), (17, 2), (19, 1), (23, 6)]
private abbrev prefix223 : Coordinates := [(3, 1), (5, 1), (17, 2), (19, 2)]
private abbrev prefix224 : Coordinates := [(3, 1), (5, 1), (17, 2), (19, 3)]
private abbrev prefix225 : Coordinates := [(3, 1), (5, 1), (17, 2), (19, 4)]
private abbrev prefix226 : Coordinates := [(3, 1), (5, 1), (17, 2), (19, 5)]
private abbrev prefix227 : Coordinates := [(3, 1), (5, 1), (17, 2), (19, 6)]
private abbrev prefix228 : Coordinates := [(3, 1), (5, 1), (17, 2)]
private abbrev prefix229 : Coordinates := [(3, 1), (5, 1), (17, 3)]
private abbrev prefix230 : Coordinates := [(3, 1), (5, 1), (17, 4)]
private abbrev prefix231 : Coordinates := [(3, 1), (5, 1), (17, 5)]
private abbrev prefix232 : Coordinates := [(3, 1), (5, 1), (17, 6)]
private abbrev prefix233 : Coordinates := [(3, 1), (5, 1), (17, 7)]
private abbrev prefix234 : Coordinates := [(3, 1), (5, 1), (17, 8)]
private abbrev prefix235 : Coordinates := [(3, 1), (5, 2), (7, 1)]
private abbrev prefix236 : Coordinates := [(3, 1), (5, 2), (7, 1), (37, 1)]
private abbrev prefix237 : Coordinates := [(3, 1), (5, 2), (7, 1), (37, 1), (43, 1)]
private abbrev prefix238 : Coordinates := [(3, 1), (5, 2), (7, 1), (37, 1), (43, 2)]
private abbrev prefix239 : Coordinates := [(3, 1), (5, 2), (7, 1), (37, 1), (43, 3)]
private abbrev prefix240 : Coordinates := [(3, 1), (5, 2), (7, 1), (37, 1), (43, 4)]
private abbrev prefix241 : Coordinates := [(3, 1), (5, 2), (7, 1), (37, 1), (43, 5)]
private abbrev prefix242 : Coordinates := [(3, 1), (5, 2), (7, 1), (37, 1), (61, 1)]
private abbrev prefix243 : Coordinates := [(3, 1), (5, 2), (7, 1), (37, 1), (61, 2)]
private abbrev prefix244 : Coordinates := [(3, 1), (5, 2), (7, 1), (37, 1), (61, 3)]
private abbrev prefix245 : Coordinates := [(3, 1), (5, 2), (7, 1), (37, 1), (61, 4)]
private abbrev prefix246 : Coordinates := [(3, 1), (5, 2), (7, 1), (37, 2)]
private abbrev prefix247 : Coordinates := [(3, 1), (5, 2), (7, 1), (37, 3)]
private abbrev prefix248 : Coordinates := [(3, 1), (5, 2), (7, 1), (37, 4)]
private abbrev prefix249 : Coordinates := [(3, 1), (5, 2), (7, 1), (37, 5)]
private abbrev prefix250 : Coordinates := [(3, 1), (5, 2), (7, 1), (43, 1)]
private abbrev prefix251 : Coordinates := [(3, 1), (5, 2), (7, 1), (43, 1), (61, 1)]
private abbrev prefix252 : Coordinates := [(3, 1), (5, 2), (7, 1), (43, 1), (61, 2)]
private abbrev prefix253 : Coordinates := [(3, 1), (5, 2), (7, 1), (43, 1), (61, 3)]
private abbrev prefix254 : Coordinates := [(3, 1), (5, 2), (7, 1), (43, 1), (61, 4)]
private abbrev prefix255 : Coordinates := [(3, 1), (5, 2), (7, 1), (43, 2)]
private abbrev prefix256 : Coordinates := [(3, 1), (5, 2), (7, 1), (43, 3)]
private abbrev prefix257 : Coordinates := [(3, 1), (5, 2), (7, 1), (43, 4)]
private abbrev prefix258 : Coordinates := [(3, 1), (5, 2), (7, 2)]
private abbrev prefix259 : Coordinates := [(3, 1), (5, 2), (7, 3)]
private abbrev prefix260 : Coordinates := [(3, 1), (5, 2), (7, 4)]
private abbrev prefix261 : Coordinates := [(3, 1), (5, 2), (7, 5)]
private abbrev prefix262 : Coordinates := [(3, 1), (5, 2), (7, 6)]
private abbrev prefix263 : Coordinates := [(3, 1), (5, 2), (7, 7)]
private abbrev prefix264 : Coordinates := [(3, 1), (5, 2), (7, 8)]
private abbrev prefix265 : Coordinates := [(3, 1), (5, 2), (7, 9)]
private abbrev prefix266 : Coordinates := [(3, 1), (5, 2), (7, 10)]
private abbrev prefix267 : Coordinates := [(3, 1), (5, 2), (7, 11)]
private abbrev prefix268 : Coordinates := [(3, 1), (5, 2), (7, 12)]
private abbrev prefix269 : Coordinates := [(3, 1), (5, 2), (7, 13)]
private abbrev prefix270 : Coordinates := [(3, 1), (5, 2)]
private abbrev prefix271 : Coordinates := [(3, 1), (5, 2), (11, 1)]
private abbrev prefix272 : Coordinates := [(3, 1), (5, 2), (11, 2)]
private abbrev prefix273 : Coordinates := [(3, 1), (5, 2), (11, 3)]
private abbrev prefix274 : Coordinates := [(3, 1), (5, 2), (11, 4)]
private abbrev prefix275 : Coordinates := [(3, 1), (5, 2), (11, 5)]
private abbrev prefix276 : Coordinates := [(3, 1), (5, 2), (11, 6)]
private abbrev prefix277 : Coordinates := [(3, 1), (5, 2), (11, 7)]
private abbrev prefix278 : Coordinates := [(3, 1), (5, 2), (11, 8)]
private abbrev prefix279 : Coordinates := [(3, 1), (5, 2), (11, 9)]
private abbrev prefix280 : Coordinates := [(3, 1), (5, 2), (13, 1)]
private abbrev prefix281 : Coordinates := [(3, 1), (5, 2), (13, 1), (17, 1)]
private abbrev prefix282 : Coordinates := [(3, 1), (5, 2), (13, 1), (17, 1), (23, 1)]
private abbrev prefix283 : Coordinates := [(3, 1), (5, 2), (13, 1), (17, 1), (23, 1), (71, 1)]
private abbrev prefix284 : Coordinates := [(3, 1), (5, 2), (13, 1), (17, 1), (23, 1), (71, 2)]
private abbrev prefix285 : Coordinates := [(3, 1), (5, 2), (13, 1), (17, 1), (23, 1), (71, 3)]
private abbrev prefix286 : Coordinates := [(3, 1), (5, 2), (13, 1), (17, 1), (23, 1), (71, 4)]
private abbrev prefix287 : Coordinates := [(3, 1), (5, 2), (13, 1), (17, 1), (23, 1), (73, 1)]
private abbrev prefix288 : Coordinates := [(3, 1), (5, 2), (13, 1), (17, 1), (23, 1), (73, 2)]
private abbrev prefix289 : Coordinates := [(3, 1), (5, 2), (13, 1), (17, 1), (23, 1), (73, 3)]
private abbrev prefix290 : Coordinates := [(3, 1), (5, 2), (13, 1), (17, 1), (23, 1), (73, 4)]
private abbrev prefix291 : Coordinates := [(3, 1), (5, 2), (13, 1), (17, 1), (23, 2)]
private abbrev prefix292 : Coordinates := [(3, 1), (5, 2), (13, 1), (17, 1), (23, 3)]
private abbrev prefix293 : Coordinates := [(3, 1), (5, 2), (13, 1), (17, 1), (23, 4)]
private abbrev prefix294 : Coordinates := [(3, 1), (5, 2), (13, 1), (17, 1), (23, 5)]
private abbrev prefix295 : Coordinates := [(3, 1), (5, 2), (13, 1), (17, 1), (23, 6)]
private abbrev prefix296 : Coordinates := [(3, 1), (5, 2), (13, 1), (17, 1), (37, 1)]
private abbrev prefix297 : Coordinates := [(3, 1), (5, 2), (13, 1), (17, 1), (37, 2)]
private abbrev prefix298 : Coordinates := [(3, 1), (5, 2), (13, 1), (17, 1), (37, 3)]
private abbrev prefix299 : Coordinates := [(3, 1), (5, 2), (13, 1), (17, 1), (37, 4)]
private abbrev prefix300 : Coordinates := [(3, 1), (5, 2), (13, 1), (17, 1), (37, 5)]
private abbrev prefix301 : Coordinates := [(3, 1), (5, 2), (13, 1), (17, 1), (41, 1)]
private abbrev prefix302 : Coordinates := [(3, 1), (5, 2), (13, 1), (17, 1), (41, 2)]
private abbrev prefix303 : Coordinates := [(3, 1), (5, 2), (13, 1), (17, 1), (41, 3)]
private abbrev prefix304 : Coordinates := [(3, 1), (5, 2), (13, 1), (17, 1), (41, 4)]
private abbrev prefix305 : Coordinates := [(3, 1), (5, 2), (13, 1), (17, 1), (41, 5)]
private abbrev prefix306 : Coordinates := [(3, 1), (5, 2), (13, 1), (17, 2)]
private abbrev prefix307 : Coordinates := [(3, 1), (5, 2), (13, 1), (17, 3)]
private abbrev prefix308 : Coordinates := [(3, 1), (5, 2), (13, 1), (17, 4)]
private abbrev prefix309 : Coordinates := [(3, 1), (5, 2), (13, 1), (17, 5)]
private abbrev prefix310 : Coordinates := [(3, 1), (5, 2), (13, 1), (17, 6)]
private abbrev prefix311 : Coordinates := [(3, 1), (5, 2), (13, 1), (17, 7)]
private abbrev prefix312 : Coordinates := [(3, 1), (5, 2), (13, 1), (19, 1)]
private abbrev prefix313 : Coordinates := [(3, 1), (5, 2), (13, 1), (19, 2)]
private abbrev prefix314 : Coordinates := [(3, 1), (5, 2), (13, 1), (19, 3)]
private abbrev prefix315 : Coordinates := [(3, 1), (5, 2), (13, 1), (19, 4)]
private abbrev prefix316 : Coordinates := [(3, 1), (5, 2), (13, 1), (19, 5)]
private abbrev prefix317 : Coordinates := [(3, 1), (5, 2), (13, 1), (19, 6)]
private abbrev prefix318 : Coordinates := [(3, 1), (5, 2), (13, 1), (19, 7)]
private abbrev prefix319 : Coordinates := [(3, 1), (5, 2), (13, 1), (23, 1)]
private abbrev prefix320 : Coordinates := [(3, 1), (5, 2), (13, 1), (23, 2)]
private abbrev prefix321 : Coordinates := [(3, 1), (5, 2), (13, 1), (23, 3)]
private abbrev prefix322 : Coordinates := [(3, 1), (5, 2), (13, 1), (23, 4)]
private abbrev prefix323 : Coordinates := [(3, 1), (5, 2), (13, 1), (23, 5)]
private abbrev prefix324 : Coordinates := [(3, 1), (5, 2), (13, 1), (23, 6)]
private abbrev prefix325 : Coordinates := [(3, 1), (5, 2), (13, 2)]
private abbrev prefix326 : Coordinates := [(3, 1), (5, 2), (13, 2), (17, 1)]
private abbrev prefix327 : Coordinates := [(3, 1), (5, 2), (13, 2), (17, 2)]
private abbrev prefix328 : Coordinates := [(3, 1), (5, 2), (13, 2), (17, 3)]
private abbrev prefix329 : Coordinates := [(3, 1), (5, 2), (13, 2), (17, 4)]
private abbrev prefix330 : Coordinates := [(3, 1), (5, 2), (13, 2), (17, 5)]
private abbrev prefix331 : Coordinates := [(3, 1), (5, 2), (13, 2), (17, 6)]
private abbrev prefix332 : Coordinates := [(3, 1), (5, 2), (13, 2), (17, 7)]
private abbrev prefix333 : Coordinates := [(3, 1), (5, 2), (13, 3)]
private abbrev prefix334 : Coordinates := [(3, 1), (5, 2), (13, 4)]
private abbrev prefix335 : Coordinates := [(3, 1), (5, 2), (13, 5)]
private abbrev prefix336 : Coordinates := [(3, 1), (5, 2), (13, 6)]
private abbrev prefix337 : Coordinates := [(3, 1), (5, 2), (13, 7)]
private abbrev prefix338 : Coordinates := [(3, 1), (5, 2), (13, 8)]
private abbrev prefix339 : Coordinates := [(3, 1), (5, 2), (17, 1)]
private abbrev prefix340 : Coordinates := [(3, 1), (5, 2), (17, 2)]
private abbrev prefix341 : Coordinates := [(3, 1), (5, 2), (17, 3)]
private abbrev prefix342 : Coordinates := [(3, 1), (5, 2), (17, 4)]
private abbrev prefix343 : Coordinates := [(3, 1), (5, 2), (17, 5)]
private abbrev prefix344 : Coordinates := [(3, 1), (5, 2), (17, 6)]
private abbrev prefix345 : Coordinates := [(3, 1), (5, 2), (17, 7)]
private abbrev prefix346 : Coordinates := [(3, 1), (5, 3)]
private abbrev prefix347 : Coordinates := [(3, 1), (5, 3), (17, 1)]
private abbrev prefix348 : Coordinates := [(3, 1), (5, 3), (17, 2)]
private abbrev prefix349 : Coordinates := [(3, 1), (5, 3), (17, 3)]
private abbrev prefix350 : Coordinates := [(3, 1), (5, 3), (17, 4)]
private abbrev prefix351 : Coordinates := [(3, 1), (5, 3), (17, 5)]
private abbrev prefix352 : Coordinates := [(3, 1), (5, 3), (17, 6)]
private abbrev prefix353 : Coordinates := [(3, 1), (5, 3), (17, 7)]
private abbrev prefix354 : Coordinates := [(3, 1), (5, 4), (7, 1)]
private abbrev prefix355 : Coordinates := [(3, 1), (5, 4), (7, 2)]
private abbrev prefix356 : Coordinates := [(3, 1), (5, 4), (7, 3)]
private abbrev prefix357 : Coordinates := [(3, 1), (5, 4), (7, 4)]
private abbrev prefix358 : Coordinates := [(3, 1), (5, 4), (7, 5)]
private abbrev prefix359 : Coordinates := [(3, 1), (5, 4), (7, 6)]
private abbrev prefix360 : Coordinates := [(3, 1), (5, 4), (7, 7)]
private abbrev prefix361 : Coordinates := [(3, 1), (5, 4), (7, 8)]
private abbrev prefix362 : Coordinates := [(3, 1), (5, 4), (7, 9)]
private abbrev prefix363 : Coordinates := [(3, 1), (5, 4), (7, 10)]
private abbrev prefix364 : Coordinates := [(3, 1), (5, 4), (7, 11)]
private abbrev prefix365 : Coordinates := [(3, 1), (5, 4)]
private abbrev prefix366 : Coordinates := [(3, 1), (5, 4), (13, 1)]
private abbrev prefix367 : Coordinates := [(3, 1), (5, 4), (13, 1), (17, 1)]
private abbrev prefix368 : Coordinates := [(3, 1), (5, 4), (13, 1), (17, 2)]
private abbrev prefix369 : Coordinates := [(3, 1), (5, 4), (13, 1), (17, 3)]
private abbrev prefix370 : Coordinates := [(3, 1), (5, 4), (13, 1), (17, 4)]
private abbrev prefix371 : Coordinates := [(3, 1), (5, 4), (13, 1), (17, 5)]
private abbrev prefix372 : Coordinates := [(3, 1), (5, 4), (13, 1), (17, 6)]
private abbrev prefix373 : Coordinates := [(3, 1), (5, 4), (13, 1), (23, 1)]
private abbrev prefix374 : Coordinates := [(3, 1), (5, 4), (13, 1), (23, 2)]
private abbrev prefix375 : Coordinates := [(3, 1), (5, 4), (13, 1), (23, 3)]
private abbrev prefix376 : Coordinates := [(3, 1), (5, 4), (13, 1), (23, 4)]
private abbrev prefix377 : Coordinates := [(3, 1), (5, 4), (13, 1), (23, 5)]
private abbrev prefix378 : Coordinates := [(3, 1), (5, 4), (13, 2)]
private abbrev prefix379 : Coordinates := [(3, 1), (5, 4), (13, 3)]
private abbrev prefix380 : Coordinates := [(3, 1), (5, 4), (13, 4)]
private abbrev prefix381 : Coordinates := [(3, 1), (5, 4), (13, 5)]
private abbrev prefix382 : Coordinates := [(3, 1), (5, 4), (13, 6)]
private abbrev prefix383 : Coordinates := [(3, 1), (5, 4), (13, 7)]
private abbrev prefix384 : Coordinates := [(3, 1), (5, 5)]
private abbrev prefix385 : Coordinates := [(3, 1), (5, 6)]
private abbrev prefix386 : Coordinates := [(3, 1), (5, 7)]
private abbrev prefix387 : Coordinates := [(3, 1), (5, 8)]
private abbrev prefix388 : Coordinates := [(3, 1), (5, 9)]
private abbrev prefix389 : Coordinates := [(3, 1), (5, 10)]
private abbrev prefix390 : Coordinates := [(3, 1), (5, 11)]
private abbrev prefix391 : Coordinates := [(3, 1), (5, 12)]
private abbrev prefix392 : Coordinates := [(3, 1), (5, 13)]
private abbrev prefix393 : Coordinates := [(3, 1), (5, 14)]
private abbrev prefix394 : Coordinates := [(3, 1), (5, 15)]
private abbrev prefix395 : Coordinates := [(3, 1), (5, 16)]
private abbrev prefix396 : Coordinates := [(3, 1)]
private abbrev prefix397 : Coordinates := [(3, 1), (7, 1)]
private abbrev prefix398 : Coordinates := [(3, 1), (7, 1), (11, 1), (13, 1)]
private abbrev prefix399 : Coordinates := [(3, 1), (7, 1), (11, 1), (13, 2)]
private abbrev prefix400 : Coordinates := [(3, 1), (7, 1), (11, 1), (13, 2), (17, 1)]
private abbrev prefix401 : Coordinates := [(3, 1), (7, 1), (11, 1), (13, 2), (17, 2)]
private abbrev prefix402 : Coordinates := [(3, 1), (7, 1), (11, 1), (13, 2), (17, 3)]
private abbrev prefix403 : Coordinates := [(3, 1), (7, 1), (11, 1), (13, 2), (17, 4)]
private abbrev prefix404 : Coordinates := [(3, 1), (7, 1), (11, 1), (13, 2), (17, 5)]
private abbrev prefix405 : Coordinates := [(3, 1), (7, 1), (11, 1), (13, 2), (17, 6)]
private abbrev prefix406 : Coordinates := [(3, 1), (7, 1), (11, 1), (13, 2), (17, 7)]
private abbrev prefix407 : Coordinates := [(3, 1), (7, 1), (11, 1), (13, 2), (19, 1)]
private abbrev prefix408 : Coordinates := [(3, 1), (7, 1), (11, 1), (13, 2), (19, 2)]
private abbrev prefix409 : Coordinates := [(3, 1), (7, 1), (11, 1), (13, 2), (19, 3)]
private abbrev prefix410 : Coordinates := [(3, 1), (7, 1), (11, 1), (13, 2), (19, 4)]
private abbrev prefix411 : Coordinates := [(3, 1), (7, 1), (11, 1), (13, 2), (19, 5)]
private abbrev prefix412 : Coordinates := [(3, 1), (7, 1), (11, 1), (13, 2), (19, 6)]
private abbrev prefix413 : Coordinates := [(3, 1), (7, 1), (11, 1), (13, 2), (19, 7)]
private abbrev prefix414 : Coordinates := [(3, 1), (7, 1), (11, 1), (13, 3)]
private abbrev prefix415 : Coordinates := [(3, 1), (7, 1), (11, 1), (13, 4)]
private abbrev prefix416 : Coordinates := [(3, 1), (7, 1), (11, 1), (13, 5)]
private abbrev prefix417 : Coordinates := [(3, 1), (7, 1), (11, 1), (13, 6)]
private abbrev prefix418 : Coordinates := [(3, 1), (7, 1), (11, 1), (13, 7)]
private abbrev prefix419 : Coordinates := [(3, 1), (7, 1), (11, 1), (13, 8)]
private abbrev prefix420 : Coordinates := [(3, 1), (7, 1), (11, 1), (13, 9)]
private abbrev prefix421 : Coordinates := [(3, 1), (7, 1), (11, 1)]
private abbrev prefix422 : Coordinates := [(3, 1), (7, 1), (11, 1), (17, 1), (19, 1)]
private abbrev prefix423 : Coordinates := [(3, 1), (7, 1), (11, 1), (17, 1), (19, 1), (23, 1)]
private abbrev prefix424 : Coordinates := [(3, 1), (7, 1), (11, 1), (17, 1), (19, 1), (23, 1), (31, 1)]
private abbrev prefix425 : Coordinates := [(3, 1), (7, 1), (11, 1), (17, 1), (19, 1), (23, 1), (31, 1), (467, 1)]
private abbrev prefix426 : Coordinates := [(3, 1), (7, 1), (11, 1), (17, 1), (19, 1), (23, 1), (31, 1), (467, 2)]
private abbrev prefix427 : Coordinates := [(3, 1), (7, 1), (11, 1), (17, 1), (19, 1), (23, 1), (31, 2)]
private abbrev prefix428 : Coordinates := [(3, 1), (7, 1), (11, 1), (17, 1), (19, 1), (23, 1), (31, 3)]
private abbrev prefix429 : Coordinates := [(3, 1), (7, 1), (11, 1), (17, 1), (19, 1), (23, 1), (31, 4)]
private abbrev prefix430 : Coordinates := [(3, 1), (7, 1), (11, 1), (17, 1), (19, 1), (23, 1), (31, 5)]
private abbrev prefix431 : Coordinates := [(3, 1), (7, 1), (11, 1), (17, 1), (19, 1), (23, 1), (31, 6)]
private abbrev prefix432 : Coordinates := [(3, 1), (7, 1), (11, 1), (17, 1), (19, 1), (23, 2)]
private abbrev prefix433 : Coordinates := [(3, 1), (7, 1), (11, 1), (17, 1), (19, 1), (23, 3)]
private abbrev prefix434 : Coordinates := [(3, 1), (7, 1), (11, 1), (17, 1), (19, 1), (23, 4)]
private abbrev prefix435 : Coordinates := [(3, 1), (7, 1), (11, 1), (17, 1), (19, 1), (23, 5)]
private abbrev prefix436 : Coordinates := [(3, 1), (7, 1), (11, 1), (17, 1), (19, 1), (23, 6)]
private abbrev prefix437 : Coordinates := [(3, 1), (7, 1), (11, 1), (17, 1), (19, 1), (23, 7)]
private abbrev prefix438 : Coordinates := [(3, 1), (7, 1), (11, 1), (17, 1), (19, 2)]
private abbrev prefix439 : Coordinates := [(3, 1), (7, 1), (11, 1), (17, 1), (19, 3)]
private abbrev prefix440 : Coordinates := [(3, 1), (7, 1), (11, 1), (17, 1), (19, 4)]
private abbrev prefix441 : Coordinates := [(3, 1), (7, 1), (11, 1), (17, 1), (19, 5)]
private abbrev prefix442 : Coordinates := [(3, 1), (7, 1), (11, 1), (17, 1), (19, 6)]
private abbrev prefix443 : Coordinates := [(3, 1), (7, 1), (11, 1), (17, 1), (19, 7)]
private abbrev prefix444 : Coordinates := [(3, 1), (7, 1), (11, 1), (17, 1), (19, 8)]
private abbrev prefix445 : Coordinates := [(3, 1), (7, 1), (11, 1), (17, 1)]
private abbrev prefix446 : Coordinates := [(3, 1), (7, 1), (11, 1), (17, 2)]
private abbrev prefix447 : Coordinates := [(3, 1), (7, 1), (11, 1), (17, 3)]
private abbrev prefix448 : Coordinates := [(3, 1), (7, 1), (11, 1), (17, 4)]
private abbrev prefix449 : Coordinates := [(3, 1), (7, 1), (11, 1), (17, 5)]
private abbrev prefix450 : Coordinates := [(3, 1), (7, 1), (11, 1), (17, 6)]
private abbrev prefix451 : Coordinates := [(3, 1), (7, 1), (11, 1), (17, 7)]
private abbrev prefix452 : Coordinates := [(3, 1), (7, 1), (11, 1), (17, 8)]
private abbrev prefix453 : Coordinates := [(3, 1), (7, 1), (11, 2)]
private abbrev prefix454 : Coordinates := [(3, 1), (7, 1), (11, 3)]
private abbrev prefix455 : Coordinates := [(3, 1), (7, 1), (11, 4)]
private abbrev prefix456 : Coordinates := [(3, 1), (7, 1), (11, 5)]
private abbrev prefix457 : Coordinates := [(3, 1), (7, 1), (11, 6)]
private abbrev prefix458 : Coordinates := [(3, 1), (7, 1), (11, 7)]
private abbrev prefix459 : Coordinates := [(3, 1), (7, 1), (11, 8)]
private abbrev prefix460 : Coordinates := [(3, 1), (7, 1), (11, 9)]
private abbrev prefix461 : Coordinates := [(3, 1), (7, 1), (11, 10)]
private abbrev prefix462 : Coordinates := [(3, 1), (7, 1), (13, 1)]
private abbrev prefix463 : Coordinates := [(3, 1), (7, 1), (13, 2)]
private abbrev prefix464 : Coordinates := [(3, 1), (7, 1), (13, 2), (17, 1)]
private abbrev prefix465 : Coordinates := [(3, 1), (7, 1), (13, 2), (17, 2)]
private abbrev prefix466 : Coordinates := [(3, 1), (7, 1), (13, 2), (17, 3)]
private abbrev prefix467 : Coordinates := [(3, 1), (7, 1), (13, 2), (17, 4)]
private abbrev prefix468 : Coordinates := [(3, 1), (7, 1), (13, 2), (17, 5)]
private abbrev prefix469 : Coordinates := [(3, 1), (7, 1), (13, 2), (17, 6)]
private abbrev prefix470 : Coordinates := [(3, 1), (7, 1), (13, 2), (17, 7)]
private abbrev prefix471 : Coordinates := [(3, 1), (7, 1), (13, 3)]
private abbrev prefix472 : Coordinates := [(3, 1), (7, 1), (13, 4)]
private abbrev prefix473 : Coordinates := [(3, 1), (7, 1), (13, 5)]
private abbrev prefix474 : Coordinates := [(3, 1), (7, 1), (13, 6)]
private abbrev prefix475 : Coordinates := [(3, 1), (7, 1), (13, 7)]
private abbrev prefix476 : Coordinates := [(3, 1), (7, 1), (13, 8)]
private abbrev prefix477 : Coordinates := [(3, 1), (7, 1), (13, 9)]
private abbrev prefix478 : Coordinates := [(3, 1), (7, 2)]
private abbrev prefix479 : Coordinates := [(3, 1), (7, 2), (11, 1), (13, 1)]
private abbrev prefix480 : Coordinates := [(3, 1), (7, 2), (11, 1), (13, 2)]
private abbrev prefix481 : Coordinates := [(3, 1), (7, 2), (11, 1), (13, 2), (17, 1)]
private abbrev prefix482 : Coordinates := [(3, 1), (7, 2), (11, 1), (13, 2), (17, 2)]
private abbrev prefix483 : Coordinates := [(3, 1), (7, 2), (11, 1), (13, 2), (17, 3)]
private abbrev prefix484 : Coordinates := [(3, 1), (7, 2), (11, 1), (13, 2), (17, 4)]
private abbrev prefix485 : Coordinates := [(3, 1), (7, 2), (11, 1), (13, 2), (17, 5)]
private abbrev prefix486 : Coordinates := [(3, 1), (7, 2), (11, 1), (13, 2), (17, 6)]
private abbrev prefix487 : Coordinates := [(3, 1), (7, 2), (11, 1), (13, 2), (17, 7)]
private abbrev prefix488 : Coordinates := [(3, 1), (7, 2), (11, 1), (13, 3)]
private abbrev prefix489 : Coordinates := [(3, 1), (7, 2), (11, 1), (13, 4)]
private abbrev prefix490 : Coordinates := [(3, 1), (7, 2), (11, 1), (13, 5)]
private abbrev prefix491 : Coordinates := [(3, 1), (7, 2), (11, 1), (13, 6)]
private abbrev prefix492 : Coordinates := [(3, 1), (7, 2), (11, 1), (13, 7)]
private abbrev prefix493 : Coordinates := [(3, 1), (7, 2), (11, 1), (13, 8)]
private abbrev prefix494 : Coordinates := [(3, 1), (7, 2), (11, 1)]
private abbrev prefix495 : Coordinates := [(3, 1), (7, 2), (11, 1), (17, 1)]
private abbrev prefix496 : Coordinates := [(3, 1), (7, 2), (11, 1), (17, 1), (23, 1)]
private abbrev prefix497 : Coordinates := [(3, 1), (7, 2), (11, 1), (17, 1), (23, 2)]
private abbrev prefix498 : Coordinates := [(3, 1), (7, 2), (11, 1), (17, 1), (23, 3)]
private abbrev prefix499 : Coordinates := [(3, 1), (7, 2), (11, 1), (17, 1), (23, 4)]
private abbrev prefix500 : Coordinates := [(3, 1), (7, 2), (11, 1), (17, 1), (23, 5)]
private abbrev prefix501 : Coordinates := [(3, 1), (7, 2), (11, 1), (17, 1), (23, 6)]
private abbrev prefix502 : Coordinates := [(3, 1), (7, 2), (11, 1), (17, 2)]
private abbrev prefix503 : Coordinates := [(3, 1), (7, 2), (11, 1), (17, 3)]
private abbrev prefix504 : Coordinates := [(3, 1), (7, 2), (11, 1), (17, 4)]
private abbrev prefix505 : Coordinates := [(3, 1), (7, 2), (11, 1), (17, 5)]
private abbrev prefix506 : Coordinates := [(3, 1), (7, 2), (11, 1), (17, 6)]
private abbrev prefix507 : Coordinates := [(3, 1), (7, 2), (11, 1), (17, 7)]
private abbrev prefix508 : Coordinates := [(3, 1), (7, 2), (11, 2)]
private abbrev prefix509 : Coordinates := [(3, 1), (7, 2), (11, 3)]
private abbrev prefix510 : Coordinates := [(3, 1), (7, 2), (11, 4)]
private abbrev prefix511 : Coordinates := [(3, 1), (7, 2), (11, 5)]
private abbrev prefix512 : Coordinates := [(3, 1), (7, 2), (11, 6)]
private abbrev prefix513 : Coordinates := [(3, 1), (7, 2), (11, 7)]
private abbrev prefix514 : Coordinates := [(3, 1), (7, 2), (11, 8)]
private abbrev prefix515 : Coordinates := [(3, 1), (7, 2), (11, 9)]
private abbrev prefix516 : Coordinates := [(3, 1), (7, 3)]
private abbrev prefix517 : Coordinates := [(3, 1), (7, 3), (11, 1)]
private abbrev prefix518 : Coordinates := [(3, 1), (7, 3), (11, 1), (17, 1)]
private abbrev prefix519 : Coordinates := [(3, 1), (7, 3), (11, 1), (17, 2)]
private abbrev prefix520 : Coordinates := [(3, 1), (7, 3), (11, 1), (17, 3)]
private abbrev prefix521 : Coordinates := [(3, 1), (7, 3), (11, 1), (17, 4)]
private abbrev prefix522 : Coordinates := [(3, 1), (7, 3), (11, 1), (17, 5)]
private abbrev prefix523 : Coordinates := [(3, 1), (7, 3), (11, 1), (17, 6)]
private abbrev prefix524 : Coordinates := [(3, 1), (7, 3), (11, 1), (17, 7)]
private abbrev prefix525 : Coordinates := [(3, 1), (7, 3), (11, 2)]
private abbrev prefix526 : Coordinates := [(3, 1), (7, 3), (11, 3)]
private abbrev prefix527 : Coordinates := [(3, 1), (7, 3), (11, 4)]
private abbrev prefix528 : Coordinates := [(3, 1), (7, 3), (11, 5)]
private abbrev prefix529 : Coordinates := [(3, 1), (7, 3), (11, 6)]
private abbrev prefix530 : Coordinates := [(3, 1), (7, 3), (11, 7)]
private abbrev prefix531 : Coordinates := [(3, 1), (7, 3), (11, 8)]
private abbrev prefix532 : Coordinates := [(3, 1), (7, 4)]
private abbrev prefix533 : Coordinates := [(3, 1), (7, 4), (11, 1)]
private abbrev prefix534 : Coordinates := [(3, 1), (7, 4), (11, 2)]
private abbrev prefix535 : Coordinates := [(3, 1), (7, 4), (11, 3)]
private abbrev prefix536 : Coordinates := [(3, 1), (7, 4), (11, 4)]
private abbrev prefix537 : Coordinates := [(3, 1), (7, 4), (11, 5)]
private abbrev prefix538 : Coordinates := [(3, 1), (7, 4), (11, 6)]
private abbrev prefix539 : Coordinates := [(3, 1), (7, 4), (11, 7)]
private abbrev prefix540 : Coordinates := [(3, 1), (7, 5)]
private abbrev prefix541 : Coordinates := [(3, 1), (7, 6)]
private abbrev prefix542 : Coordinates := [(3, 1), (7, 7)]
private abbrev prefix543 : Coordinates := [(3, 1), (7, 8)]
private abbrev prefix544 : Coordinates := [(3, 1), (7, 9)]
private abbrev prefix545 : Coordinates := [(3, 1), (7, 10)]
private abbrev prefix546 : Coordinates := [(3, 1), (7, 11)]
private abbrev prefix547 : Coordinates := [(3, 1), (7, 12)]
private abbrev prefix548 : Coordinates := [(3, 1), (7, 13)]

private theorem case2 : CaseRange prefix0 7 13 8 :=
  checkedRange (by decide +kernel)

private theorem case4 : CaseRange prefix1 15 17 7 :=
  checkedRange (by decide +kernel)

private theorem case6 : CaseRange prefix2 21 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case9 : CaseRange prefix3 21 27 5 :=
  checkedRange (by decide +kernel)

private theorem case11 : CaseRange prefix3 27 51 5 :=
  checkedRange (by decide +kernel)

private theorem case13 : CaseRange prefix3 51 75 5 :=
  checkedRange (by decide +kernel)

private theorem case14 : CaseRange prefix3 27 75 5 :=
  rangeClosed_append case11 case13

private theorem case16 : CaseRange prefix3 75 125 5 :=
  checkedRange (by decide +kernel)

private theorem case17 : CaseRange prefix3 27 125 5 :=
  rangeClosed_append case14 case16

private theorem case19 : CaseRange prefix3 125 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case20 : CaseRange prefix3 27 (10 ^ 21) 5 :=
  rangeClosed_append case17 case19

private theorem case21 : CaseRange prefix3 21 (10 ^ 21) 5 :=
  rangeClosed_append case9 case20

private theorem case24 : CaseRange prefix4 21 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case27 : CaseRange prefix5 21 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case30 : CaseRange prefix6 21 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case33 : CaseRange prefix7 21 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case36 : CaseRange prefix8 21 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case39 : CaseRange prefix9 21 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case41 : CaseRange prefix10 19 21 6 :=
  onePrime prefix10 19 5 (by decide) (nextExponent prefix10 19 1 21 5 (nodeClosed_of_block (r := 4) case6) (nextExponent prefix10 19 2 21 5 (nodeClosed_of_block (r := 4) case21) (nextExponent prefix10 19 3 21 5 (nodeClosed_of_block (r := 4) case24) (nextExponent prefix10 19 4 21 5 (nodeClosed_of_block (r := 4) case27) (nextExponent prefix10 19 5 21 5 (nodeClosed_of_block (r := 4) case30) (nextExponent prefix10 19 6 21 5 (nodeClosed_of_block (r := 4) case33) (nextExponent prefix10 19 7 21 5 (nodeClosed_of_block (r := 4) case36) (nextExponent prefix10 19 8 21 5 (nodeClosed_of_block (r := 4) case39) (finalExponent prefix10 19 9 21 5 (by decide) (by decide +kernel))))))))))

private theorem case43 : CaseRange prefix10 21 23 6 :=
  checkedRange (by decide +kernel)

private theorem case45 : CaseRange prefix11 25 29 5 :=
  checkedRange (by decide +kernel)

private theorem case47 : CaseRange prefix11 29 31 5 :=
  checkedRange (by decide +kernel)

private theorem case49 : CaseRange prefix12 33 57 4 :=
  checkedRange (by decide +kernel)

private theorem case51 : CaseRange prefix12 57 67 4 :=
  checkedRange (by decide +kernel)

private theorem case53 : CaseRange prefix12 67 71 4 :=
  checkedRange (by decide +kernel)

private theorem case55 : CaseRange prefix12 71 73 4 :=
  checkedRange (by decide +kernel)

private theorem case57 : CaseRange prefix12 73 77 4 :=
  checkedRange (by decide +kernel)

private theorem case58 : CaseRange prefix12 71 77 4 :=
  rangeClosed_append case55 case57

private theorem case59 : CaseRange prefix12 67 77 4 :=
  rangeClosed_append case53 case58

private theorem case60 : CaseRange prefix12 57 77 4 :=
  rangeClosed_append case51 case59

private theorem case62 : CaseRange prefix12 77 99 4 :=
  checkedRange (by decide +kernel)

private theorem case63 : CaseRange prefix12 57 99 4 :=
  rangeClosed_append case60 case62

private theorem case65 : CaseRange prefix12 99 143 4 :=
  checkedRange (by decide +kernel)

private theorem case66 : CaseRange prefix12 57 143 4 :=
  rangeClosed_append case63 case65

private theorem case68 : CaseRange prefix12 143 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case69 : CaseRange prefix12 57 (10 ^ 21) 4 :=
  rangeClosed_append case66 case68

private theorem case70 : CaseRange prefix12 33 (10 ^ 21) 4 :=
  rangeClosed_append case49 case69

private theorem case73 : CaseRange prefix13 33 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case76 : CaseRange prefix14 33 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case79 : CaseRange prefix15 33 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case82 : CaseRange prefix16 33 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case85 : CaseRange prefix17 33 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case87 : CaseRange prefix11 31 33 5 :=
  onePrime prefix11 31 4 (by decide) (nextExponent prefix11 31 1 33 4 (nodeClosed_of_block (r := 3) case70) (nextExponent prefix11 31 2 33 4 (nodeClosed_of_block (r := 3) case73) (nextExponent prefix11 31 3 33 4 (nodeClosed_of_block (r := 3) case76) (nextExponent prefix11 31 4 33 4 (nodeClosed_of_block (r := 3) case79) (nextExponent prefix11 31 5 33 4 (nodeClosed_of_block (r := 3) case82) (nextExponent prefix11 31 6 33 4 (nodeClosed_of_block (r := 3) case85) (finalExponent prefix11 31 7 33 4 (by decide) (by decide +kernel))))))))

private theorem case88 : CaseRange prefix11 29 33 5 :=
  rangeClosed_append case47 case87

private theorem case89 : CaseRange prefix11 25 33 5 :=
  rangeClosed_append case45 case88

private theorem case91 : CaseRange prefix11 33 37 5 :=
  checkedRange (by decide +kernel)

private theorem case93 : CaseRange prefix18 39 45 4 :=
  checkedRange (by decide +kernel)

private theorem case95 : CaseRange prefix18 45 61 4 :=
  checkedRange (by decide +kernel)

private theorem case97 : CaseRange prefix18 61 79 4 :=
  checkedRange (by decide +kernel)

private theorem case98 : CaseRange prefix18 45 79 4 :=
  rangeClosed_append case95 case97

private theorem case100 : CaseRange prefix18 79 113 4 :=
  checkedRange (by decide +kernel)

private theorem case101 : CaseRange prefix18 45 113 4 :=
  rangeClosed_append case98 case100

private theorem case103 : CaseRange prefix18 113 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case104 : CaseRange prefix18 45 (10 ^ 21) 4 :=
  rangeClosed_append case101 case103

private theorem case105 : CaseRange prefix18 39 (10 ^ 21) 4 :=
  rangeClosed_append case93 case104

private theorem case108 : CaseRange prefix19 39 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case111 : CaseRange prefix20 39 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case114 : CaseRange prefix21 39 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case117 : CaseRange prefix22 39 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case120 : CaseRange prefix23 39 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case122 : CaseRange prefix11 37 39 5 :=
  onePrime prefix11 37 4 (by decide) (nextExponent prefix11 37 1 39 4 (nodeClosed_of_block (r := 3) case105) (nextExponent prefix11 37 2 39 4 (nodeClosed_of_block (r := 3) case108) (nextExponent prefix11 37 3 39 4 (nodeClosed_of_block (r := 3) case111) (nextExponent prefix11 37 4 39 4 (nodeClosed_of_block (r := 3) case114) (nextExponent prefix11 37 5 39 4 (nodeClosed_of_block (r := 3) case117) (nextExponent prefix11 37 6 39 4 (nodeClosed_of_block (r := 3) case120) (finalExponent prefix11 37 7 39 4 (by decide) (by decide +kernel))))))))

private theorem case124 : CaseRange prefix11 39 41 5 :=
  checkedRange (by decide +kernel)

private theorem case126 : CaseRange prefix24 43 47 4 :=
  checkedRange (by decide +kernel)

private theorem case128 : CaseRange prefix25 49 241 3 :=
  checkedRange (by decide +kernel)

private theorem case130 : CaseRange prefix25 241 331 3 :=
  checkedRange (by decide +kernel)

private theorem case132 : CaseRange prefix25 331 421 3 :=
  checkedRange (by decide +kernel)

private theorem case133 : CaseRange prefix25 241 421 3 :=
  rangeClosed_append case130 case132

private theorem case135 : CaseRange prefix25 421 603 3 :=
  checkedRange (by decide +kernel)

private theorem case136 : CaseRange prefix25 241 603 3 :=
  rangeClosed_append case133 case135

private theorem case138 : CaseRange prefix25 603 (10 ^ 21) 3 :=
  checkedRange (by decide +kernel)

private theorem case139 : CaseRange prefix25 241 (10 ^ 21) 3 :=
  rangeClosed_append case136 case138

private theorem case140 : CaseRange prefix25 49 (10 ^ 21) 3 :=
  rangeClosed_append case128 case139

private theorem case143 : CaseRange prefix26 49 (10 ^ 21) 3 :=
  checkedRange (by decide +kernel)

private theorem case146 : CaseRange prefix27 49 (10 ^ 21) 3 :=
  checkedRange (by decide +kernel)

private theorem case149 : CaseRange prefix28 49 (10 ^ 21) 3 :=
  checkedRange (by decide +kernel)

private theorem case152 : CaseRange prefix29 49 (10 ^ 21) 3 :=
  checkedRange (by decide +kernel)

private theorem case154 : CaseRange prefix24 47 49 4 :=
  onePrime prefix24 47 3 (by decide) (nextExponent prefix24 47 1 49 3 (nodeClosed_of_block (r := 2) case140) (nextExponent prefix24 47 2 49 3 (nodeClosed_of_block (r := 2) case143) (nextExponent prefix24 47 3 49 3 (nodeClosed_of_block (r := 2) case146) (nextExponent prefix24 47 4 49 3 (nodeClosed_of_block (r := 2) case149) (nextExponent prefix24 47 5 49 3 (nodeClosed_of_block (r := 2) case152) (finalExponent prefix24 47 6 49 3 (by decide) (by decide +kernel)))))))

private theorem case156 : CaseRange prefix24 49 51 4 :=
  checkedRange (by decide +kernel)

private theorem case157 : CaseRange prefix24 47 51 4 :=
  rangeClosed_append case154 case156

private theorem case158 : CaseRange prefix24 43 51 4 :=
  rangeClosed_append case126 case157

private theorem case160 : CaseRange prefix24 51 59 4 :=
  checkedRange (by decide +kernel)

private theorem case161 : CaseRange prefix24 43 59 4 :=
  rangeClosed_append case158 case160

private theorem case163 : CaseRange prefix24 59 75 4 :=
  checkedRange (by decide +kernel)

private theorem case164 : CaseRange prefix24 43 75 4 :=
  rangeClosed_append case161 case163

private theorem case166 : CaseRange prefix24 75 109 4 :=
  checkedRange (by decide +kernel)

private theorem case167 : CaseRange prefix24 43 109 4 :=
  rangeClosed_append case164 case166

private theorem case169 : CaseRange prefix24 109 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case170 : CaseRange prefix24 43 (10 ^ 21) 4 :=
  rangeClosed_append case167 case169

private theorem case173 : CaseRange prefix30 43 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case176 : CaseRange prefix31 43 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case179 : CaseRange prefix32 43 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case182 : CaseRange prefix33 43 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case184 : CaseRange prefix11 41 43 5 :=
  onePrime prefix11 41 4 (by decide) (nextExponent prefix11 41 1 43 4 (nodeClosed_of_block (r := 3) case170) (nextExponent prefix11 41 2 43 4 (nodeClosed_of_block (r := 3) case173) (nextExponent prefix11 41 3 43 4 (nodeClosed_of_block (r := 3) case176) (nextExponent prefix11 41 4 43 4 (nodeClosed_of_block (r := 3) case179) (nextExponent prefix11 41 5 43 4 (nodeClosed_of_block (r := 3) case182) (finalExponent prefix11 41 6 43 4 (by decide) (by decide +kernel)))))))

private theorem case185 : CaseRange prefix11 39 43 5 :=
  rangeClosed_append case124 case184

private theorem case186 : CaseRange prefix11 37 43 5 :=
  rangeClosed_append case122 case185

private theorem case187 : CaseRange prefix11 33 43 5 :=
  rangeClosed_append case91 case186

private theorem case188 : CaseRange prefix11 25 43 5 :=
  rangeClosed_append case89 case187

private theorem case190 : CaseRange prefix34 45 53 4 :=
  checkedRange (by decide +kernel)

private theorem case192 : CaseRange prefix34 53 61 4 :=
  checkedRange (by decide +kernel)

private theorem case193 : CaseRange prefix34 45 61 4 :=
  rangeClosed_append case190 case192

private theorem case195 : CaseRange prefix34 61 79 4 :=
  checkedRange (by decide +kernel)

private theorem case196 : CaseRange prefix34 45 79 4 :=
  rangeClosed_append case193 case195

private theorem case198 : CaseRange prefix34 79 113 4 :=
  checkedRange (by decide +kernel)

private theorem case199 : CaseRange prefix34 45 113 4 :=
  rangeClosed_append case196 case198

private theorem case201 : CaseRange prefix34 113 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case202 : CaseRange prefix34 45 (10 ^ 21) 4 :=
  rangeClosed_append case199 case201

private theorem case205 : CaseRange prefix35 45 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case208 : CaseRange prefix36 45 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case211 : CaseRange prefix37 45 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case214 : CaseRange prefix38 45 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case216 : CaseRange prefix11 43 45 5 :=
  onePrime prefix11 43 4 (by decide) (nextExponent prefix11 43 1 45 4 (nodeClosed_of_block (r := 3) case202) (nextExponent prefix11 43 2 45 4 (nodeClosed_of_block (r := 3) case205) (nextExponent prefix11 43 3 45 4 (nodeClosed_of_block (r := 3) case208) (nextExponent prefix11 43 4 45 4 (nodeClosed_of_block (r := 3) case211) (nextExponent prefix11 43 5 45 4 (nodeClosed_of_block (r := 3) case214) (finalExponent prefix11 43 6 45 4 (by decide) (by decide +kernel)))))))

private theorem case218 : CaseRange prefix11 45 47 5 :=
  checkedRange (by decide +kernel)

private theorem case219 : CaseRange prefix11 43 47 5 :=
  rangeClosed_append case216 case218

private theorem case221 : CaseRange prefix39 49 67 4 :=
  checkedRange (by decide +kernel)

private theorem case223 : CaseRange prefix39 67 85 4 :=
  checkedRange (by decide +kernel)

private theorem case224 : CaseRange prefix39 49 85 4 :=
  rangeClosed_append case221 case223

private theorem case226 : CaseRange prefix39 85 123 4 :=
  checkedRange (by decide +kernel)

private theorem case227 : CaseRange prefix39 49 123 4 :=
  rangeClosed_append case224 case226

private theorem case229 : CaseRange prefix39 123 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case230 : CaseRange prefix39 49 (10 ^ 21) 4 :=
  rangeClosed_append case227 case229

private theorem case233 : CaseRange prefix40 49 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case236 : CaseRange prefix41 49 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case239 : CaseRange prefix42 49 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case242 : CaseRange prefix43 49 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case244 : CaseRange prefix11 47 49 5 :=
  onePrime prefix11 47 4 (by decide) (nextExponent prefix11 47 1 49 4 (nodeClosed_of_block (r := 3) case230) (nextExponent prefix11 47 2 49 4 (nodeClosed_of_block (r := 3) case233) (nextExponent prefix11 47 3 49 4 (nodeClosed_of_block (r := 3) case236) (nextExponent prefix11 47 4 49 4 (nodeClosed_of_block (r := 3) case239) (nextExponent prefix11 47 5 49 4 (nodeClosed_of_block (r := 3) case242) (finalExponent prefix11 47 6 49 4 (by decide) (by decide +kernel)))))))

private theorem case246 : CaseRange prefix11 49 53 5 :=
  checkedRange (by decide +kernel)

private theorem case247 : CaseRange prefix11 47 53 5 :=
  rangeClosed_append case244 case246

private theorem case248 : CaseRange prefix11 43 53 5 :=
  rangeClosed_append case219 case247

private theorem case250 : CaseRange prefix11 53 63 5 :=
  checkedRange (by decide +kernel)

private theorem case251 : CaseRange prefix11 43 63 5 :=
  rangeClosed_append case248 case250

private theorem case252 : CaseRange prefix11 25 63 5 :=
  rangeClosed_append case188 case251

private theorem case254 : CaseRange prefix11 63 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case255 : CaseRange prefix11 25 (10 ^ 21) 5 :=
  rangeClosed_append case252 case254

private theorem case258 : CaseRange prefix44 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case261 : CaseRange prefix45 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case264 : CaseRange prefix46 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case267 : CaseRange prefix47 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case270 : CaseRange prefix48 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case273 : CaseRange prefix49 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case275 : CaseRange prefix10 23 25 6 :=
  onePrime prefix10 23 5 (by decide) (nextExponent prefix10 23 1 25 5 (nodeClosed_of_block (r := 4) case255) (nextExponent prefix10 23 2 25 5 (nodeClosed_of_block (r := 4) case258) (nextExponent prefix10 23 3 25 5 (nodeClosed_of_block (r := 4) case261) (nextExponent prefix10 23 4 25 5 (nodeClosed_of_block (r := 4) case264) (nextExponent prefix10 23 5 25 5 (nodeClosed_of_block (r := 4) case267) (nextExponent prefix10 23 6 25 5 (nodeClosed_of_block (r := 4) case270) (nextExponent prefix10 23 7 25 5 (nodeClosed_of_block (r := 4) case273) (finalExponent prefix10 23 8 25 5 (by decide) (by decide +kernel)))))))))

private theorem case276 : CaseRange prefix10 21 25 6 :=
  rangeClosed_append case43 case275

private theorem case277 : CaseRange prefix10 19 25 6 :=
  rangeClosed_append case41 case276

private theorem case279 : CaseRange prefix10 25 29 6 :=
  checkedRange (by decide +kernel)

private theorem case281 : CaseRange prefix10 29 31 6 :=
  checkedRange (by decide +kernel)

private theorem case283 : CaseRange prefix50 33 39 5 :=
  checkedRange (by decide +kernel)

private theorem case285 : CaseRange prefix50 39 45 5 :=
  checkedRange (by decide +kernel)

private theorem case286 : CaseRange prefix50 33 45 5 :=
  rangeClosed_append case283 case285

private theorem case288 : CaseRange prefix50 45 57 5 :=
  checkedRange (by decide +kernel)

private theorem case289 : CaseRange prefix50 33 57 5 :=
  rangeClosed_append case286 case288

private theorem case291 : CaseRange prefix50 57 83 5 :=
  checkedRange (by decide +kernel)

private theorem case292 : CaseRange prefix50 33 83 5 :=
  rangeClosed_append case289 case291

private theorem case294 : CaseRange prefix50 83 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case295 : CaseRange prefix50 33 (10 ^ 21) 5 :=
  rangeClosed_append case292 case294

private theorem case298 : CaseRange prefix51 33 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case301 : CaseRange prefix52 33 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case304 : CaseRange prefix53 33 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case307 : CaseRange prefix54 33 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case310 : CaseRange prefix55 33 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case312 : CaseRange prefix10 31 33 6 :=
  onePrime prefix10 31 5 (by decide) (nextExponent prefix10 31 1 33 5 (nodeClosed_of_block (r := 4) case295) (nextExponent prefix10 31 2 33 5 (nodeClosed_of_block (r := 4) case298) (nextExponent prefix10 31 3 33 5 (nodeClosed_of_block (r := 4) case301) (nextExponent prefix10 31 4 33 5 (nodeClosed_of_block (r := 4) case304) (nextExponent prefix10 31 5 33 5 (nodeClosed_of_block (r := 4) case307) (nextExponent prefix10 31 6 33 5 (nodeClosed_of_block (r := 4) case310) (finalExponent prefix10 31 7 33 5 (by decide) (by decide +kernel))))))))

private theorem case313 : CaseRange prefix10 29 33 6 :=
  rangeClosed_append case281 case312

private theorem case314 : CaseRange prefix10 25 33 6 :=
  rangeClosed_append case279 case313

private theorem case315 : CaseRange prefix10 19 33 6 :=
  rangeClosed_append case277 case314

private theorem case317 : CaseRange prefix10 33 49 6 :=
  checkedRange (by decide +kernel)

private theorem case318 : CaseRange prefix10 19 49 6 :=
  rangeClosed_append case315 case317

private theorem case320 : CaseRange prefix10 49 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case321 : CaseRange prefix10 19 (10 ^ 21) 6 :=
  rangeClosed_append case318 case320

private theorem case324 : CaseRange prefix56 19 21 6 :=
  checkedRange (by decide +kernel)

private theorem case326 : CaseRange prefix56 21 25 6 :=
  checkedRange (by decide +kernel)

private theorem case327 : CaseRange prefix56 19 25 6 :=
  rangeClosed_append case324 case326

private theorem case329 : CaseRange prefix56 25 33 6 :=
  checkedRange (by decide +kernel)

private theorem case330 : CaseRange prefix56 19 33 6 :=
  rangeClosed_append case327 case329

private theorem case332 : CaseRange prefix56 33 49 6 :=
  checkedRange (by decide +kernel)

private theorem case333 : CaseRange prefix56 19 49 6 :=
  rangeClosed_append case330 case332

private theorem case335 : CaseRange prefix56 49 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case336 : CaseRange prefix56 19 (10 ^ 21) 6 :=
  rangeClosed_append case333 case335

private theorem case339 : CaseRange prefix57 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case342 : CaseRange prefix58 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case345 : CaseRange prefix59 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case348 : CaseRange prefix60 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case351 : CaseRange prefix61 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case354 : CaseRange prefix62 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case356 : CaseRange prefix1 17 19 7 :=
  onePrime prefix1 17 6 (by decide) (nextExponent prefix1 17 1 19 6 (nodeClosed_of_block (r := 5) case321) (nextExponent prefix1 17 2 19 6 (nodeClosed_of_block (r := 5) case336) (nextExponent prefix1 17 3 19 6 (nodeClosed_of_block (r := 5) case339) (nextExponent prefix1 17 4 19 6 (nodeClosed_of_block (r := 5) case342) (nextExponent prefix1 17 5 19 6 (nodeClosed_of_block (r := 5) case345) (nextExponent prefix1 17 6 19 6 (nodeClosed_of_block (r := 5) case348) (nextExponent prefix1 17 7 19 6 (nodeClosed_of_block (r := 5) case351) (nextExponent prefix1 17 8 19 6 (nodeClosed_of_block (r := 5) case354) (finalExponent prefix1 17 9 19 6 (by decide) (by decide +kernel))))))))))

private theorem case358 : CaseRange prefix63 21 23 6 :=
  checkedRange (by decide +kernel)

private theorem case360 : CaseRange prefix64 25 29 5 :=
  checkedRange (by decide +kernel)

private theorem case362 : CaseRange prefix65 31 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case365 : CaseRange prefix66 31 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case368 : CaseRange prefix67 31 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case371 : CaseRange prefix68 31 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case374 : CaseRange prefix69 31 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case377 : CaseRange prefix70 31 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case379 : CaseRange prefix64 29 31 5 :=
  onePrime prefix64 29 4 (by decide) (nextExponent prefix64 29 1 31 4 (nodeClosed_of_block (r := 3) case362) (nextExponent prefix64 29 2 31 4 (nodeClosed_of_block (r := 3) case365) (nextExponent prefix64 29 3 31 4 (nodeClosed_of_block (r := 3) case368) (nextExponent prefix64 29 4 31 4 (nodeClosed_of_block (r := 3) case371) (nextExponent prefix64 29 5 31 4 (nodeClosed_of_block (r := 3) case374) (nextExponent prefix64 29 6 31 4 (nodeClosed_of_block (r := 3) case377) (finalExponent prefix64 29 7 31 4 (by decide) (by decide +kernel))))))))

private theorem case381 : CaseRange prefix71 33 43 4 :=
  checkedRange (by decide +kernel)

private theorem case383 : CaseRange prefix72 45 2251 3 :=
  checkedRange (by decide +kernel)

private theorem case385 : CaseRange prefix72 2251 2673 3 :=
  checkedRange (by decide +kernel)

private theorem case387 : CaseRange prefix72 2673 3095 3 :=
  checkedRange (by decide +kernel)

private theorem case388 : CaseRange prefix72 2251 3095 3 :=
  rangeClosed_append case385 case387

private theorem case390 : CaseRange prefix72 3095 3939 3 :=
  checkedRange (by decide +kernel)

private theorem case391 : CaseRange prefix72 2251 3939 3 :=
  rangeClosed_append case388 case390

private theorem case393 : CaseRange prefix72 3939 5629 3 :=
  checkedRange (by decide +kernel)

private theorem case394 : CaseRange prefix72 2251 5629 3 :=
  rangeClosed_append case391 case393

private theorem case396 : CaseRange prefix72 5629 (10 ^ 21) 3 :=
  checkedRange (by decide +kernel)

private theorem case397 : CaseRange prefix72 2251 (10 ^ 21) 3 :=
  rangeClosed_append case394 case396

private theorem case398 : CaseRange prefix72 45 (10 ^ 21) 3 :=
  rangeClosed_append case383 case397

private theorem case400 : CaseRange prefix73 45 (10 ^ 21) 3 :=
  rangeClosed_of_nodeClosed (nodeClosed_of_nondeficient (by decide) (by decide +kernel))

private theorem case402 : CaseRange prefix74 45 (10 ^ 21) 3 :=
  rangeClosed_of_nodeClosed (nodeClosed_of_nondeficient (by decide) (by decide +kernel))

private theorem case404 : CaseRange prefix75 45 (10 ^ 21) 3 :=
  rangeClosed_of_nodeClosed (nodeClosed_of_nondeficient (by decide) (by decide +kernel))

private theorem case406 : CaseRange prefix76 45 (10 ^ 21) 3 :=
  rangeClosed_of_nodeClosed (nodeClosed_of_nondeficient (by decide) (by decide +kernel))

private theorem case408 : CaseRange prefix71 43 45 4 :=
  onePrime prefix71 43 3 (by decide) (nextExponent prefix71 43 1 45 3 (nodeClosed_of_block (r := 2) case398) (nextExponent prefix71 43 2 45 3 (nodeClosed_of_block (r := 2) case400) (nextExponent prefix71 43 3 45 3 (nodeClosed_of_block (r := 2) case402) (nextExponent prefix71 43 4 45 3 (nodeClosed_of_block (r := 2) case404) (nextExponent prefix71 43 5 45 3 (nodeClosed_of_block (r := 2) case406) (finalExponent prefix71 43 6 45 3 (by decide) (by decide +kernel)))))))

private theorem case410 : CaseRange prefix71 45 47 4 :=
  checkedRange (by decide +kernel)

private theorem case411 : CaseRange prefix71 43 47 4 :=
  rangeClosed_append case408 case410

private theorem case413 : CaseRange prefix77 49 421 3 :=
  checkedRange (by decide +kernel)

private theorem case415 : CaseRange prefix77 421 459 3 :=
  checkedRange (by decide +kernel)

private theorem case417 : CaseRange prefix77 459 499 3 :=
  checkedRange (by decide +kernel)

private theorem case418 : CaseRange prefix77 421 499 3 :=
  rangeClosed_append case415 case417

private theorem case420 : CaseRange prefix77 499 579 3 :=
  checkedRange (by decide +kernel)

private theorem case421 : CaseRange prefix77 421 579 3 :=
  rangeClosed_append case418 case420

private theorem case423 : CaseRange prefix77 579 737 3 :=
  checkedRange (by decide +kernel)

private theorem case424 : CaseRange prefix77 421 737 3 :=
  rangeClosed_append case421 case423

private theorem case426 : CaseRange prefix77 737 1053 3 :=
  checkedRange (by decide +kernel)

private theorem case427 : CaseRange prefix77 421 1053 3 :=
  rangeClosed_append case424 case426

private theorem case429 : CaseRange prefix77 1053 (10 ^ 21) 3 :=
  checkedRange (by decide +kernel)

private theorem case430 : CaseRange prefix77 421 (10 ^ 21) 3 :=
  rangeClosed_append case427 case429

private theorem case431 : CaseRange prefix77 49 (10 ^ 21) 3 :=
  rangeClosed_append case413 case430

private theorem case434 : CaseRange prefix78 49 (10 ^ 21) 3 :=
  checkedRange (by decide +kernel)

private theorem case437 : CaseRange prefix79 49 (10 ^ 21) 3 :=
  checkedRange (by decide +kernel)

private theorem case440 : CaseRange prefix80 49 (10 ^ 21) 3 :=
  checkedRange (by decide +kernel)

private theorem case443 : CaseRange prefix81 49 (10 ^ 21) 3 :=
  checkedRange (by decide +kernel)

private theorem case445 : CaseRange prefix71 47 49 4 :=
  onePrime prefix71 47 3 (by decide) (nextExponent prefix71 47 1 49 3 (nodeClosed_of_block (r := 2) case431) (nextExponent prefix71 47 2 49 3 (nodeClosed_of_block (r := 2) case434) (nextExponent prefix71 47 3 49 3 (nodeClosed_of_block (r := 2) case437) (nextExponent prefix71 47 4 49 3 (nodeClosed_of_block (r := 2) case440) (nextExponent prefix71 47 5 49 3 (nodeClosed_of_block (r := 2) case443) (finalExponent prefix71 47 6 49 3 (by decide) (by decide +kernel)))))))

private theorem case447 : CaseRange prefix71 49 51 4 :=
  checkedRange (by decide +kernel)

private theorem case448 : CaseRange prefix71 47 51 4 :=
  rangeClosed_append case445 case447

private theorem case449 : CaseRange prefix71 43 51 4 :=
  rangeClosed_append case411 case448

private theorem case451 : CaseRange prefix71 51 59 4 :=
  checkedRange (by decide +kernel)

private theorem case452 : CaseRange prefix71 43 59 4 :=
  rangeClosed_append case449 case451

private theorem case454 : CaseRange prefix71 59 67 4 :=
  checkedRange (by decide +kernel)

private theorem case456 : CaseRange prefix71 67 75 4 :=
  checkedRange (by decide +kernel)

private theorem case457 : CaseRange prefix71 59 75 4 :=
  rangeClosed_append case454 case456

private theorem case458 : CaseRange prefix71 43 75 4 :=
  rangeClosed_append case452 case457

private theorem case460 : CaseRange prefix71 75 109 4 :=
  checkedRange (by decide +kernel)

private theorem case461 : CaseRange prefix71 43 109 4 :=
  rangeClosed_append case458 case460

private theorem case463 : CaseRange prefix71 109 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case464 : CaseRange prefix71 43 (10 ^ 21) 4 :=
  rangeClosed_append case461 case463

private theorem case465 : CaseRange prefix71 33 (10 ^ 21) 4 :=
  rangeClosed_append case381 case464

private theorem case468 : CaseRange prefix82 33 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case471 : CaseRange prefix83 33 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case474 : CaseRange prefix84 33 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case477 : CaseRange prefix85 33 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case480 : CaseRange prefix86 33 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case482 : CaseRange prefix64 31 33 5 :=
  onePrime prefix64 31 4 (by decide) (nextExponent prefix64 31 1 33 4 (nodeClosed_of_block (r := 3) case465) (nextExponent prefix64 31 2 33 4 (nodeClosed_of_block (r := 3) case468) (nextExponent prefix64 31 3 33 4 (nodeClosed_of_block (r := 3) case471) (nextExponent prefix64 31 4 33 4 (nodeClosed_of_block (r := 3) case474) (nextExponent prefix64 31 5 33 4 (nodeClosed_of_block (r := 3) case477) (nextExponent prefix64 31 6 33 4 (nodeClosed_of_block (r := 3) case480) (finalExponent prefix64 31 7 33 4 (by decide) (by decide +kernel))))))))

private theorem case483 : CaseRange prefix64 29 33 5 :=
  rangeClosed_append case379 case482

private theorem case484 : CaseRange prefix64 25 33 5 :=
  rangeClosed_append case360 case483

private theorem case486 : CaseRange prefix64 33 37 5 :=
  checkedRange (by decide +kernel)

private theorem case488 : CaseRange prefix64 37 39 5 :=
  checkedRange (by decide +kernel)

private theorem case490 : CaseRange prefix64 39 41 5 :=
  checkedRange (by decide +kernel)

private theorem case492 : CaseRange prefix87 43 59 4 :=
  checkedRange (by decide +kernel)

private theorem case494 : CaseRange prefix87 59 61 4 :=
  checkedRange (by decide +kernel)

private theorem case496 : CaseRange prefix88 63 67 3 :=
  checkedRange (by decide +kernel)

private theorem case498 : CaseRange prefix89 69 105129 2 :=
  checkedRange (by decide +kernel)

private theorem case500 : CaseRange prefix89 105129 118269 2 :=
  checkedRange (by decide +kernel)

private theorem case502 : CaseRange prefix89 118269 131411 2 :=
  checkedRange (by decide +kernel)

private theorem case503 : CaseRange prefix89 105129 131411 2 :=
  rangeClosed_append case500 case502

private theorem case505 : CaseRange prefix89 131411 144551 2 :=
  checkedRange (by decide +kernel)

private theorem case507 : CaseRange prefix89 144551 157693 2 :=
  checkedRange (by decide +kernel)

private theorem case508 : CaseRange prefix89 131411 157693 2 :=
  rangeClosed_append case505 case507

private theorem case509 : CaseRange prefix89 105129 157693 2 :=
  rangeClosed_append case503 case508

private theorem case511 : CaseRange prefix89 157693 177403 2 :=
  checkedRange (by decide +kernel)

private theorem case513 : CaseRange prefix89 177403 197115 2 :=
  checkedRange (by decide +kernel)

private theorem case514 : CaseRange prefix89 157693 197115 2 :=
  rangeClosed_append case511 case513

private theorem case516 : CaseRange prefix89 197115 236539 2 :=
  checkedRange (by decide +kernel)

private theorem case517 : CaseRange prefix89 157693 236539 2 :=
  rangeClosed_append case514 case516

private theorem case519 : CaseRange prefix89 236539 (10 ^ 21) 2 :=
  checkedRange (by decide +kernel)

private theorem case520 : CaseRange prefix89 157693 (10 ^ 21) 2 :=
  rangeClosed_append case517 case519

private theorem case521 : CaseRange prefix89 105129 (10 ^ 21) 2 :=
  rangeClosed_append case509 case520

private theorem case522 : CaseRange prefix89 69 (10 ^ 21) 2 :=
  rangeClosed_append case498 case521

private theorem case524 : CaseRange prefix90 69 (10 ^ 21) 2 :=
  rangeClosed_of_nodeClosed (nodeClosed_of_nondeficient (by decide) (by decide +kernel))

private theorem case526 : CaseRange prefix91 69 (10 ^ 21) 2 :=
  rangeClosed_of_nodeClosed (nodeClosed_of_nondeficient (by decide) (by decide +kernel))

private theorem case528 : CaseRange prefix92 69 (10 ^ 21) 2 :=
  rangeClosed_of_nodeClosed (nodeClosed_of_nondeficient (by decide) (by decide +kernel))

private theorem case530 : CaseRange prefix88 67 69 3 :=
  onePrime prefix88 67 2 (by decide) (nextExponent prefix88 67 1 69 2 (nodeClosed_of_block (r := 1) case522) (nextExponent prefix88 67 2 69 2 (nodeClosed_of_block (r := 1) case524) (nextExponent prefix88 67 3 69 2 (nodeClosed_of_block (r := 1) case526) (nextExponent prefix88 67 4 69 2 (nodeClosed_of_block (r := 1) case528) (finalExponent prefix88 67 5 69 2 (by decide) (by decide +kernel))))))

private theorem case532 : CaseRange prefix88 69 73 3 :=
  checkedRange (by decide +kernel)

private theorem case533 : CaseRange prefix88 67 73 3 :=
  rangeClosed_append case530 case532

private theorem case535 : CaseRange prefix88 73 79 3 :=
  checkedRange (by decide +kernel)

private theorem case536 : CaseRange prefix88 67 79 3 :=
  rangeClosed_append case533 case535

private theorem case538 : CaseRange prefix88 79 91 3 :=
  checkedRange (by decide +kernel)

private theorem case539 : CaseRange prefix88 67 91 3 :=
  rangeClosed_append case536 case538

private theorem case541 : CaseRange prefix88 91 117 3 :=
  checkedRange (by decide +kernel)

private theorem case542 : CaseRange prefix88 67 117 3 :=
  rangeClosed_append case539 case541

private theorem case544 : CaseRange prefix88 117 169 3 :=
  checkedRange (by decide +kernel)

private theorem case545 : CaseRange prefix88 67 169 3 :=
  rangeClosed_append case542 case544

private theorem case547 : CaseRange prefix88 169 (10 ^ 21) 3 :=
  checkedRange (by decide +kernel)

private theorem case548 : CaseRange prefix88 67 (10 ^ 21) 3 :=
  rangeClosed_append case545 case547

private theorem case549 : CaseRange prefix88 63 (10 ^ 21) 3 :=
  rangeClosed_append case496 case548

private theorem case552 : CaseRange prefix93 63 (10 ^ 21) 3 :=
  checkedRange (by decide +kernel)

private theorem case555 : CaseRange prefix94 63 (10 ^ 21) 3 :=
  checkedRange (by decide +kernel)

private theorem case558 : CaseRange prefix95 63 (10 ^ 21) 3 :=
  checkedRange (by decide +kernel)

private theorem case561 : CaseRange prefix96 63 (10 ^ 21) 3 :=
  checkedRange (by decide +kernel)

private theorem case563 : CaseRange prefix87 61 63 4 :=
  onePrime prefix87 61 3 (by decide) (nextExponent prefix87 61 1 63 3 (nodeClosed_of_block (r := 2) case549) (nextExponent prefix87 61 2 63 3 (nodeClosed_of_block (r := 2) case552) (nextExponent prefix87 61 3 63 3 (nodeClosed_of_block (r := 2) case555) (nextExponent prefix87 61 4 63 3 (nodeClosed_of_block (r := 2) case558) (nextExponent prefix87 61 5 63 3 (nodeClosed_of_block (r := 2) case561) (finalExponent prefix87 61 6 63 3 (by decide) (by decide +kernel)))))))

private theorem case564 : CaseRange prefix87 59 63 4 :=
  rangeClosed_append case494 case563

private theorem case566 : CaseRange prefix87 63 67 4 :=
  checkedRange (by decide +kernel)

private theorem case567 : CaseRange prefix87 59 67 4 :=
  rangeClosed_append case564 case566

private theorem case569 : CaseRange prefix87 67 75 4 :=
  checkedRange (by decide +kernel)

private theorem case570 : CaseRange prefix87 59 75 4 :=
  rangeClosed_append case567 case569

private theorem case571 : CaseRange prefix87 43 75 4 :=
  rangeClosed_append case492 case570

private theorem case573 : CaseRange prefix87 75 109 4 :=
  checkedRange (by decide +kernel)

private theorem case574 : CaseRange prefix87 43 109 4 :=
  rangeClosed_append case571 case573

private theorem case576 : CaseRange prefix87 109 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case577 : CaseRange prefix87 43 (10 ^ 21) 4 :=
  rangeClosed_append case574 case576

private theorem case580 : CaseRange prefix97 43 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case583 : CaseRange prefix98 43 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case586 : CaseRange prefix99 43 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case589 : CaseRange prefix100 43 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case591 : CaseRange prefix64 41 43 5 :=
  onePrime prefix64 41 4 (by decide) (nextExponent prefix64 41 1 43 4 (nodeClosed_of_block (r := 3) case577) (nextExponent prefix64 41 2 43 4 (nodeClosed_of_block (r := 3) case580) (nextExponent prefix64 41 3 43 4 (nodeClosed_of_block (r := 3) case583) (nextExponent prefix64 41 4 43 4 (nodeClosed_of_block (r := 3) case586) (nextExponent prefix64 41 5 43 4 (nodeClosed_of_block (r := 3) case589) (finalExponent prefix64 41 6 43 4 (by decide) (by decide +kernel)))))))

private theorem case592 : CaseRange prefix64 39 43 5 :=
  rangeClosed_append case490 case591

private theorem case593 : CaseRange prefix64 37 43 5 :=
  rangeClosed_append case488 case592

private theorem case594 : CaseRange prefix64 33 43 5 :=
  rangeClosed_append case486 case593

private theorem case595 : CaseRange prefix64 25 43 5 :=
  rangeClosed_append case484 case594

private theorem case597 : CaseRange prefix101 45 79 4 :=
  checkedRange (by decide +kernel)

private theorem case599 : CaseRange prefix101 79 113 4 :=
  checkedRange (by decide +kernel)

private theorem case600 : CaseRange prefix101 45 113 4 :=
  rangeClosed_append case597 case599

private theorem case602 : CaseRange prefix101 113 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case603 : CaseRange prefix101 45 (10 ^ 21) 4 :=
  rangeClosed_append case600 case602

private theorem case606 : CaseRange prefix102 45 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case609 : CaseRange prefix103 45 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case612 : CaseRange prefix104 45 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case615 : CaseRange prefix105 45 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case617 : CaseRange prefix64 43 45 5 :=
  onePrime prefix64 43 4 (by decide) (nextExponent prefix64 43 1 45 4 (nodeClosed_of_block (r := 3) case603) (nextExponent prefix64 43 2 45 4 (nodeClosed_of_block (r := 3) case606) (nextExponent prefix64 43 3 45 4 (nodeClosed_of_block (r := 3) case609) (nextExponent prefix64 43 4 45 4 (nodeClosed_of_block (r := 3) case612) (nextExponent prefix64 43 5 45 4 (nodeClosed_of_block (r := 3) case615) (finalExponent prefix64 43 6 45 4 (by decide) (by decide +kernel)))))))

private theorem case619 : CaseRange prefix64 45 47 5 :=
  checkedRange (by decide +kernel)

private theorem case620 : CaseRange prefix64 43 47 5 :=
  rangeClosed_append case617 case619

private theorem case622 : CaseRange prefix64 47 53 5 :=
  checkedRange (by decide +kernel)

private theorem case623 : CaseRange prefix64 43 53 5 :=
  rangeClosed_append case620 case622

private theorem case625 : CaseRange prefix64 53 63 5 :=
  checkedRange (by decide +kernel)

private theorem case626 : CaseRange prefix64 43 63 5 :=
  rangeClosed_append case623 case625

private theorem case627 : CaseRange prefix64 25 63 5 :=
  rangeClosed_append case595 case626

private theorem case629 : CaseRange prefix64 63 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case630 : CaseRange prefix64 25 (10 ^ 21) 5 :=
  rangeClosed_append case627 case629

private theorem case633 : CaseRange prefix106 25 43 5 :=
  checkedRange (by decide +kernel)

private theorem case635 : CaseRange prefix106 43 63 5 :=
  checkedRange (by decide +kernel)

private theorem case636 : CaseRange prefix106 25 63 5 :=
  rangeClosed_append case633 case635

private theorem case638 : CaseRange prefix106 63 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case639 : CaseRange prefix106 25 (10 ^ 21) 5 :=
  rangeClosed_append case636 case638

private theorem case642 : CaseRange prefix107 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case645 : CaseRange prefix108 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case648 : CaseRange prefix109 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case651 : CaseRange prefix110 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case654 : CaseRange prefix111 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case656 : CaseRange prefix63 23 25 6 :=
  onePrime prefix63 23 5 (by decide) (nextExponent prefix63 23 1 25 5 (nodeClosed_of_block (r := 4) case630) (nextExponent prefix63 23 2 25 5 (nodeClosed_of_block (r := 4) case639) (nextExponent prefix63 23 3 25 5 (nodeClosed_of_block (r := 4) case642) (nextExponent prefix63 23 4 25 5 (nodeClosed_of_block (r := 4) case645) (nextExponent prefix63 23 5 25 5 (nodeClosed_of_block (r := 4) case648) (nextExponent prefix63 23 6 25 5 (nodeClosed_of_block (r := 4) case651) (nextExponent prefix63 23 7 25 5 (nodeClosed_of_block (r := 4) case654) (finalExponent prefix63 23 8 25 5 (by decide) (by decide +kernel)))))))))

private theorem case657 : CaseRange prefix63 21 25 6 :=
  rangeClosed_append case358 case656

private theorem case659 : CaseRange prefix63 25 29 6 :=
  checkedRange (by decide +kernel)

private theorem case660 : CaseRange prefix63 21 29 6 :=
  rangeClosed_append case657 case659

private theorem case662 : CaseRange prefix112 31 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case665 : CaseRange prefix113 31 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case668 : CaseRange prefix114 31 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case671 : CaseRange prefix115 31 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case674 : CaseRange prefix116 31 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case677 : CaseRange prefix117 31 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case679 : CaseRange prefix63 29 31 6 :=
  onePrime prefix63 29 5 (by decide) (nextExponent prefix63 29 1 31 5 (nodeClosed_of_block (r := 4) case662) (nextExponent prefix63 29 2 31 5 (nodeClosed_of_block (r := 4) case665) (nextExponent prefix63 29 3 31 5 (nodeClosed_of_block (r := 4) case668) (nextExponent prefix63 29 4 31 5 (nodeClosed_of_block (r := 4) case671) (nextExponent prefix63 29 5 31 5 (nodeClosed_of_block (r := 4) case674) (nextExponent prefix63 29 6 31 5 (nodeClosed_of_block (r := 4) case677) (finalExponent prefix63 29 7 31 5 (by decide) (by decide +kernel))))))))

private theorem case681 : CaseRange prefix118 33 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case684 : CaseRange prefix119 33 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case687 : CaseRange prefix120 33 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case690 : CaseRange prefix121 33 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case693 : CaseRange prefix122 33 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case696 : CaseRange prefix123 33 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case698 : CaseRange prefix63 31 33 6 :=
  onePrime prefix63 31 5 (by decide) (nextExponent prefix63 31 1 33 5 (nodeClosed_of_block (r := 4) case681) (nextExponent prefix63 31 2 33 5 (nodeClosed_of_block (r := 4) case684) (nextExponent prefix63 31 3 33 5 (nodeClosed_of_block (r := 4) case687) (nextExponent prefix63 31 4 33 5 (nodeClosed_of_block (r := 4) case690) (nextExponent prefix63 31 5 33 5 (nodeClosed_of_block (r := 4) case693) (nextExponent prefix63 31 6 33 5 (nodeClosed_of_block (r := 4) case696) (finalExponent prefix63 31 7 33 5 (by decide) (by decide +kernel))))))))

private theorem case699 : CaseRange prefix63 29 33 6 :=
  rangeClosed_append case679 case698

private theorem case701 : CaseRange prefix63 33 37 6 :=
  checkedRange (by decide +kernel)

private theorem case702 : CaseRange prefix63 29 37 6 :=
  rangeClosed_append case699 case701

private theorem case703 : CaseRange prefix63 21 37 6 :=
  rangeClosed_append case660 case702

private theorem case705 : CaseRange prefix63 37 53 6 :=
  checkedRange (by decide +kernel)

private theorem case706 : CaseRange prefix63 21 53 6 :=
  rangeClosed_append case703 case705

private theorem case708 : CaseRange prefix63 53 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case709 : CaseRange prefix63 21 (10 ^ 21) 6 :=
  rangeClosed_append case706 case708

private theorem case712 : CaseRange prefix124 21 23 6 :=
  checkedRange (by decide +kernel)

private theorem case714 : CaseRange prefix125 25 43 5 :=
  checkedRange (by decide +kernel)

private theorem case716 : CaseRange prefix125 43 63 5 :=
  checkedRange (by decide +kernel)

private theorem case717 : CaseRange prefix125 25 63 5 :=
  rangeClosed_append case714 case716

private theorem case719 : CaseRange prefix125 63 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case720 : CaseRange prefix125 25 (10 ^ 21) 5 :=
  rangeClosed_append case717 case719

private theorem case723 : CaseRange prefix126 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case726 : CaseRange prefix127 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case729 : CaseRange prefix128 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case732 : CaseRange prefix129 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case735 : CaseRange prefix130 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case737 : CaseRange prefix124 23 25 6 :=
  onePrime prefix124 23 5 (by decide) (nextExponent prefix124 23 1 25 5 (nodeClosed_of_block (r := 4) case720) (nextExponent prefix124 23 2 25 5 (nodeClosed_of_block (r := 4) case723) (nextExponent prefix124 23 3 25 5 (nodeClosed_of_block (r := 4) case726) (nextExponent prefix124 23 4 25 5 (nodeClosed_of_block (r := 4) case729) (nextExponent prefix124 23 5 25 5 (nodeClosed_of_block (r := 4) case732) (nextExponent prefix124 23 6 25 5 (nodeClosed_of_block (r := 4) case735) (finalExponent prefix124 23 7 25 5 (by decide) (by decide +kernel))))))))

private theorem case738 : CaseRange prefix124 21 25 6 :=
  rangeClosed_append case712 case737

private theorem case740 : CaseRange prefix124 25 29 6 :=
  checkedRange (by decide +kernel)

private theorem case741 : CaseRange prefix124 21 29 6 :=
  rangeClosed_append case738 case740

private theorem case743 : CaseRange prefix124 29 37 6 :=
  checkedRange (by decide +kernel)

private theorem case744 : CaseRange prefix124 21 37 6 :=
  rangeClosed_append case741 case743

private theorem case746 : CaseRange prefix124 37 53 6 :=
  checkedRange (by decide +kernel)

private theorem case747 : CaseRange prefix124 21 53 6 :=
  rangeClosed_append case744 case746

private theorem case749 : CaseRange prefix124 53 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case750 : CaseRange prefix124 21 (10 ^ 21) 6 :=
  rangeClosed_append case747 case749

private theorem case753 : CaseRange prefix131 21 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case756 : CaseRange prefix132 21 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case759 : CaseRange prefix133 21 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case762 : CaseRange prefix134 21 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case765 : CaseRange prefix135 21 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case768 : CaseRange prefix136 21 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case770 : CaseRange prefix1 19 21 7 :=
  onePrime prefix1 19 6 (by decide) (nextExponent prefix1 19 1 21 6 (nodeClosed_of_block (r := 5) case709) (nextExponent prefix1 19 2 21 6 (nodeClosed_of_block (r := 5) case750) (nextExponent prefix1 19 3 21 6 (nodeClosed_of_block (r := 5) case753) (nextExponent prefix1 19 4 21 6 (nodeClosed_of_block (r := 5) case756) (nextExponent prefix1 19 5 21 6 (nodeClosed_of_block (r := 5) case759) (nextExponent prefix1 19 6 21 6 (nodeClosed_of_block (r := 5) case762) (nextExponent prefix1 19 7 21 6 (nodeClosed_of_block (r := 5) case765) (nextExponent prefix1 19 8 21 6 (nodeClosed_of_block (r := 5) case768) (finalExponent prefix1 19 9 21 6 (by decide) (by decide +kernel))))))))))

private theorem case771 : CaseRange prefix1 17 21 7 :=
  rangeClosed_append case356 case770

private theorem case772 : CaseRange prefix1 15 21 7 :=
  rangeClosed_append case4 case771

private theorem case774 : CaseRange prefix1 21 23 7 :=
  checkedRange (by decide +kernel)

private theorem case776 : CaseRange prefix137 25 29 6 :=
  checkedRange (by decide +kernel)

private theorem case778 : CaseRange prefix138 31 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case781 : CaseRange prefix139 31 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case784 : CaseRange prefix140 31 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case787 : CaseRange prefix141 31 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case790 : CaseRange prefix142 31 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case793 : CaseRange prefix143 31 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case795 : CaseRange prefix137 29 31 6 :=
  onePrime prefix137 29 5 (by decide) (nextExponent prefix137 29 1 31 5 (nodeClosed_of_block (r := 4) case778) (nextExponent prefix137 29 2 31 5 (nodeClosed_of_block (r := 4) case781) (nextExponent prefix137 29 3 31 5 (nodeClosed_of_block (r := 4) case784) (nextExponent prefix137 29 4 31 5 (nodeClosed_of_block (r := 4) case787) (nextExponent prefix137 29 5 31 5 (nodeClosed_of_block (r := 4) case790) (nextExponent prefix137 29 6 31 5 (nodeClosed_of_block (r := 4) case793) (finalExponent prefix137 29 7 31 5 (by decide) (by decide +kernel))))))))

private theorem case797 : CaseRange prefix137 31 33 6 :=
  checkedRange (by decide +kernel)

private theorem case798 : CaseRange prefix137 29 33 6 :=
  rangeClosed_append case795 case797

private theorem case799 : CaseRange prefix137 25 33 6 :=
  rangeClosed_append case776 case798

private theorem case801 : CaseRange prefix137 33 43 6 :=
  checkedRange (by decide +kernel)

private theorem case802 : CaseRange prefix137 25 43 6 :=
  rangeClosed_append case799 case801

private theorem case804 : CaseRange prefix137 43 63 6 :=
  checkedRange (by decide +kernel)

private theorem case805 : CaseRange prefix137 25 63 6 :=
  rangeClosed_append case802 case804

private theorem case807 : CaseRange prefix137 63 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case808 : CaseRange prefix137 25 (10 ^ 21) 6 :=
  rangeClosed_append case805 case807

private theorem case811 : CaseRange prefix144 25 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case814 : CaseRange prefix145 25 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case817 : CaseRange prefix146 25 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case820 : CaseRange prefix147 25 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case823 : CaseRange prefix148 25 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case826 : CaseRange prefix149 25 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case828 : CaseRange prefix1 23 25 7 :=
  onePrime prefix1 23 6 (by decide) (nextExponent prefix1 23 1 25 6 (nodeClosed_of_block (r := 5) case808) (nextExponent prefix1 23 2 25 6 (nodeClosed_of_block (r := 5) case811) (nextExponent prefix1 23 3 25 6 (nodeClosed_of_block (r := 5) case814) (nextExponent prefix1 23 4 25 6 (nodeClosed_of_block (r := 5) case817) (nextExponent prefix1 23 5 25 6 (nodeClosed_of_block (r := 5) case820) (nextExponent prefix1 23 6 25 6 (nodeClosed_of_block (r := 5) case823) (nextExponent prefix1 23 7 25 6 (nodeClosed_of_block (r := 5) case826) (finalExponent prefix1 23 8 25 6 (by decide) (by decide +kernel)))))))))

private theorem case830 : CaseRange prefix1 25 27 7 :=
  checkedRange (by decide +kernel)

private theorem case831 : CaseRange prefix1 23 27 7 :=
  rangeClosed_append case828 case830

private theorem case832 : CaseRange prefix1 21 27 7 :=
  rangeClosed_append case774 case831

private theorem case833 : CaseRange prefix1 15 27 7 :=
  rangeClosed_append case772 case832

private theorem case835 : CaseRange prefix1 27 39 7 :=
  checkedRange (by decide +kernel)

private theorem case836 : CaseRange prefix1 15 39 7 :=
  rangeClosed_append case833 case835

private theorem case838 : CaseRange prefix1 39 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case839 : CaseRange prefix1 15 (10 ^ 21) 7 :=
  rangeClosed_append case836 case838

private theorem case842 : CaseRange prefix150 15 17 7 :=
  checkedRange (by decide +kernel)

private theorem case844 : CaseRange prefix151 19 21 6 :=
  checkedRange (by decide +kernel)

private theorem case846 : CaseRange prefix151 21 25 6 :=
  checkedRange (by decide +kernel)

private theorem case847 : CaseRange prefix151 19 25 6 :=
  rangeClosed_append case844 case846

private theorem case849 : CaseRange prefix151 25 33 6 :=
  checkedRange (by decide +kernel)

private theorem case850 : CaseRange prefix151 19 33 6 :=
  rangeClosed_append case847 case849

private theorem case852 : CaseRange prefix151 33 49 6 :=
  checkedRange (by decide +kernel)

private theorem case853 : CaseRange prefix151 19 49 6 :=
  rangeClosed_append case850 case852

private theorem case855 : CaseRange prefix151 49 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case856 : CaseRange prefix151 19 (10 ^ 21) 6 :=
  rangeClosed_append case853 case855

private theorem case859 : CaseRange prefix152 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case862 : CaseRange prefix153 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case865 : CaseRange prefix154 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case868 : CaseRange prefix155 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case871 : CaseRange prefix156 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case874 : CaseRange prefix157 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case876 : CaseRange prefix150 17 19 7 :=
  onePrime prefix150 17 6 (by decide) (nextExponent prefix150 17 1 19 6 (nodeClosed_of_block (r := 5) case856) (nextExponent prefix150 17 2 19 6 (nodeClosed_of_block (r := 5) case859) (nextExponent prefix150 17 3 19 6 (nodeClosed_of_block (r := 5) case862) (nextExponent prefix150 17 4 19 6 (nodeClosed_of_block (r := 5) case865) (nextExponent prefix150 17 5 19 6 (nodeClosed_of_block (r := 5) case868) (nextExponent prefix150 17 6 19 6 (nodeClosed_of_block (r := 5) case871) (nextExponent prefix150 17 7 19 6 (nodeClosed_of_block (r := 5) case874) (finalExponent prefix150 17 8 19 6 (by decide) (by decide +kernel)))))))))

private theorem case878 : CaseRange prefix158 21 23 6 :=
  checkedRange (by decide +kernel)

private theorem case880 : CaseRange prefix159 25 33 5 :=
  checkedRange (by decide +kernel)

private theorem case882 : CaseRange prefix159 33 43 5 :=
  checkedRange (by decide +kernel)

private theorem case883 : CaseRange prefix159 25 43 5 :=
  rangeClosed_append case880 case882

private theorem case885 : CaseRange prefix159 43 63 5 :=
  checkedRange (by decide +kernel)

private theorem case886 : CaseRange prefix159 25 63 5 :=
  rangeClosed_append case883 case885

private theorem case888 : CaseRange prefix159 63 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case889 : CaseRange prefix159 25 (10 ^ 21) 5 :=
  rangeClosed_append case886 case888

private theorem case892 : CaseRange prefix160 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case895 : CaseRange prefix161 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case898 : CaseRange prefix162 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case901 : CaseRange prefix163 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case904 : CaseRange prefix164 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case906 : CaseRange prefix158 23 25 6 :=
  onePrime prefix158 23 5 (by decide) (nextExponent prefix158 23 1 25 5 (nodeClosed_of_block (r := 4) case889) (nextExponent prefix158 23 2 25 5 (nodeClosed_of_block (r := 4) case892) (nextExponent prefix158 23 3 25 5 (nodeClosed_of_block (r := 4) case895) (nextExponent prefix158 23 4 25 5 (nodeClosed_of_block (r := 4) case898) (nextExponent prefix158 23 5 25 5 (nodeClosed_of_block (r := 4) case901) (nextExponent prefix158 23 6 25 5 (nodeClosed_of_block (r := 4) case904) (finalExponent prefix158 23 7 25 5 (by decide) (by decide +kernel))))))))

private theorem case907 : CaseRange prefix158 21 25 6 :=
  rangeClosed_append case878 case906

private theorem case909 : CaseRange prefix158 25 29 6 :=
  checkedRange (by decide +kernel)

private theorem case910 : CaseRange prefix158 21 29 6 :=
  rangeClosed_append case907 case909

private theorem case912 : CaseRange prefix165 31 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case915 : CaseRange prefix166 31 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case918 : CaseRange prefix167 31 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case921 : CaseRange prefix168 31 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case924 : CaseRange prefix169 31 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case926 : CaseRange prefix158 29 31 6 :=
  onePrime prefix158 29 5 (by decide) (nextExponent prefix158 29 1 31 5 (nodeClosed_of_block (r := 4) case912) (nextExponent prefix158 29 2 31 5 (nodeClosed_of_block (r := 4) case915) (nextExponent prefix158 29 3 31 5 (nodeClosed_of_block (r := 4) case918) (nextExponent prefix158 29 4 31 5 (nodeClosed_of_block (r := 4) case921) (nextExponent prefix158 29 5 31 5 (nodeClosed_of_block (r := 4) case924) (finalExponent prefix158 29 6 31 5 (by decide) (by decide +kernel)))))))

private theorem case928 : CaseRange prefix158 31 33 6 :=
  checkedRange (by decide +kernel)

private theorem case929 : CaseRange prefix158 29 33 6 :=
  rangeClosed_append case926 case928

private theorem case931 : CaseRange prefix158 33 37 6 :=
  checkedRange (by decide +kernel)

private theorem case932 : CaseRange prefix158 29 37 6 :=
  rangeClosed_append case929 case931

private theorem case933 : CaseRange prefix158 21 37 6 :=
  rangeClosed_append case910 case932

private theorem case935 : CaseRange prefix158 37 53 6 :=
  checkedRange (by decide +kernel)

private theorem case936 : CaseRange prefix158 21 53 6 :=
  rangeClosed_append case933 case935

private theorem case938 : CaseRange prefix158 53 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case939 : CaseRange prefix158 21 (10 ^ 21) 6 :=
  rangeClosed_append case936 case938

private theorem case942 : CaseRange prefix170 21 29 6 :=
  checkedRange (by decide +kernel)

private theorem case944 : CaseRange prefix170 29 37 6 :=
  checkedRange (by decide +kernel)

private theorem case945 : CaseRange prefix170 21 37 6 :=
  rangeClosed_append case942 case944

private theorem case947 : CaseRange prefix170 37 53 6 :=
  checkedRange (by decide +kernel)

private theorem case948 : CaseRange prefix170 21 53 6 :=
  rangeClosed_append case945 case947

private theorem case950 : CaseRange prefix170 53 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case951 : CaseRange prefix170 21 (10 ^ 21) 6 :=
  rangeClosed_append case948 case950

private theorem case954 : CaseRange prefix171 21 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case957 : CaseRange prefix172 21 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case960 : CaseRange prefix173 21 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case963 : CaseRange prefix174 21 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case966 : CaseRange prefix175 21 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case968 : CaseRange prefix150 19 21 7 :=
  onePrime prefix150 19 6 (by decide) (nextExponent prefix150 19 1 21 6 (nodeClosed_of_block (r := 5) case939) (nextExponent prefix150 19 2 21 6 (nodeClosed_of_block (r := 5) case951) (nextExponent prefix150 19 3 21 6 (nodeClosed_of_block (r := 5) case954) (nextExponent prefix150 19 4 21 6 (nodeClosed_of_block (r := 5) case957) (nextExponent prefix150 19 5 21 6 (nodeClosed_of_block (r := 5) case960) (nextExponent prefix150 19 6 21 6 (nodeClosed_of_block (r := 5) case963) (nextExponent prefix150 19 7 21 6 (nodeClosed_of_block (r := 5) case966) (finalExponent prefix150 19 8 21 6 (by decide) (by decide +kernel)))))))))

private theorem case969 : CaseRange prefix150 17 21 7 :=
  rangeClosed_append case876 case968

private theorem case970 : CaseRange prefix150 15 21 7 :=
  rangeClosed_append case842 case969

private theorem case972 : CaseRange prefix150 21 23 7 :=
  checkedRange (by decide +kernel)

private theorem case974 : CaseRange prefix176 25 29 6 :=
  checkedRange (by decide +kernel)

private theorem case976 : CaseRange prefix176 29 31 6 :=
  checkedRange (by decide +kernel)

private theorem case978 : CaseRange prefix176 31 33 6 :=
  checkedRange (by decide +kernel)

private theorem case979 : CaseRange prefix176 29 33 6 :=
  rangeClosed_append case976 case978

private theorem case980 : CaseRange prefix176 25 33 6 :=
  rangeClosed_append case974 case979

private theorem case982 : CaseRange prefix176 33 43 6 :=
  checkedRange (by decide +kernel)

private theorem case983 : CaseRange prefix176 25 43 6 :=
  rangeClosed_append case980 case982

private theorem case985 : CaseRange prefix176 43 63 6 :=
  checkedRange (by decide +kernel)

private theorem case986 : CaseRange prefix176 25 63 6 :=
  rangeClosed_append case983 case985

private theorem case988 : CaseRange prefix176 63 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case989 : CaseRange prefix176 25 (10 ^ 21) 6 :=
  rangeClosed_append case986 case988

private theorem case992 : CaseRange prefix177 25 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case995 : CaseRange prefix178 25 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case998 : CaseRange prefix179 25 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1001 : CaseRange prefix180 25 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1004 : CaseRange prefix181 25 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1006 : CaseRange prefix150 23 25 7 :=
  onePrime prefix150 23 6 (by decide) (nextExponent prefix150 23 1 25 6 (nodeClosed_of_block (r := 5) case989) (nextExponent prefix150 23 2 25 6 (nodeClosed_of_block (r := 5) case992) (nextExponent prefix150 23 3 25 6 (nodeClosed_of_block (r := 5) case995) (nextExponent prefix150 23 4 25 6 (nodeClosed_of_block (r := 5) case998) (nextExponent prefix150 23 5 25 6 (nodeClosed_of_block (r := 5) case1001) (nextExponent prefix150 23 6 25 6 (nodeClosed_of_block (r := 5) case1004) (finalExponent prefix150 23 7 25 6 (by decide) (by decide +kernel))))))))

private theorem case1008 : CaseRange prefix150 25 27 7 :=
  checkedRange (by decide +kernel)

private theorem case1009 : CaseRange prefix150 23 27 7 :=
  rangeClosed_append case1006 case1008

private theorem case1010 : CaseRange prefix150 21 27 7 :=
  rangeClosed_append case972 case1009

private theorem case1011 : CaseRange prefix150 15 27 7 :=
  rangeClosed_append case970 case1010

private theorem case1013 : CaseRange prefix150 27 39 7 :=
  checkedRange (by decide +kernel)

private theorem case1014 : CaseRange prefix150 15 39 7 :=
  rangeClosed_append case1011 case1013

private theorem case1016 : CaseRange prefix150 39 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1017 : CaseRange prefix150 15 (10 ^ 21) 7 :=
  rangeClosed_append case1014 case1016

private theorem case1020 : CaseRange prefix182 15 17 7 :=
  checkedRange (by decide +kernel)

private theorem case1022 : CaseRange prefix182 17 19 7 :=
  checkedRange (by decide +kernel)

private theorem case1024 : CaseRange prefix183 21 29 6 :=
  checkedRange (by decide +kernel)

private theorem case1026 : CaseRange prefix183 29 37 6 :=
  checkedRange (by decide +kernel)

private theorem case1027 : CaseRange prefix183 21 37 6 :=
  rangeClosed_append case1024 case1026

private theorem case1029 : CaseRange prefix183 37 53 6 :=
  checkedRange (by decide +kernel)

private theorem case1030 : CaseRange prefix183 21 53 6 :=
  rangeClosed_append case1027 case1029

private theorem case1032 : CaseRange prefix183 53 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1033 : CaseRange prefix183 21 (10 ^ 21) 6 :=
  rangeClosed_append case1030 case1032

private theorem case1036 : CaseRange prefix184 21 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1039 : CaseRange prefix185 21 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1042 : CaseRange prefix186 21 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1045 : CaseRange prefix187 21 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1048 : CaseRange prefix188 21 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1050 : CaseRange prefix182 19 21 7 :=
  onePrime prefix182 19 6 (by decide) (nextExponent prefix182 19 1 21 6 (nodeClosed_of_block (r := 5) case1033) (nextExponent prefix182 19 2 21 6 (nodeClosed_of_block (r := 5) case1036) (nextExponent prefix182 19 3 21 6 (nodeClosed_of_block (r := 5) case1039) (nextExponent prefix182 19 4 21 6 (nodeClosed_of_block (r := 5) case1042) (nextExponent prefix182 19 5 21 6 (nodeClosed_of_block (r := 5) case1045) (nextExponent prefix182 19 6 21 6 (nodeClosed_of_block (r := 5) case1048) (finalExponent prefix182 19 7 21 6 (by decide) (by decide +kernel))))))))

private theorem case1051 : CaseRange prefix182 17 21 7 :=
  rangeClosed_append case1022 case1050

private theorem case1052 : CaseRange prefix182 15 21 7 :=
  rangeClosed_append case1020 case1051

private theorem case1054 : CaseRange prefix182 21 27 7 :=
  checkedRange (by decide +kernel)

private theorem case1055 : CaseRange prefix182 15 27 7 :=
  rangeClosed_append case1052 case1054

private theorem case1057 : CaseRange prefix182 27 39 7 :=
  checkedRange (by decide +kernel)

private theorem case1058 : CaseRange prefix182 15 39 7 :=
  rangeClosed_append case1055 case1057

private theorem case1060 : CaseRange prefix182 39 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1061 : CaseRange prefix182 15 (10 ^ 21) 7 :=
  rangeClosed_append case1058 case1060

private theorem case1064 : CaseRange prefix189 15 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1067 : CaseRange prefix190 15 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1070 : CaseRange prefix191 15 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1073 : CaseRange prefix192 15 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1076 : CaseRange prefix193 15 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1079 : CaseRange prefix194 15 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1081 : CaseRange prefix0 13 15 8 :=
  onePrime prefix0 13 7 (by decide) (nextExponent prefix0 13 1 15 7 (nodeClosed_of_block (r := 6) case839) (nextExponent prefix0 13 2 15 7 (nodeClosed_of_block (r := 6) case1017) (nextExponent prefix0 13 3 15 7 (nodeClosed_of_block (r := 6) case1061) (nextExponent prefix0 13 4 15 7 (nodeClosed_of_block (r := 6) case1064) (nextExponent prefix0 13 5 15 7 (nodeClosed_of_block (r := 6) case1067) (nextExponent prefix0 13 6 15 7 (nodeClosed_of_block (r := 6) case1070) (nextExponent prefix0 13 7 15 7 (nodeClosed_of_block (r := 6) case1073) (nextExponent prefix0 13 8 15 7 (nodeClosed_of_block (r := 6) case1076) (nextExponent prefix0 13 9 15 7 (nodeClosed_of_block (r := 6) case1079) (finalExponent prefix0 13 10 15 7 (by decide) (by decide +kernel)))))))))))

private theorem case1083 : CaseRange prefix0 15 17 8 :=
  checkedRange (by decide +kernel)

private theorem case1084 : CaseRange prefix0 13 17 8 :=
  rangeClosed_append case1081 case1083

private theorem case1086 : CaseRange prefix195 21 23 6 :=
  checkedRange (by decide +kernel)

private theorem case1088 : CaseRange prefix196 25 29 5 :=
  checkedRange (by decide +kernel)

private theorem case1090 : CaseRange prefix197 31 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case1093 : CaseRange prefix198 31 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case1096 : CaseRange prefix199 31 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case1099 : CaseRange prefix200 31 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case1102 : CaseRange prefix201 31 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case1105 : CaseRange prefix202 31 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case1107 : CaseRange prefix196 29 31 5 :=
  onePrime prefix196 29 4 (by decide) (nextExponent prefix196 29 1 31 4 (nodeClosed_of_block (r := 3) case1090) (nextExponent prefix196 29 2 31 4 (nodeClosed_of_block (r := 3) case1093) (nextExponent prefix196 29 3 31 4 (nodeClosed_of_block (r := 3) case1096) (nextExponent prefix196 29 4 31 4 (nodeClosed_of_block (r := 3) case1099) (nextExponent prefix196 29 5 31 4 (nodeClosed_of_block (r := 3) case1102) (nextExponent prefix196 29 6 31 4 (nodeClosed_of_block (r := 3) case1105) (finalExponent prefix196 29 7 31 4 (by decide) (by decide +kernel))))))))

private theorem case1109 : CaseRange prefix196 31 33 5 :=
  checkedRange (by decide +kernel)

private theorem case1110 : CaseRange prefix196 29 33 5 :=
  rangeClosed_append case1107 case1109

private theorem case1111 : CaseRange prefix196 25 33 5 :=
  rangeClosed_append case1088 case1110

private theorem case1113 : CaseRange prefix196 33 43 5 :=
  checkedRange (by decide +kernel)

private theorem case1114 : CaseRange prefix196 25 43 5 :=
  rangeClosed_append case1111 case1113

private theorem case1116 : CaseRange prefix196 43 63 5 :=
  checkedRange (by decide +kernel)

private theorem case1117 : CaseRange prefix196 25 63 5 :=
  rangeClosed_append case1114 case1116

private theorem case1119 : CaseRange prefix196 63 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1120 : CaseRange prefix196 25 (10 ^ 21) 5 :=
  rangeClosed_append case1117 case1119

private theorem case1123 : CaseRange prefix203 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1126 : CaseRange prefix204 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1129 : CaseRange prefix205 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1132 : CaseRange prefix206 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1135 : CaseRange prefix207 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1138 : CaseRange prefix208 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1140 : CaseRange prefix195 23 25 6 :=
  onePrime prefix195 23 5 (by decide) (nextExponent prefix195 23 1 25 5 (nodeClosed_of_block (r := 4) case1120) (nextExponent prefix195 23 2 25 5 (nodeClosed_of_block (r := 4) case1123) (nextExponent prefix195 23 3 25 5 (nodeClosed_of_block (r := 4) case1126) (nextExponent prefix195 23 4 25 5 (nodeClosed_of_block (r := 4) case1129) (nextExponent prefix195 23 5 25 5 (nodeClosed_of_block (r := 4) case1132) (nextExponent prefix195 23 6 25 5 (nodeClosed_of_block (r := 4) case1135) (nextExponent prefix195 23 7 25 5 (nodeClosed_of_block (r := 4) case1138) (finalExponent prefix195 23 8 25 5 (by decide) (by decide +kernel)))))))))

private theorem case1141 : CaseRange prefix195 21 25 6 :=
  rangeClosed_append case1086 case1140

private theorem case1143 : CaseRange prefix195 25 29 6 :=
  checkedRange (by decide +kernel)

private theorem case1144 : CaseRange prefix195 21 29 6 :=
  rangeClosed_append case1141 case1143

private theorem case1146 : CaseRange prefix195 29 37 6 :=
  checkedRange (by decide +kernel)

private theorem case1147 : CaseRange prefix195 21 37 6 :=
  rangeClosed_append case1144 case1146

private theorem case1149 : CaseRange prefix195 37 53 6 :=
  checkedRange (by decide +kernel)

private theorem case1150 : CaseRange prefix195 21 53 6 :=
  rangeClosed_append case1147 case1149

private theorem case1152 : CaseRange prefix195 53 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1153 : CaseRange prefix195 21 (10 ^ 21) 6 :=
  rangeClosed_append case1150 case1152

private theorem case1156 : CaseRange prefix209 21 29 6 :=
  checkedRange (by decide +kernel)

private theorem case1158 : CaseRange prefix209 29 37 6 :=
  checkedRange (by decide +kernel)

private theorem case1159 : CaseRange prefix209 21 37 6 :=
  rangeClosed_append case1156 case1158

private theorem case1161 : CaseRange prefix209 37 53 6 :=
  checkedRange (by decide +kernel)

private theorem case1162 : CaseRange prefix209 21 53 6 :=
  rangeClosed_append case1159 case1161

private theorem case1164 : CaseRange prefix209 53 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1165 : CaseRange prefix209 21 (10 ^ 21) 6 :=
  rangeClosed_append case1162 case1164

private theorem case1168 : CaseRange prefix210 21 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1171 : CaseRange prefix211 21 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1174 : CaseRange prefix212 21 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1177 : CaseRange prefix213 21 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1180 : CaseRange prefix214 21 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1182 : CaseRange prefix215 19 21 7 :=
  onePrime prefix215 19 6 (by decide) (nextExponent prefix215 19 1 21 6 (nodeClosed_of_block (r := 5) case1153) (nextExponent prefix215 19 2 21 6 (nodeClosed_of_block (r := 5) case1165) (nextExponent prefix215 19 3 21 6 (nodeClosed_of_block (r := 5) case1168) (nextExponent prefix215 19 4 21 6 (nodeClosed_of_block (r := 5) case1171) (nextExponent prefix215 19 5 21 6 (nodeClosed_of_block (r := 5) case1174) (nextExponent prefix215 19 6 21 6 (nodeClosed_of_block (r := 5) case1177) (nextExponent prefix215 19 7 21 6 (nodeClosed_of_block (r := 5) case1180) (finalExponent prefix215 19 8 21 6 (by decide) (by decide +kernel)))))))))

private theorem case1184 : CaseRange prefix215 21 25 7 :=
  checkedRange (by decide +kernel)

private theorem case1185 : CaseRange prefix215 19 25 7 :=
  rangeClosed_append case1182 case1184

private theorem case1187 : CaseRange prefix215 25 33 7 :=
  checkedRange (by decide +kernel)

private theorem case1188 : CaseRange prefix215 19 33 7 :=
  rangeClosed_append case1185 case1187

private theorem case1190 : CaseRange prefix215 33 49 7 :=
  checkedRange (by decide +kernel)

private theorem case1191 : CaseRange prefix215 19 49 7 :=
  rangeClosed_append case1188 case1190

private theorem case1193 : CaseRange prefix215 49 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1194 : CaseRange prefix215 19 (10 ^ 21) 7 :=
  rangeClosed_append case1191 case1193

private theorem case1197 : CaseRange prefix216 21 23 6 :=
  checkedRange (by decide +kernel)

private theorem case1199 : CaseRange prefix217 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1202 : CaseRange prefix218 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1205 : CaseRange prefix219 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1208 : CaseRange prefix220 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1211 : CaseRange prefix221 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1214 : CaseRange prefix222 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1216 : CaseRange prefix216 23 25 6 :=
  onePrime prefix216 23 5 (by decide) (nextExponent prefix216 23 1 25 5 (nodeClosed_of_block (r := 4) case1199) (nextExponent prefix216 23 2 25 5 (nodeClosed_of_block (r := 4) case1202) (nextExponent prefix216 23 3 25 5 (nodeClosed_of_block (r := 4) case1205) (nextExponent prefix216 23 4 25 5 (nodeClosed_of_block (r := 4) case1208) (nextExponent prefix216 23 5 25 5 (nodeClosed_of_block (r := 4) case1211) (nextExponent prefix216 23 6 25 5 (nodeClosed_of_block (r := 4) case1214) (finalExponent prefix216 23 7 25 5 (by decide) (by decide +kernel))))))))

private theorem case1217 : CaseRange prefix216 21 25 6 :=
  rangeClosed_append case1197 case1216

private theorem case1219 : CaseRange prefix216 25 29 6 :=
  checkedRange (by decide +kernel)

private theorem case1220 : CaseRange prefix216 21 29 6 :=
  rangeClosed_append case1217 case1219

private theorem case1222 : CaseRange prefix216 29 37 6 :=
  checkedRange (by decide +kernel)

private theorem case1223 : CaseRange prefix216 21 37 6 :=
  rangeClosed_append case1220 case1222

private theorem case1225 : CaseRange prefix216 37 53 6 :=
  checkedRange (by decide +kernel)

private theorem case1226 : CaseRange prefix216 21 53 6 :=
  rangeClosed_append case1223 case1225

private theorem case1228 : CaseRange prefix216 53 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1229 : CaseRange prefix216 21 (10 ^ 21) 6 :=
  rangeClosed_append case1226 case1228

private theorem case1232 : CaseRange prefix223 21 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1235 : CaseRange prefix224 21 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1238 : CaseRange prefix225 21 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1241 : CaseRange prefix226 21 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1244 : CaseRange prefix227 21 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1246 : CaseRange prefix228 19 21 7 :=
  onePrime prefix228 19 6 (by decide) (nextExponent prefix228 19 1 21 6 (nodeClosed_of_block (r := 5) case1229) (nextExponent prefix228 19 2 21 6 (nodeClosed_of_block (r := 5) case1232) (nextExponent prefix228 19 3 21 6 (nodeClosed_of_block (r := 5) case1235) (nextExponent prefix228 19 4 21 6 (nodeClosed_of_block (r := 5) case1238) (nextExponent prefix228 19 5 21 6 (nodeClosed_of_block (r := 5) case1241) (nextExponent prefix228 19 6 21 6 (nodeClosed_of_block (r := 5) case1244) (finalExponent prefix228 19 7 21 6 (by decide) (by decide +kernel))))))))

private theorem case1248 : CaseRange prefix228 21 25 7 :=
  checkedRange (by decide +kernel)

private theorem case1249 : CaseRange prefix228 19 25 7 :=
  rangeClosed_append case1246 case1248

private theorem case1251 : CaseRange prefix228 25 33 7 :=
  checkedRange (by decide +kernel)

private theorem case1252 : CaseRange prefix228 19 33 7 :=
  rangeClosed_append case1249 case1251

private theorem case1254 : CaseRange prefix228 33 49 7 :=
  checkedRange (by decide +kernel)

private theorem case1255 : CaseRange prefix228 19 49 7 :=
  rangeClosed_append case1252 case1254

private theorem case1257 : CaseRange prefix228 49 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1258 : CaseRange prefix228 19 (10 ^ 21) 7 :=
  rangeClosed_append case1255 case1257

private theorem case1261 : CaseRange prefix229 19 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1264 : CaseRange prefix230 19 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1267 : CaseRange prefix231 19 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1270 : CaseRange prefix232 19 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1273 : CaseRange prefix233 19 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1276 : CaseRange prefix234 19 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1278 : CaseRange prefix0 17 19 8 :=
  onePrime prefix0 17 7 (by decide) (nextExponent prefix0 17 1 19 7 (nodeClosed_of_block (r := 6) case1194) (nextExponent prefix0 17 2 19 7 (nodeClosed_of_block (r := 6) case1258) (nextExponent prefix0 17 3 19 7 (nodeClosed_of_block (r := 6) case1261) (nextExponent prefix0 17 4 19 7 (nodeClosed_of_block (r := 6) case1264) (nextExponent prefix0 17 5 19 7 (nodeClosed_of_block (r := 6) case1267) (nextExponent prefix0 17 6 19 7 (nodeClosed_of_block (r := 6) case1270) (nextExponent prefix0 17 7 19 7 (nodeClosed_of_block (r := 6) case1273) (nextExponent prefix0 17 8 19 7 (nodeClosed_of_block (r := 6) case1276) (finalExponent prefix0 17 9 19 7 (by decide) (by decide +kernel))))))))))

private theorem case1280 : CaseRange prefix0 19 21 8 :=
  checkedRange (by decide +kernel)

private theorem case1281 : CaseRange prefix0 17 21 8 :=
  rangeClosed_append case1278 case1280

private theorem case1282 : CaseRange prefix0 13 21 8 :=
  rangeClosed_append case1084 case1281

private theorem case1283 : CaseRange prefix0 7 21 8 :=
  rangeClosed_append case2 case1282

private theorem case1285 : CaseRange prefix0 21 35 8 :=
  checkedRange (by decide +kernel)

private theorem case1286 : CaseRange prefix0 7 35 8 :=
  rangeClosed_append case1283 case1285

private theorem case1288 : CaseRange prefix0 35 (10 ^ 21) 8 :=
  checkedRange (by decide +kernel)

private theorem case1289 : CaseRange prefix0 7 (10 ^ 21) 8 :=
  rangeClosed_append case1286 case1288

private theorem case1292 : CaseRange prefix235 9 19 7 :=
  checkedRange (by decide +kernel)

private theorem case1294 : CaseRange prefix235 19 35 7 :=
  checkedRange (by decide +kernel)

private theorem case1296 : CaseRange prefix235 35 37 7 :=
  checkedRange (by decide +kernel)

private theorem case1298 : CaseRange prefix236 39 43 6 :=
  checkedRange (by decide +kernel)

private theorem case1300 : CaseRange prefix237 45 141 5 :=
  checkedRange (by decide +kernel)

private theorem case1302 : CaseRange prefix237 141 389 5 :=
  checkedRange (by decide +kernel)

private theorem case1304 : CaseRange prefix237 389 637 5 :=
  checkedRange (by decide +kernel)

private theorem case1305 : CaseRange prefix237 141 637 5 :=
  rangeClosed_append case1302 case1304

private theorem case1307 : CaseRange prefix237 637 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1308 : CaseRange prefix237 141 (10 ^ 21) 5 :=
  rangeClosed_append case1305 case1307

private theorem case1309 : CaseRange prefix237 45 (10 ^ 21) 5 :=
  rangeClosed_append case1300 case1308

private theorem case1312 : CaseRange prefix238 45 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1315 : CaseRange prefix239 45 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1318 : CaseRange prefix240 45 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1321 : CaseRange prefix241 45 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1323 : CaseRange prefix236 43 45 6 :=
  onePrime prefix236 43 5 (by decide) (nextExponent prefix236 43 1 45 5 (nodeClosed_of_block (r := 4) case1309) (nextExponent prefix236 43 2 45 5 (nodeClosed_of_block (r := 4) case1312) (nextExponent prefix236 43 3 45 5 (nodeClosed_of_block (r := 4) case1315) (nextExponent prefix236 43 4 45 5 (nodeClosed_of_block (r := 4) case1318) (nextExponent prefix236 43 5 45 5 (nodeClosed_of_block (r := 4) case1321) (finalExponent prefix236 43 6 45 5 (by decide) (by decide +kernel)))))))

private theorem case1325 : CaseRange prefix236 45 47 6 :=
  checkedRange (by decide +kernel)

private theorem case1326 : CaseRange prefix236 43 47 6 :=
  rangeClosed_append case1323 case1325

private theorem case1327 : CaseRange prefix236 39 47 6 :=
  rangeClosed_append case1298 case1326

private theorem case1329 : CaseRange prefix236 47 55 6 :=
  checkedRange (by decide +kernel)

private theorem case1330 : CaseRange prefix236 39 55 6 :=
  rangeClosed_append case1327 case1329

private theorem case1332 : CaseRange prefix236 55 59 6 :=
  checkedRange (by decide +kernel)

private theorem case1334 : CaseRange prefix236 59 61 6 :=
  checkedRange (by decide +kernel)

private theorem case1336 : CaseRange prefix242 63 73 5 :=
  checkedRange (by decide +kernel)

private theorem case1338 : CaseRange prefix242 73 137 5 :=
  checkedRange (by decide +kernel)

private theorem case1340 : CaseRange prefix242 137 201 5 :=
  checkedRange (by decide +kernel)

private theorem case1341 : CaseRange prefix242 73 201 5 :=
  rangeClosed_append case1338 case1340

private theorem case1343 : CaseRange prefix242 201 331 5 :=
  checkedRange (by decide +kernel)

private theorem case1344 : CaseRange prefix242 73 331 5 :=
  rangeClosed_append case1341 case1343

private theorem case1346 : CaseRange prefix242 331 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1347 : CaseRange prefix242 73 (10 ^ 21) 5 :=
  rangeClosed_append case1344 case1346

private theorem case1348 : CaseRange prefix242 63 (10 ^ 21) 5 :=
  rangeClosed_append case1336 case1347

private theorem case1351 : CaseRange prefix243 63 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1354 : CaseRange prefix244 63 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1357 : CaseRange prefix245 63 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1359 : CaseRange prefix236 61 63 6 :=
  onePrime prefix236 61 5 (by decide) (nextExponent prefix236 61 1 63 5 (nodeClosed_of_block (r := 4) case1348) (nextExponent prefix236 61 2 63 5 (nodeClosed_of_block (r := 4) case1351) (nextExponent prefix236 61 3 63 5 (nodeClosed_of_block (r := 4) case1354) (nextExponent prefix236 61 4 63 5 (nodeClosed_of_block (r := 4) case1357) (finalExponent prefix236 61 5 63 5 (by decide) (by decide +kernel))))))

private theorem case1360 : CaseRange prefix236 59 63 6 :=
  rangeClosed_append case1334 case1359

private theorem case1361 : CaseRange prefix236 55 63 6 :=
  rangeClosed_append case1332 case1360

private theorem case1363 : CaseRange prefix236 63 67 6 :=
  checkedRange (by decide +kernel)

private theorem case1365 : CaseRange prefix236 67 69 6 :=
  checkedRange (by decide +kernel)

private theorem case1367 : CaseRange prefix236 69 73 6 :=
  checkedRange (by decide +kernel)

private theorem case1368 : CaseRange prefix236 67 73 6 :=
  rangeClosed_append case1365 case1367

private theorem case1369 : CaseRange prefix236 63 73 6 :=
  rangeClosed_append case1363 case1368

private theorem case1370 : CaseRange prefix236 55 73 6 :=
  rangeClosed_append case1361 case1369

private theorem case1371 : CaseRange prefix236 39 73 6 :=
  rangeClosed_append case1330 case1370

private theorem case1373 : CaseRange prefix236 73 109 6 :=
  checkedRange (by decide +kernel)

private theorem case1374 : CaseRange prefix236 39 109 6 :=
  rangeClosed_append case1371 case1373

private theorem case1376 : CaseRange prefix236 109 179 6 :=
  checkedRange (by decide +kernel)

private theorem case1377 : CaseRange prefix236 39 179 6 :=
  rangeClosed_append case1374 case1376

private theorem case1379 : CaseRange prefix236 179 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1380 : CaseRange prefix236 39 (10 ^ 21) 6 :=
  rangeClosed_append case1377 case1379

private theorem case1383 : CaseRange prefix246 39 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1386 : CaseRange prefix247 39 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1389 : CaseRange prefix248 39 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1392 : CaseRange prefix249 39 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1394 : CaseRange prefix235 37 39 7 :=
  onePrime prefix235 37 6 (by decide) (nextExponent prefix235 37 1 39 6 (nodeClosed_of_block (r := 5) case1380) (nextExponent prefix235 37 2 39 6 (nodeClosed_of_block (r := 5) case1383) (nextExponent prefix235 37 3 39 6 (nodeClosed_of_block (r := 5) case1386) (nextExponent prefix235 37 4 39 6 (nodeClosed_of_block (r := 5) case1389) (nextExponent prefix235 37 5 39 6 (nodeClosed_of_block (r := 5) case1392) (finalExponent prefix235 37 6 39 6 (by decide) (by decide +kernel)))))))

private theorem case1395 : CaseRange prefix235 35 39 7 :=
  rangeClosed_append case1296 case1394

private theorem case1397 : CaseRange prefix235 39 43 7 :=
  checkedRange (by decide +kernel)

private theorem case1398 : CaseRange prefix235 35 43 7 :=
  rangeClosed_append case1395 case1397

private theorem case1400 : CaseRange prefix250 45 61 6 :=
  checkedRange (by decide +kernel)

private theorem case1402 : CaseRange prefix251 63 119 5 :=
  checkedRange (by decide +kernel)

private theorem case1404 : CaseRange prefix251 119 175 5 :=
  checkedRange (by decide +kernel)

private theorem case1405 : CaseRange prefix251 63 175 5 :=
  rangeClosed_append case1402 case1404

private theorem case1407 : CaseRange prefix251 175 287 5 :=
  checkedRange (by decide +kernel)

private theorem case1408 : CaseRange prefix251 63 287 5 :=
  rangeClosed_append case1405 case1407

private theorem case1410 : CaseRange prefix251 287 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1411 : CaseRange prefix251 63 (10 ^ 21) 5 :=
  rangeClosed_append case1408 case1410

private theorem case1414 : CaseRange prefix252 63 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1417 : CaseRange prefix253 63 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1420 : CaseRange prefix254 63 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1422 : CaseRange prefix250 61 63 6 :=
  onePrime prefix250 61 5 (by decide) (nextExponent prefix250 61 1 63 5 (nodeClosed_of_block (r := 4) case1411) (nextExponent prefix250 61 2 63 5 (nodeClosed_of_block (r := 4) case1414) (nextExponent prefix250 61 3 63 5 (nodeClosed_of_block (r := 4) case1417) (nextExponent prefix250 61 4 63 5 (nodeClosed_of_block (r := 4) case1420) (finalExponent prefix250 61 5 63 5 (by decide) (by decide +kernel))))))

private theorem case1424 : CaseRange prefix250 63 65 6 :=
  checkedRange (by decide +kernel)

private theorem case1425 : CaseRange prefix250 61 65 6 :=
  rangeClosed_append case1422 case1424

private theorem case1427 : CaseRange prefix250 65 69 6 :=
  checkedRange (by decide +kernel)

private theorem case1428 : CaseRange prefix250 61 69 6 :=
  rangeClosed_append case1425 case1427

private theorem case1430 : CaseRange prefix250 69 79 6 :=
  checkedRange (by decide +kernel)

private theorem case1431 : CaseRange prefix250 61 79 6 :=
  rangeClosed_append case1428 case1430

private theorem case1432 : CaseRange prefix250 45 79 6 :=
  rangeClosed_append case1400 case1431

private theorem case1434 : CaseRange prefix250 79 113 6 :=
  checkedRange (by decide +kernel)

private theorem case1435 : CaseRange prefix250 45 113 6 :=
  rangeClosed_append case1432 case1434

private theorem case1437 : CaseRange prefix250 113 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1438 : CaseRange prefix250 45 (10 ^ 21) 6 :=
  rangeClosed_append case1435 case1437

private theorem case1441 : CaseRange prefix255 45 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1444 : CaseRange prefix256 45 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1447 : CaseRange prefix257 45 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1449 : CaseRange prefix235 43 45 7 :=
  onePrime prefix235 43 6 (by decide) (nextExponent prefix235 43 1 45 6 (nodeClosed_of_block (r := 5) case1438) (nextExponent prefix235 43 2 45 6 (nodeClosed_of_block (r := 5) case1441) (nextExponent prefix235 43 3 45 6 (nodeClosed_of_block (r := 5) case1444) (nextExponent prefix235 43 4 45 6 (nodeClosed_of_block (r := 5) case1447) (finalExponent prefix235 43 5 45 6 (by decide) (by decide +kernel))))))

private theorem case1451 : CaseRange prefix235 45 47 7 :=
  checkedRange (by decide +kernel)

private theorem case1452 : CaseRange prefix235 43 47 7 :=
  rangeClosed_append case1449 case1451

private theorem case1454 : CaseRange prefix235 47 53 7 :=
  checkedRange (by decide +kernel)

private theorem case1455 : CaseRange prefix235 43 53 7 :=
  rangeClosed_append case1452 case1454

private theorem case1456 : CaseRange prefix235 35 53 7 :=
  rangeClosed_append case1398 case1455

private theorem case1457 : CaseRange prefix235 19 53 7 :=
  rangeClosed_append case1294 case1456

private theorem case1459 : CaseRange prefix235 53 89 7 :=
  checkedRange (by decide +kernel)

private theorem case1460 : CaseRange prefix235 19 89 7 :=
  rangeClosed_append case1457 case1459

private theorem case1462 : CaseRange prefix235 89 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1463 : CaseRange prefix235 19 (10 ^ 21) 7 :=
  rangeClosed_append case1460 case1462

private theorem case1464 : CaseRange prefix235 9 (10 ^ 21) 7 :=
  rangeClosed_append case1292 case1463

private theorem case1467 : CaseRange prefix258 9 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1470 : CaseRange prefix259 9 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1473 : CaseRange prefix260 9 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1476 : CaseRange prefix261 9 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1479 : CaseRange prefix262 9 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1482 : CaseRange prefix263 9 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1485 : CaseRange prefix264 9 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1488 : CaseRange prefix265 9 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1491 : CaseRange prefix266 9 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1494 : CaseRange prefix267 9 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1497 : CaseRange prefix268 9 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1500 : CaseRange prefix269 9 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1502 : CaseRange prefix270 7 9 8 :=
  onePrime prefix270 7 7 (by decide) (nextExponent prefix270 7 1 9 7 (nodeClosed_of_block (r := 6) case1464) (nextExponent prefix270 7 2 9 7 (nodeClosed_of_block (r := 6) case1467) (nextExponent prefix270 7 3 9 7 (nodeClosed_of_block (r := 6) case1470) (nextExponent prefix270 7 4 9 7 (nodeClosed_of_block (r := 6) case1473) (nextExponent prefix270 7 5 9 7 (nodeClosed_of_block (r := 6) case1476) (nextExponent prefix270 7 6 9 7 (nodeClosed_of_block (r := 6) case1479) (nextExponent prefix270 7 7 9 7 (nodeClosed_of_block (r := 6) case1482) (nextExponent prefix270 7 8 9 7 (nodeClosed_of_block (r := 6) case1485) (nextExponent prefix270 7 9 9 7 (nodeClosed_of_block (r := 6) case1488) (nextExponent prefix270 7 10 9 7 (nodeClosed_of_block (r := 6) case1491) (nextExponent prefix270 7 11 9 7 (nodeClosed_of_block (r := 6) case1494) (nextExponent prefix270 7 12 9 7 (nodeClosed_of_block (r := 6) case1497) (nextExponent prefix270 7 13 9 7 (nodeClosed_of_block (r := 6) case1500) (finalExponent prefix270 7 14 9 7 (by decide) (by decide +kernel)))))))))))))))

private theorem case1504 : CaseRange prefix270 9 11 8 :=
  checkedRange (by decide +kernel)

private theorem case1506 : CaseRange prefix271 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1509 : CaseRange prefix272 13 19 7 :=
  checkedRange (by decide +kernel)

private theorem case1511 : CaseRange prefix272 19 25 7 :=
  checkedRange (by decide +kernel)

private theorem case1512 : CaseRange prefix272 13 25 7 :=
  rangeClosed_append case1509 case1511

private theorem case1514 : CaseRange prefix272 25 37 7 :=
  checkedRange (by decide +kernel)

private theorem case1515 : CaseRange prefix272 13 37 7 :=
  rangeClosed_append case1512 case1514

private theorem case1517 : CaseRange prefix272 37 61 7 :=
  checkedRange (by decide +kernel)

private theorem case1518 : CaseRange prefix272 13 61 7 :=
  rangeClosed_append case1515 case1517

private theorem case1520 : CaseRange prefix272 61 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1521 : CaseRange prefix272 13 (10 ^ 21) 7 :=
  rangeClosed_append case1518 case1520

private theorem case1524 : CaseRange prefix273 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1527 : CaseRange prefix274 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1530 : CaseRange prefix275 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1533 : CaseRange prefix276 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1536 : CaseRange prefix277 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1539 : CaseRange prefix278 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1542 : CaseRange prefix279 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1544 : CaseRange prefix270 11 13 8 :=
  onePrime prefix270 11 7 (by decide) (nextExponent prefix270 11 1 13 7 (nodeClosed_of_block (r := 6) case1506) (nextExponent prefix270 11 2 13 7 (nodeClosed_of_block (r := 6) case1521) (nextExponent prefix270 11 3 13 7 (nodeClosed_of_block (r := 6) case1524) (nextExponent prefix270 11 4 13 7 (nodeClosed_of_block (r := 6) case1527) (nextExponent prefix270 11 5 13 7 (nodeClosed_of_block (r := 6) case1530) (nextExponent prefix270 11 6 13 7 (nodeClosed_of_block (r := 6) case1533) (nextExponent prefix270 11 7 13 7 (nodeClosed_of_block (r := 6) case1536) (nextExponent prefix270 11 8 13 7 (nodeClosed_of_block (r := 6) case1539) (nextExponent prefix270 11 9 13 7 (nodeClosed_of_block (r := 6) case1542) (finalExponent prefix270 11 10 13 7 (by decide) (by decide +kernel)))))))))))

private theorem case1545 : CaseRange prefix270 9 13 8 :=
  rangeClosed_append case1504 case1544

private theorem case1546 : CaseRange prefix270 7 13 8 :=
  rangeClosed_append case1502 case1545

private theorem case1548 : CaseRange prefix280 15 17 7 :=
  checkedRange (by decide +kernel)

private theorem case1550 : CaseRange prefix281 19 23 6 :=
  checkedRange (by decide +kernel)

private theorem case1552 : CaseRange prefix282 25 61 5 :=
  checkedRange (by decide +kernel)

private theorem case1554 : CaseRange prefix282 61 67 5 :=
  checkedRange (by decide +kernel)

private theorem case1556 : CaseRange prefix282 67 69 5 :=
  checkedRange (by decide +kernel)

private theorem case1558 : CaseRange prefix282 69 71 5 :=
  checkedRange (by decide +kernel)

private theorem case1560 : CaseRange prefix283 73 393 4 :=
  checkedRange (by decide +kernel)

private theorem case1562 : CaseRange prefix283 393 687 4 :=
  checkedRange (by decide +kernel)

private theorem case1564 : CaseRange prefix283 687 983 4 :=
  checkedRange (by decide +kernel)

private theorem case1565 : CaseRange prefix283 393 983 4 :=
  rangeClosed_append case1562 case1564

private theorem case1567 : CaseRange prefix283 983 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case1568 : CaseRange prefix283 393 (10 ^ 21) 4 :=
  rangeClosed_append case1565 case1567

private theorem case1569 : CaseRange prefix283 73 (10 ^ 21) 4 :=
  rangeClosed_append case1560 case1568

private theorem case1572 : CaseRange prefix284 73 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case1575 : CaseRange prefix285 73 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case1578 : CaseRange prefix286 73 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case1580 : CaseRange prefix282 71 73 5 :=
  onePrime prefix282 71 4 (by decide) (nextExponent prefix282 71 1 73 4 (nodeClosed_of_block (r := 3) case1569) (nextExponent prefix282 71 2 73 4 (nodeClosed_of_block (r := 3) case1572) (nextExponent prefix282 71 3 73 4 (nodeClosed_of_block (r := 3) case1575) (nextExponent prefix282 71 4 73 4 (nodeClosed_of_block (r := 3) case1578) (finalExponent prefix282 71 5 73 4 (by decide) (by decide +kernel))))))

private theorem case1581 : CaseRange prefix282 69 73 5 :=
  rangeClosed_append case1558 case1580

private theorem case1582 : CaseRange prefix282 67 73 5 :=
  rangeClosed_append case1556 case1581

private theorem case1583 : CaseRange prefix282 61 73 5 :=
  rangeClosed_append case1554 case1582

private theorem case1585 : CaseRange prefix287 75 343 4 :=
  checkedRange (by decide +kernel)

private theorem case1587 : CaseRange prefix287 343 859 4 :=
  checkedRange (by decide +kernel)

private theorem case1589 : CaseRange prefix287 859 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case1590 : CaseRange prefix287 343 (10 ^ 21) 4 :=
  rangeClosed_append case1587 case1589

private theorem case1591 : CaseRange prefix287 75 (10 ^ 21) 4 :=
  rangeClosed_append case1585 case1590

private theorem case1594 : CaseRange prefix288 75 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case1597 : CaseRange prefix289 75 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case1600 : CaseRange prefix290 75 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case1602 : CaseRange prefix282 73 75 5 :=
  onePrime prefix282 73 4 (by decide) (nextExponent prefix282 73 1 75 4 (nodeClosed_of_block (r := 3) case1591) (nextExponent prefix282 73 2 75 4 (nodeClosed_of_block (r := 3) case1594) (nextExponent prefix282 73 3 75 4 (nodeClosed_of_block (r := 3) case1597) (nextExponent prefix282 73 4 75 4 (nodeClosed_of_block (r := 3) case1600) (finalExponent prefix282 73 5 75 4 (by decide) (by decide +kernel))))))

private theorem case1604 : CaseRange prefix282 75 79 5 :=
  checkedRange (by decide +kernel)

private theorem case1605 : CaseRange prefix282 73 79 5 :=
  rangeClosed_append case1602 case1604

private theorem case1607 : CaseRange prefix282 79 87 5 :=
  checkedRange (by decide +kernel)

private theorem case1608 : CaseRange prefix282 73 87 5 :=
  rangeClosed_append case1605 case1607

private theorem case1609 : CaseRange prefix282 61 87 5 :=
  rangeClosed_append case1583 case1608

private theorem case1611 : CaseRange prefix282 87 101 5 :=
  checkedRange (by decide +kernel)

private theorem case1613 : CaseRange prefix282 101 115 5 :=
  checkedRange (by decide +kernel)

private theorem case1614 : CaseRange prefix282 87 115 5 :=
  rangeClosed_append case1611 case1613

private theorem case1615 : CaseRange prefix282 61 115 5 :=
  rangeClosed_append case1609 case1614

private theorem case1617 : CaseRange prefix282 115 141 5 :=
  checkedRange (by decide +kernel)

private theorem case1619 : CaseRange prefix282 141 169 5 :=
  checkedRange (by decide +kernel)

private theorem case1620 : CaseRange prefix282 115 169 5 :=
  rangeClosed_append case1617 case1619

private theorem case1621 : CaseRange prefix282 61 169 5 :=
  rangeClosed_append case1615 case1620

private theorem case1623 : CaseRange prefix282 169 277 5 :=
  checkedRange (by decide +kernel)

private theorem case1624 : CaseRange prefix282 61 277 5 :=
  rangeClosed_append case1621 case1623

private theorem case1626 : CaseRange prefix282 277 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1627 : CaseRange prefix282 61 (10 ^ 21) 5 :=
  rangeClosed_append case1624 case1626

private theorem case1628 : CaseRange prefix282 25 (10 ^ 21) 5 :=
  rangeClosed_append case1552 case1627

private theorem case1631 : CaseRange prefix291 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1634 : CaseRange prefix292 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1637 : CaseRange prefix293 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1640 : CaseRange prefix294 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1643 : CaseRange prefix295 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1645 : CaseRange prefix281 23 25 6 :=
  onePrime prefix281 23 5 (by decide) (nextExponent prefix281 23 1 25 5 (nodeClosed_of_block (r := 4) case1628) (nextExponent prefix281 23 2 25 5 (nodeClosed_of_block (r := 4) case1631) (nextExponent prefix281 23 3 25 5 (nodeClosed_of_block (r := 4) case1634) (nextExponent prefix281 23 4 25 5 (nodeClosed_of_block (r := 4) case1637) (nextExponent prefix281 23 5 25 5 (nodeClosed_of_block (r := 4) case1640) (nextExponent prefix281 23 6 25 5 (nodeClosed_of_block (r := 4) case1643) (finalExponent prefix281 23 7 25 5 (by decide) (by decide +kernel))))))))

private theorem case1647 : CaseRange prefix281 25 27 6 :=
  checkedRange (by decide +kernel)

private theorem case1648 : CaseRange prefix281 23 27 6 :=
  rangeClosed_append case1645 case1647

private theorem case1649 : CaseRange prefix281 19 27 6 :=
  rangeClosed_append case1550 case1648

private theorem case1651 : CaseRange prefix281 27 35 6 :=
  checkedRange (by decide +kernel)

private theorem case1652 : CaseRange prefix281 19 35 6 :=
  rangeClosed_append case1649 case1651

private theorem case1654 : CaseRange prefix281 35 37 6 :=
  checkedRange (by decide +kernel)

private theorem case1656 : CaseRange prefix296 39 53 5 :=
  checkedRange (by decide +kernel)

private theorem case1658 : CaseRange prefix296 53 69 5 :=
  checkedRange (by decide +kernel)

private theorem case1659 : CaseRange prefix296 39 69 5 :=
  rangeClosed_append case1656 case1658

private theorem case1661 : CaseRange prefix296 69 99 5 :=
  checkedRange (by decide +kernel)

private theorem case1662 : CaseRange prefix296 39 99 5 :=
  rangeClosed_append case1659 case1661

private theorem case1664 : CaseRange prefix296 99 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1665 : CaseRange prefix296 39 (10 ^ 21) 5 :=
  rangeClosed_append case1662 case1664

private theorem case1668 : CaseRange prefix297 39 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1671 : CaseRange prefix298 39 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1674 : CaseRange prefix299 39 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1677 : CaseRange prefix300 39 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1679 : CaseRange prefix281 37 39 6 :=
  onePrime prefix281 37 5 (by decide) (nextExponent prefix281 37 1 39 5 (nodeClosed_of_block (r := 4) case1665) (nextExponent prefix281 37 2 39 5 (nodeClosed_of_block (r := 4) case1668) (nextExponent prefix281 37 3 39 5 (nodeClosed_of_block (r := 4) case1671) (nextExponent prefix281 37 4 39 5 (nodeClosed_of_block (r := 4) case1674) (nextExponent prefix281 37 5 39 5 (nodeClosed_of_block (r := 4) case1677) (finalExponent prefix281 37 6 39 5 (by decide) (by decide +kernel)))))))

private theorem case1680 : CaseRange prefix281 35 39 6 :=
  rangeClosed_append case1654 case1679

private theorem case1682 : CaseRange prefix281 39 41 6 :=
  checkedRange (by decide +kernel)

private theorem case1684 : CaseRange prefix301 43 75 5 :=
  checkedRange (by decide +kernel)

private theorem case1686 : CaseRange prefix301 75 109 5 :=
  checkedRange (by decide +kernel)

private theorem case1687 : CaseRange prefix301 43 109 5 :=
  rangeClosed_append case1684 case1686

private theorem case1689 : CaseRange prefix301 109 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1690 : CaseRange prefix301 43 (10 ^ 21) 5 :=
  rangeClosed_append case1687 case1689

private theorem case1693 : CaseRange prefix302 43 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1696 : CaseRange prefix303 43 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1699 : CaseRange prefix304 43 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1702 : CaseRange prefix305 43 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case1704 : CaseRange prefix281 41 43 6 :=
  onePrime prefix281 41 5 (by decide) (nextExponent prefix281 41 1 43 5 (nodeClosed_of_block (r := 4) case1690) (nextExponent prefix281 41 2 43 5 (nodeClosed_of_block (r := 4) case1693) (nextExponent prefix281 41 3 43 5 (nodeClosed_of_block (r := 4) case1696) (nextExponent prefix281 41 4 43 5 (nodeClosed_of_block (r := 4) case1699) (nextExponent prefix281 41 5 43 5 (nodeClosed_of_block (r := 4) case1702) (finalExponent prefix281 41 6 43 5 (by decide) (by decide +kernel)))))))

private theorem case1705 : CaseRange prefix281 39 43 6 :=
  rangeClosed_append case1682 case1704

private theorem case1706 : CaseRange prefix281 35 43 6 :=
  rangeClosed_append case1680 case1705

private theorem case1708 : CaseRange prefix281 43 47 6 :=
  checkedRange (by decide +kernel)

private theorem case1710 : CaseRange prefix281 47 53 6 :=
  checkedRange (by decide +kernel)

private theorem case1711 : CaseRange prefix281 43 53 6 :=
  rangeClosed_append case1708 case1710

private theorem case1712 : CaseRange prefix281 35 53 6 :=
  rangeClosed_append case1706 case1711

private theorem case1713 : CaseRange prefix281 19 53 6 :=
  rangeClosed_append case1652 case1712

private theorem case1715 : CaseRange prefix281 53 89 6 :=
  checkedRange (by decide +kernel)

private theorem case1716 : CaseRange prefix281 19 89 6 :=
  rangeClosed_append case1713 case1715

private theorem case1718 : CaseRange prefix281 89 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1719 : CaseRange prefix281 19 (10 ^ 21) 6 :=
  rangeClosed_append case1716 case1718

private theorem case1722 : CaseRange prefix306 19 35 6 :=
  checkedRange (by decide +kernel)

private theorem case1724 : CaseRange prefix306 35 39 6 :=
  checkedRange (by decide +kernel)

private theorem case1726 : CaseRange prefix306 39 43 6 :=
  checkedRange (by decide +kernel)

private theorem case1727 : CaseRange prefix306 35 43 6 :=
  rangeClosed_append case1724 case1726

private theorem case1729 : CaseRange prefix306 43 53 6 :=
  checkedRange (by decide +kernel)

private theorem case1730 : CaseRange prefix306 35 53 6 :=
  rangeClosed_append case1727 case1729

private theorem case1731 : CaseRange prefix306 19 53 6 :=
  rangeClosed_append case1722 case1730

private theorem case1733 : CaseRange prefix306 53 89 6 :=
  checkedRange (by decide +kernel)

private theorem case1734 : CaseRange prefix306 19 89 6 :=
  rangeClosed_append case1731 case1733

private theorem case1736 : CaseRange prefix306 89 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1737 : CaseRange prefix306 19 (10 ^ 21) 6 :=
  rangeClosed_append case1734 case1736

private theorem case1740 : CaseRange prefix307 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1743 : CaseRange prefix308 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1746 : CaseRange prefix309 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1749 : CaseRange prefix310 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1752 : CaseRange prefix311 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1754 : CaseRange prefix280 17 19 7 :=
  onePrime prefix280 17 6 (by decide) (nextExponent prefix280 17 1 19 6 (nodeClosed_of_block (r := 5) case1719) (nextExponent prefix280 17 2 19 6 (nodeClosed_of_block (r := 5) case1737) (nextExponent prefix280 17 3 19 6 (nodeClosed_of_block (r := 5) case1740) (nextExponent prefix280 17 4 19 6 (nodeClosed_of_block (r := 5) case1743) (nextExponent prefix280 17 5 19 6 (nodeClosed_of_block (r := 5) case1746) (nextExponent prefix280 17 6 19 6 (nodeClosed_of_block (r := 5) case1749) (nextExponent prefix280 17 7 19 6 (nodeClosed_of_block (r := 5) case1752) (finalExponent prefix280 17 8 19 6 (by decide) (by decide +kernel)))))))))

private theorem case1756 : CaseRange prefix312 21 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1759 : CaseRange prefix313 21 39 6 :=
  checkedRange (by decide +kernel)

private theorem case1761 : CaseRange prefix313 39 59 6 :=
  checkedRange (by decide +kernel)

private theorem case1762 : CaseRange prefix313 21 59 6 :=
  rangeClosed_append case1759 case1761

private theorem case1764 : CaseRange prefix313 59 97 6 :=
  checkedRange (by decide +kernel)

private theorem case1765 : CaseRange prefix313 21 97 6 :=
  rangeClosed_append case1762 case1764

private theorem case1767 : CaseRange prefix313 97 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1768 : CaseRange prefix313 21 (10 ^ 21) 6 :=
  rangeClosed_append case1765 case1767

private theorem case1771 : CaseRange prefix314 21 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1774 : CaseRange prefix315 21 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1777 : CaseRange prefix316 21 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1780 : CaseRange prefix317 21 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1783 : CaseRange prefix318 21 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1785 : CaseRange prefix280 19 21 7 :=
  onePrime prefix280 19 6 (by decide) (nextExponent prefix280 19 1 21 6 (nodeClosed_of_block (r := 5) case1756) (nextExponent prefix280 19 2 21 6 (nodeClosed_of_block (r := 5) case1768) (nextExponent prefix280 19 3 21 6 (nodeClosed_of_block (r := 5) case1771) (nextExponent prefix280 19 4 21 6 (nodeClosed_of_block (r := 5) case1774) (nextExponent prefix280 19 5 21 6 (nodeClosed_of_block (r := 5) case1777) (nextExponent prefix280 19 6 21 6 (nodeClosed_of_block (r := 5) case1780) (nextExponent prefix280 19 7 21 6 (nodeClosed_of_block (r := 5) case1783) (finalExponent prefix280 19 8 21 6 (by decide) (by decide +kernel)))))))))

private theorem case1786 : CaseRange prefix280 17 21 7 :=
  rangeClosed_append case1754 case1785

private theorem case1787 : CaseRange prefix280 15 21 7 :=
  rangeClosed_append case1548 case1786

private theorem case1789 : CaseRange prefix280 21 23 7 :=
  checkedRange (by decide +kernel)

private theorem case1791 : CaseRange prefix319 25 33 6 :=
  checkedRange (by decide +kernel)

private theorem case1793 : CaseRange prefix319 33 37 6 :=
  checkedRange (by decide +kernel)

private theorem case1795 : CaseRange prefix319 37 39 6 :=
  checkedRange (by decide +kernel)

private theorem case1797 : CaseRange prefix319 39 43 6 :=
  checkedRange (by decide +kernel)

private theorem case1798 : CaseRange prefix319 37 43 6 :=
  rangeClosed_append case1795 case1797

private theorem case1799 : CaseRange prefix319 33 43 6 :=
  rangeClosed_append case1793 case1798

private theorem case1800 : CaseRange prefix319 25 43 6 :=
  rangeClosed_append case1791 case1799

private theorem case1802 : CaseRange prefix319 43 63 6 :=
  checkedRange (by decide +kernel)

private theorem case1803 : CaseRange prefix319 25 63 6 :=
  rangeClosed_append case1800 case1802

private theorem case1805 : CaseRange prefix319 63 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1806 : CaseRange prefix319 25 (10 ^ 21) 6 :=
  rangeClosed_append case1803 case1805

private theorem case1809 : CaseRange prefix320 25 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1812 : CaseRange prefix321 25 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1815 : CaseRange prefix322 25 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1818 : CaseRange prefix323 25 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1821 : CaseRange prefix324 25 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1823 : CaseRange prefix280 23 25 7 :=
  onePrime prefix280 23 6 (by decide) (nextExponent prefix280 23 1 25 6 (nodeClosed_of_block (r := 5) case1806) (nextExponent prefix280 23 2 25 6 (nodeClosed_of_block (r := 5) case1809) (nextExponent prefix280 23 3 25 6 (nodeClosed_of_block (r := 5) case1812) (nextExponent prefix280 23 4 25 6 (nodeClosed_of_block (r := 5) case1815) (nextExponent prefix280 23 5 25 6 (nodeClosed_of_block (r := 5) case1818) (nextExponent prefix280 23 6 25 6 (nodeClosed_of_block (r := 5) case1821) (finalExponent prefix280 23 7 25 6 (by decide) (by decide +kernel))))))))

private theorem case1825 : CaseRange prefix280 25 27 7 :=
  checkedRange (by decide +kernel)

private theorem case1826 : CaseRange prefix280 23 27 7 :=
  rangeClosed_append case1823 case1825

private theorem case1827 : CaseRange prefix280 21 27 7 :=
  rangeClosed_append case1789 case1826

private theorem case1828 : CaseRange prefix280 15 27 7 :=
  rangeClosed_append case1787 case1827

private theorem case1830 : CaseRange prefix280 27 39 7 :=
  checkedRange (by decide +kernel)

private theorem case1831 : CaseRange prefix280 15 39 7 :=
  rangeClosed_append case1828 case1830

private theorem case1833 : CaseRange prefix280 39 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1834 : CaseRange prefix280 15 (10 ^ 21) 7 :=
  rangeClosed_append case1831 case1833

private theorem case1837 : CaseRange prefix325 15 17 7 :=
  checkedRange (by decide +kernel)

private theorem case1839 : CaseRange prefix326 19 35 6 :=
  checkedRange (by decide +kernel)

private theorem case1841 : CaseRange prefix326 35 39 6 :=
  checkedRange (by decide +kernel)

private theorem case1843 : CaseRange prefix326 39 43 6 :=
  checkedRange (by decide +kernel)

private theorem case1844 : CaseRange prefix326 35 43 6 :=
  rangeClosed_append case1841 case1843

private theorem case1846 : CaseRange prefix326 43 53 6 :=
  checkedRange (by decide +kernel)

private theorem case1847 : CaseRange prefix326 35 53 6 :=
  rangeClosed_append case1844 case1846

private theorem case1848 : CaseRange prefix326 19 53 6 :=
  rangeClosed_append case1839 case1847

private theorem case1850 : CaseRange prefix326 53 89 6 :=
  checkedRange (by decide +kernel)

private theorem case1851 : CaseRange prefix326 19 89 6 :=
  rangeClosed_append case1848 case1850

private theorem case1853 : CaseRange prefix326 89 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1854 : CaseRange prefix326 19 (10 ^ 21) 6 :=
  rangeClosed_append case1851 case1853

private theorem case1857 : CaseRange prefix327 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1860 : CaseRange prefix328 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1863 : CaseRange prefix329 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1866 : CaseRange prefix330 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1869 : CaseRange prefix331 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1872 : CaseRange prefix332 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case1874 : CaseRange prefix325 17 19 7 :=
  onePrime prefix325 17 6 (by decide) (nextExponent prefix325 17 1 19 6 (nodeClosed_of_block (r := 5) case1854) (nextExponent prefix325 17 2 19 6 (nodeClosed_of_block (r := 5) case1857) (nextExponent prefix325 17 3 19 6 (nodeClosed_of_block (r := 5) case1860) (nextExponent prefix325 17 4 19 6 (nodeClosed_of_block (r := 5) case1863) (nextExponent prefix325 17 5 19 6 (nodeClosed_of_block (r := 5) case1866) (nextExponent prefix325 17 6 19 6 (nodeClosed_of_block (r := 5) case1869) (nextExponent prefix325 17 7 19 6 (nodeClosed_of_block (r := 5) case1872) (finalExponent prefix325 17 8 19 6 (by decide) (by decide +kernel)))))))))

private theorem case1876 : CaseRange prefix325 19 21 7 :=
  checkedRange (by decide +kernel)

private theorem case1877 : CaseRange prefix325 17 21 7 :=
  rangeClosed_append case1874 case1876

private theorem case1878 : CaseRange prefix325 15 21 7 :=
  rangeClosed_append case1837 case1877

private theorem case1880 : CaseRange prefix325 21 29 7 :=
  checkedRange (by decide +kernel)

private theorem case1881 : CaseRange prefix325 15 29 7 :=
  rangeClosed_append case1878 case1880

private theorem case1883 : CaseRange prefix325 29 43 7 :=
  checkedRange (by decide +kernel)

private theorem case1884 : CaseRange prefix325 15 43 7 :=
  rangeClosed_append case1881 case1883

private theorem case1886 : CaseRange prefix325 43 71 7 :=
  checkedRange (by decide +kernel)

private theorem case1887 : CaseRange prefix325 15 71 7 :=
  rangeClosed_append case1884 case1886

private theorem case1889 : CaseRange prefix325 71 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1890 : CaseRange prefix325 15 (10 ^ 21) 7 :=
  rangeClosed_append case1887 case1889

private theorem case1893 : CaseRange prefix333 15 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1896 : CaseRange prefix334 15 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1899 : CaseRange prefix335 15 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1902 : CaseRange prefix336 15 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1905 : CaseRange prefix337 15 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1908 : CaseRange prefix338 15 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1910 : CaseRange prefix270 13 15 8 :=
  onePrime prefix270 13 7 (by decide) (nextExponent prefix270 13 1 15 7 (nodeClosed_of_block (r := 6) case1834) (nextExponent prefix270 13 2 15 7 (nodeClosed_of_block (r := 6) case1890) (nextExponent prefix270 13 3 15 7 (nodeClosed_of_block (r := 6) case1893) (nextExponent prefix270 13 4 15 7 (nodeClosed_of_block (r := 6) case1896) (nextExponent prefix270 13 5 15 7 (nodeClosed_of_block (r := 6) case1899) (nextExponent prefix270 13 6 15 7 (nodeClosed_of_block (r := 6) case1902) (nextExponent prefix270 13 7 15 7 (nodeClosed_of_block (r := 6) case1905) (nextExponent prefix270 13 8 15 7 (nodeClosed_of_block (r := 6) case1908) (finalExponent prefix270 13 9 15 7 (by decide) (by decide +kernel))))))))))

private theorem case1912 : CaseRange prefix270 15 17 8 :=
  checkedRange (by decide +kernel)

private theorem case1913 : CaseRange prefix270 13 17 8 :=
  rangeClosed_append case1910 case1912

private theorem case1915 : CaseRange prefix339 19 21 7 :=
  checkedRange (by decide +kernel)

private theorem case1917 : CaseRange prefix339 21 25 7 :=
  checkedRange (by decide +kernel)

private theorem case1918 : CaseRange prefix339 19 25 7 :=
  rangeClosed_append case1915 case1917

private theorem case1920 : CaseRange prefix339 25 33 7 :=
  checkedRange (by decide +kernel)

private theorem case1921 : CaseRange prefix339 19 33 7 :=
  rangeClosed_append case1918 case1920

private theorem case1923 : CaseRange prefix339 33 49 7 :=
  checkedRange (by decide +kernel)

private theorem case1924 : CaseRange prefix339 19 49 7 :=
  rangeClosed_append case1921 case1923

private theorem case1926 : CaseRange prefix339 49 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1927 : CaseRange prefix339 19 (10 ^ 21) 7 :=
  rangeClosed_append case1924 case1926

private theorem case1930 : CaseRange prefix340 19 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1933 : CaseRange prefix341 19 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1936 : CaseRange prefix342 19 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1939 : CaseRange prefix343 19 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1942 : CaseRange prefix344 19 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1945 : CaseRange prefix345 19 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1947 : CaseRange prefix270 17 19 8 :=
  onePrime prefix270 17 7 (by decide) (nextExponent prefix270 17 1 19 7 (nodeClosed_of_block (r := 6) case1927) (nextExponent prefix270 17 2 19 7 (nodeClosed_of_block (r := 6) case1930) (nextExponent prefix270 17 3 19 7 (nodeClosed_of_block (r := 6) case1933) (nextExponent prefix270 17 4 19 7 (nodeClosed_of_block (r := 6) case1936) (nextExponent prefix270 17 5 19 7 (nodeClosed_of_block (r := 6) case1939) (nextExponent prefix270 17 6 19 7 (nodeClosed_of_block (r := 6) case1942) (nextExponent prefix270 17 7 19 7 (nodeClosed_of_block (r := 6) case1945) (finalExponent prefix270 17 8 19 7 (by decide) (by decide +kernel)))))))))

private theorem case1949 : CaseRange prefix270 19 21 8 :=
  checkedRange (by decide +kernel)

private theorem case1950 : CaseRange prefix270 17 21 8 :=
  rangeClosed_append case1947 case1949

private theorem case1951 : CaseRange prefix270 13 21 8 :=
  rangeClosed_append case1913 case1950

private theorem case1952 : CaseRange prefix270 7 21 8 :=
  rangeClosed_append case1546 case1951

private theorem case1954 : CaseRange prefix270 21 35 8 :=
  checkedRange (by decide +kernel)

private theorem case1955 : CaseRange prefix270 7 35 8 :=
  rangeClosed_append case1952 case1954

private theorem case1957 : CaseRange prefix270 35 (10 ^ 21) 8 :=
  checkedRange (by decide +kernel)

private theorem case1958 : CaseRange prefix270 7 (10 ^ 21) 8 :=
  rangeClosed_append case1955 case1957

private theorem case1961 : CaseRange prefix346 7 13 8 :=
  checkedRange (by decide +kernel)

private theorem case1963 : CaseRange prefix346 13 17 8 :=
  checkedRange (by decide +kernel)

private theorem case1965 : CaseRange prefix347 19 25 7 :=
  checkedRange (by decide +kernel)

private theorem case1967 : CaseRange prefix347 25 33 7 :=
  checkedRange (by decide +kernel)

private theorem case1968 : CaseRange prefix347 19 33 7 :=
  rangeClosed_append case1965 case1967

private theorem case1970 : CaseRange prefix347 33 49 7 :=
  checkedRange (by decide +kernel)

private theorem case1971 : CaseRange prefix347 19 49 7 :=
  rangeClosed_append case1968 case1970

private theorem case1973 : CaseRange prefix347 49 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1974 : CaseRange prefix347 19 (10 ^ 21) 7 :=
  rangeClosed_append case1971 case1973

private theorem case1977 : CaseRange prefix348 19 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1980 : CaseRange prefix349 19 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1983 : CaseRange prefix350 19 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1986 : CaseRange prefix351 19 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1989 : CaseRange prefix352 19 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1992 : CaseRange prefix353 19 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case1994 : CaseRange prefix346 17 19 8 :=
  onePrime prefix346 17 7 (by decide) (nextExponent prefix346 17 1 19 7 (nodeClosed_of_block (r := 6) case1974) (nextExponent prefix346 17 2 19 7 (nodeClosed_of_block (r := 6) case1977) (nextExponent prefix346 17 3 19 7 (nodeClosed_of_block (r := 6) case1980) (nextExponent prefix346 17 4 19 7 (nodeClosed_of_block (r := 6) case1983) (nextExponent prefix346 17 5 19 7 (nodeClosed_of_block (r := 6) case1986) (nextExponent prefix346 17 6 19 7 (nodeClosed_of_block (r := 6) case1989) (nextExponent prefix346 17 7 19 7 (nodeClosed_of_block (r := 6) case1992) (finalExponent prefix346 17 8 19 7 (by decide) (by decide +kernel)))))))))

private theorem case1996 : CaseRange prefix346 19 21 8 :=
  checkedRange (by decide +kernel)

private theorem case1997 : CaseRange prefix346 17 21 8 :=
  rangeClosed_append case1994 case1996

private theorem case1998 : CaseRange prefix346 13 21 8 :=
  rangeClosed_append case1963 case1997

private theorem case1999 : CaseRange prefix346 7 21 8 :=
  rangeClosed_append case1961 case1998

private theorem case2001 : CaseRange prefix346 21 35 8 :=
  checkedRange (by decide +kernel)

private theorem case2002 : CaseRange prefix346 7 35 8 :=
  rangeClosed_append case1999 case2001

private theorem case2004 : CaseRange prefix346 35 (10 ^ 21) 8 :=
  checkedRange (by decide +kernel)

private theorem case2005 : CaseRange prefix346 7 (10 ^ 21) 8 :=
  rangeClosed_append case2002 case2004

private theorem case2008 : CaseRange prefix354 9 21 7 :=
  checkedRange (by decide +kernel)

private theorem case2010 : CaseRange prefix354 21 39 7 :=
  checkedRange (by decide +kernel)

private theorem case2012 : CaseRange prefix354 39 59 7 :=
  checkedRange (by decide +kernel)

private theorem case2013 : CaseRange prefix354 21 59 7 :=
  rangeClosed_append case2010 case2012

private theorem case2015 : CaseRange prefix354 59 97 7 :=
  checkedRange (by decide +kernel)

private theorem case2016 : CaseRange prefix354 21 97 7 :=
  rangeClosed_append case2013 case2015

private theorem case2018 : CaseRange prefix354 97 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2019 : CaseRange prefix354 21 (10 ^ 21) 7 :=
  rangeClosed_append case2016 case2018

private theorem case2020 : CaseRange prefix354 9 (10 ^ 21) 7 :=
  rangeClosed_append case2008 case2019

private theorem case2023 : CaseRange prefix355 9 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2026 : CaseRange prefix356 9 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2029 : CaseRange prefix357 9 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2032 : CaseRange prefix358 9 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2035 : CaseRange prefix359 9 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2038 : CaseRange prefix360 9 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2041 : CaseRange prefix361 9 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2044 : CaseRange prefix362 9 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2047 : CaseRange prefix363 9 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2050 : CaseRange prefix364 9 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2052 : CaseRange prefix365 7 9 8 :=
  onePrime prefix365 7 7 (by decide) (nextExponent prefix365 7 1 9 7 (nodeClosed_of_block (r := 6) case2020) (nextExponent prefix365 7 2 9 7 (nodeClosed_of_block (r := 6) case2023) (nextExponent prefix365 7 3 9 7 (nodeClosed_of_block (r := 6) case2026) (nextExponent prefix365 7 4 9 7 (nodeClosed_of_block (r := 6) case2029) (nextExponent prefix365 7 5 9 7 (nodeClosed_of_block (r := 6) case2032) (nextExponent prefix365 7 6 9 7 (nodeClosed_of_block (r := 6) case2035) (nextExponent prefix365 7 7 9 7 (nodeClosed_of_block (r := 6) case2038) (nextExponent prefix365 7 8 9 7 (nodeClosed_of_block (r := 6) case2041) (nextExponent prefix365 7 9 9 7 (nodeClosed_of_block (r := 6) case2044) (nextExponent prefix365 7 10 9 7 (nodeClosed_of_block (r := 6) case2047) (nextExponent prefix365 7 11 9 7 (nodeClosed_of_block (r := 6) case2050) (finalExponent prefix365 7 12 9 7 (by decide) (by decide +kernel)))))))))))))

private theorem case2054 : CaseRange prefix365 9 13 8 :=
  checkedRange (by decide +kernel)

private theorem case2055 : CaseRange prefix365 7 13 8 :=
  rangeClosed_append case2052 case2054

private theorem case2057 : CaseRange prefix366 15 17 7 :=
  checkedRange (by decide +kernel)

private theorem case2059 : CaseRange prefix367 19 35 6 :=
  checkedRange (by decide +kernel)

private theorem case2061 : CaseRange prefix367 35 53 6 :=
  checkedRange (by decide +kernel)

private theorem case2062 : CaseRange prefix367 19 53 6 :=
  rangeClosed_append case2059 case2061

private theorem case2064 : CaseRange prefix367 53 89 6 :=
  checkedRange (by decide +kernel)

private theorem case2065 : CaseRange prefix367 19 89 6 :=
  rangeClosed_append case2062 case2064

private theorem case2067 : CaseRange prefix367 89 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2068 : CaseRange prefix367 19 (10 ^ 21) 6 :=
  rangeClosed_append case2065 case2067

private theorem case2071 : CaseRange prefix368 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2074 : CaseRange prefix369 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2077 : CaseRange prefix370 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2080 : CaseRange prefix371 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2083 : CaseRange prefix372 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2085 : CaseRange prefix366 17 19 7 :=
  onePrime prefix366 17 6 (by decide) (nextExponent prefix366 17 1 19 6 (nodeClosed_of_block (r := 5) case2068) (nextExponent prefix366 17 2 19 6 (nodeClosed_of_block (r := 5) case2071) (nextExponent prefix366 17 3 19 6 (nodeClosed_of_block (r := 5) case2074) (nextExponent prefix366 17 4 19 6 (nodeClosed_of_block (r := 5) case2077) (nextExponent prefix366 17 5 19 6 (nodeClosed_of_block (r := 5) case2080) (nextExponent prefix366 17 6 19 6 (nodeClosed_of_block (r := 5) case2083) (finalExponent prefix366 17 7 19 6 (by decide) (by decide +kernel))))))))

private theorem case2087 : CaseRange prefix366 19 21 7 :=
  checkedRange (by decide +kernel)

private theorem case2088 : CaseRange prefix366 17 21 7 :=
  rangeClosed_append case2085 case2087

private theorem case2089 : CaseRange prefix366 15 21 7 :=
  rangeClosed_append case2057 case2088

private theorem case2091 : CaseRange prefix366 21 23 7 :=
  checkedRange (by decide +kernel)

private theorem case2093 : CaseRange prefix373 25 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2096 : CaseRange prefix374 25 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2099 : CaseRange prefix375 25 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2102 : CaseRange prefix376 25 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2105 : CaseRange prefix377 25 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2107 : CaseRange prefix366 23 25 7 :=
  onePrime prefix366 23 6 (by decide) (nextExponent prefix366 23 1 25 6 (nodeClosed_of_block (r := 5) case2093) (nextExponent prefix366 23 2 25 6 (nodeClosed_of_block (r := 5) case2096) (nextExponent prefix366 23 3 25 6 (nodeClosed_of_block (r := 5) case2099) (nextExponent prefix366 23 4 25 6 (nodeClosed_of_block (r := 5) case2102) (nextExponent prefix366 23 5 25 6 (nodeClosed_of_block (r := 5) case2105) (finalExponent prefix366 23 6 25 6 (by decide) (by decide +kernel)))))))

private theorem case2108 : CaseRange prefix366 21 25 7 :=
  rangeClosed_append case2091 case2107

private theorem case2110 : CaseRange prefix366 25 29 7 :=
  checkedRange (by decide +kernel)

private theorem case2111 : CaseRange prefix366 21 29 7 :=
  rangeClosed_append case2108 case2110

private theorem case2112 : CaseRange prefix366 15 29 7 :=
  rangeClosed_append case2089 case2111

private theorem case2114 : CaseRange prefix366 29 43 7 :=
  checkedRange (by decide +kernel)

private theorem case2115 : CaseRange prefix366 15 43 7 :=
  rangeClosed_append case2112 case2114

private theorem case2117 : CaseRange prefix366 43 71 7 :=
  checkedRange (by decide +kernel)

private theorem case2118 : CaseRange prefix366 15 71 7 :=
  rangeClosed_append case2115 case2117

private theorem case2120 : CaseRange prefix366 71 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2121 : CaseRange prefix366 15 (10 ^ 21) 7 :=
  rangeClosed_append case2118 case2120

private theorem case2124 : CaseRange prefix378 15 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2127 : CaseRange prefix379 15 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2130 : CaseRange prefix380 15 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2133 : CaseRange prefix381 15 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2136 : CaseRange prefix382 15 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2139 : CaseRange prefix383 15 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2141 : CaseRange prefix365 13 15 8 :=
  onePrime prefix365 13 7 (by decide) (nextExponent prefix365 13 1 15 7 (nodeClosed_of_block (r := 6) case2121) (nextExponent prefix365 13 2 15 7 (nodeClosed_of_block (r := 6) case2124) (nextExponent prefix365 13 3 15 7 (nodeClosed_of_block (r := 6) case2127) (nextExponent prefix365 13 4 15 7 (nodeClosed_of_block (r := 6) case2130) (nextExponent prefix365 13 5 15 7 (nodeClosed_of_block (r := 6) case2133) (nextExponent prefix365 13 6 15 7 (nodeClosed_of_block (r := 6) case2136) (nextExponent prefix365 13 7 15 7 (nodeClosed_of_block (r := 6) case2139) (finalExponent prefix365 13 8 15 7 (by decide) (by decide +kernel)))))))))

private theorem case2143 : CaseRange prefix365 15 17 8 :=
  checkedRange (by decide +kernel)

private theorem case2144 : CaseRange prefix365 13 17 8 :=
  rangeClosed_append case2141 case2143

private theorem case2146 : CaseRange prefix365 17 19 8 :=
  checkedRange (by decide +kernel)

private theorem case2148 : CaseRange prefix365 19 21 8 :=
  checkedRange (by decide +kernel)

private theorem case2149 : CaseRange prefix365 17 21 8 :=
  rangeClosed_append case2146 case2148

private theorem case2150 : CaseRange prefix365 13 21 8 :=
  rangeClosed_append case2144 case2149

private theorem case2151 : CaseRange prefix365 7 21 8 :=
  rangeClosed_append case2055 case2150

private theorem case2153 : CaseRange prefix365 21 35 8 :=
  checkedRange (by decide +kernel)

private theorem case2154 : CaseRange prefix365 7 35 8 :=
  rangeClosed_append case2151 case2153

private theorem case2156 : CaseRange prefix365 35 (10 ^ 21) 8 :=
  checkedRange (by decide +kernel)

private theorem case2157 : CaseRange prefix365 7 (10 ^ 21) 8 :=
  rangeClosed_append case2154 case2156

private theorem case2160 : CaseRange prefix384 7 13 8 :=
  checkedRange (by decide +kernel)

private theorem case2162 : CaseRange prefix384 13 17 8 :=
  checkedRange (by decide +kernel)

private theorem case2164 : CaseRange prefix384 17 21 8 :=
  checkedRange (by decide +kernel)

private theorem case2165 : CaseRange prefix384 13 21 8 :=
  rangeClosed_append case2162 case2164

private theorem case2166 : CaseRange prefix384 7 21 8 :=
  rangeClosed_append case2160 case2165

private theorem case2168 : CaseRange prefix384 21 35 8 :=
  checkedRange (by decide +kernel)

private theorem case2169 : CaseRange prefix384 7 35 8 :=
  rangeClosed_append case2166 case2168

private theorem case2171 : CaseRange prefix384 35 (10 ^ 21) 8 :=
  checkedRange (by decide +kernel)

private theorem case2172 : CaseRange prefix384 7 (10 ^ 21) 8 :=
  rangeClosed_append case2169 case2171

private theorem case2175 : CaseRange prefix385 7 13 8 :=
  checkedRange (by decide +kernel)

private theorem case2177 : CaseRange prefix385 13 21 8 :=
  checkedRange (by decide +kernel)

private theorem case2178 : CaseRange prefix385 7 21 8 :=
  rangeClosed_append case2175 case2177

private theorem case2180 : CaseRange prefix385 21 35 8 :=
  checkedRange (by decide +kernel)

private theorem case2181 : CaseRange prefix385 7 35 8 :=
  rangeClosed_append case2178 case2180

private theorem case2183 : CaseRange prefix385 35 (10 ^ 21) 8 :=
  checkedRange (by decide +kernel)

private theorem case2184 : CaseRange prefix385 7 (10 ^ 21) 8 :=
  rangeClosed_append case2181 case2183

private theorem case2187 : CaseRange prefix386 7 (10 ^ 21) 8 :=
  checkedRange (by decide +kernel)

private theorem case2190 : CaseRange prefix387 7 (10 ^ 21) 8 :=
  checkedRange (by decide +kernel)

private theorem case2193 : CaseRange prefix388 7 (10 ^ 21) 8 :=
  checkedRange (by decide +kernel)

private theorem case2196 : CaseRange prefix389 7 (10 ^ 21) 8 :=
  checkedRange (by decide +kernel)

private theorem case2199 : CaseRange prefix390 7 (10 ^ 21) 8 :=
  checkedRange (by decide +kernel)

private theorem case2202 : CaseRange prefix391 7 (10 ^ 21) 8 :=
  checkedRange (by decide +kernel)

private theorem case2205 : CaseRange prefix392 7 (10 ^ 21) 8 :=
  checkedRange (by decide +kernel)

private theorem case2208 : CaseRange prefix393 7 (10 ^ 21) 8 :=
  checkedRange (by decide +kernel)

private theorem case2211 : CaseRange prefix394 7 (10 ^ 21) 8 :=
  checkedRange (by decide +kernel)

private theorem case2214 : CaseRange prefix395 7 (10 ^ 21) 8 :=
  checkedRange (by decide +kernel)

private theorem case2216 : CaseRange prefix396 5 7 9 :=
  onePrime prefix396 5 8 (by decide) (nextExponent prefix396 5 1 7 8 (nodeClosed_of_block (r := 7) case1289) (nextExponent prefix396 5 2 7 8 (nodeClosed_of_block (r := 7) case1958) (nextExponent prefix396 5 3 7 8 (nodeClosed_of_block (r := 7) case2005) (nextExponent prefix396 5 4 7 8 (nodeClosed_of_block (r := 7) case2157) (nextExponent prefix396 5 5 7 8 (nodeClosed_of_block (r := 7) case2172) (nextExponent prefix396 5 6 7 8 (nodeClosed_of_block (r := 7) case2184) (nextExponent prefix396 5 7 7 8 (nodeClosed_of_block (r := 7) case2187) (nextExponent prefix396 5 8 7 8 (nodeClosed_of_block (r := 7) case2190) (nextExponent prefix396 5 9 7 8 (nodeClosed_of_block (r := 7) case2193) (nextExponent prefix396 5 10 7 8 (nodeClosed_of_block (r := 7) case2196) (nextExponent prefix396 5 11 7 8 (nodeClosed_of_block (r := 7) case2199) (nextExponent prefix396 5 12 7 8 (nodeClosed_of_block (r := 7) case2202) (nextExponent prefix396 5 13 7 8 (nodeClosed_of_block (r := 7) case2205) (nextExponent prefix396 5 14 7 8 (nodeClosed_of_block (r := 7) case2208) (nextExponent prefix396 5 15 7 8 (nodeClosed_of_block (r := 7) case2211) (nextExponent prefix396 5 16 7 8 (nodeClosed_of_block (r := 7) case2214) (finalExponent prefix396 5 17 7 8 (by decide) (by decide +kernel))))))))))))))))))

private theorem case2218 : CaseRange prefix397 9 11 8 :=
  checkedRange (by decide +kernel)

private theorem case2220 : CaseRange prefix398 15 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2223 : CaseRange prefix399 15 17 6 :=
  checkedRange (by decide +kernel)

private theorem case2225 : CaseRange prefix400 19 27 5 :=
  checkedRange (by decide +kernel)

private theorem case2227 : CaseRange prefix400 27 35 5 :=
  checkedRange (by decide +kernel)

private theorem case2228 : CaseRange prefix400 19 35 5 :=
  rangeClosed_append case2225 case2227

private theorem case2230 : CaseRange prefix400 35 53 5 :=
  checkedRange (by decide +kernel)

private theorem case2231 : CaseRange prefix400 19 53 5 :=
  rangeClosed_append case2228 case2230

private theorem case2233 : CaseRange prefix400 53 89 5 :=
  checkedRange (by decide +kernel)

private theorem case2234 : CaseRange prefix400 19 89 5 :=
  rangeClosed_append case2231 case2233

private theorem case2236 : CaseRange prefix400 89 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case2237 : CaseRange prefix400 19 (10 ^ 21) 5 :=
  rangeClosed_append case2234 case2236

private theorem case2240 : CaseRange prefix401 19 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case2243 : CaseRange prefix402 19 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case2246 : CaseRange prefix403 19 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case2249 : CaseRange prefix404 19 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case2252 : CaseRange prefix405 19 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case2255 : CaseRange prefix406 19 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case2257 : CaseRange prefix399 17 19 6 :=
  onePrime prefix399 17 5 (by decide) (nextExponent prefix399 17 1 19 5 (nodeClosed_of_block (r := 4) case2237) (nextExponent prefix399 17 2 19 5 (nodeClosed_of_block (r := 4) case2240) (nextExponent prefix399 17 3 19 5 (nodeClosed_of_block (r := 4) case2243) (nextExponent prefix399 17 4 19 5 (nodeClosed_of_block (r := 4) case2246) (nextExponent prefix399 17 5 19 5 (nodeClosed_of_block (r := 4) case2249) (nextExponent prefix399 17 6 19 5 (nodeClosed_of_block (r := 4) case2252) (nextExponent prefix399 17 7 19 5 (nodeClosed_of_block (r := 4) case2255) (finalExponent prefix399 17 8 19 5 (by decide) (by decide +kernel)))))))))

private theorem case2259 : CaseRange prefix407 21 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case2262 : CaseRange prefix408 21 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case2265 : CaseRange prefix409 21 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case2268 : CaseRange prefix410 21 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case2271 : CaseRange prefix411 21 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case2274 : CaseRange prefix412 21 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case2277 : CaseRange prefix413 21 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case2279 : CaseRange prefix399 19 21 6 :=
  onePrime prefix399 19 5 (by decide) (nextExponent prefix399 19 1 21 5 (nodeClosed_of_block (r := 4) case2259) (nextExponent prefix399 19 2 21 5 (nodeClosed_of_block (r := 4) case2262) (nextExponent prefix399 19 3 21 5 (nodeClosed_of_block (r := 4) case2265) (nextExponent prefix399 19 4 21 5 (nodeClosed_of_block (r := 4) case2268) (nextExponent prefix399 19 5 21 5 (nodeClosed_of_block (r := 4) case2271) (nextExponent prefix399 19 6 21 5 (nodeClosed_of_block (r := 4) case2274) (nextExponent prefix399 19 7 21 5 (nodeClosed_of_block (r := 4) case2277) (finalExponent prefix399 19 8 21 5 (by decide) (by decide +kernel)))))))))

private theorem case2280 : CaseRange prefix399 17 21 6 :=
  rangeClosed_append case2257 case2279

private theorem case2281 : CaseRange prefix399 15 21 6 :=
  rangeClosed_append case2223 case2280

private theorem case2283 : CaseRange prefix399 21 27 6 :=
  checkedRange (by decide +kernel)

private theorem case2284 : CaseRange prefix399 15 27 6 :=
  rangeClosed_append case2281 case2283

private theorem case2286 : CaseRange prefix399 27 39 6 :=
  checkedRange (by decide +kernel)

private theorem case2287 : CaseRange prefix399 15 39 6 :=
  rangeClosed_append case2284 case2286

private theorem case2289 : CaseRange prefix399 39 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2290 : CaseRange prefix399 15 (10 ^ 21) 6 :=
  rangeClosed_append case2287 case2289

private theorem case2293 : CaseRange prefix414 15 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2296 : CaseRange prefix415 15 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2299 : CaseRange prefix416 15 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2302 : CaseRange prefix417 15 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2305 : CaseRange prefix418 15 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2308 : CaseRange prefix419 15 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2311 : CaseRange prefix420 15 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2313 : CaseRange prefix421 13 15 7 :=
  onePrime prefix421 13 6 (by decide) (nextExponent prefix421 13 1 15 6 (nodeClosed_of_block (r := 5) case2220) (nextExponent prefix421 13 2 15 6 (nodeClosed_of_block (r := 5) case2290) (nextExponent prefix421 13 3 15 6 (nodeClosed_of_block (r := 5) case2293) (nextExponent prefix421 13 4 15 6 (nodeClosed_of_block (r := 5) case2296) (nextExponent prefix421 13 5 15 6 (nodeClosed_of_block (r := 5) case2299) (nextExponent prefix421 13 6 15 6 (nodeClosed_of_block (r := 5) case2302) (nextExponent prefix421 13 7 15 6 (nodeClosed_of_block (r := 5) case2305) (nextExponent prefix421 13 8 15 6 (nodeClosed_of_block (r := 5) case2308) (nextExponent prefix421 13 9 15 6 (nodeClosed_of_block (r := 5) case2311) (finalExponent prefix421 13 10 15 6 (by decide) (by decide +kernel)))))))))))

private theorem case2315 : CaseRange prefix421 15 17 7 :=
  checkedRange (by decide +kernel)

private theorem case2316 : CaseRange prefix421 13 17 7 :=
  rangeClosed_append case2313 case2315

private theorem case2318 : CaseRange prefix422 21 23 5 :=
  checkedRange (by decide +kernel)

private theorem case2320 : CaseRange prefix423 25 29 4 :=
  checkedRange (by decide +kernel)

private theorem case2322 : CaseRange prefix423 29 31 4 :=
  checkedRange (by decide +kernel)

private theorem case2324 : CaseRange prefix424 33 463 3 :=
  checkedRange (by decide +kernel)

private theorem case2326 : CaseRange prefix424 463 467 3 :=
  checkedRange (by decide +kernel)

private theorem case2328 : CaseRange prefix425 469 42957 2 :=
  checkedRange (by decide +kernel)

private theorem case2330 : CaseRange prefix425 42957 64435 2 :=
  checkedRange (by decide +kernel)

private theorem case2332 : CaseRange prefix425 64435 (10 ^ 21) 2 :=
  checkedRange (by decide +kernel)

private theorem case2333 : CaseRange prefix425 42957 (10 ^ 21) 2 :=
  rangeClosed_append case2330 case2332

private theorem case2334 : CaseRange prefix425 469 (10 ^ 21) 2 :=
  rangeClosed_append case2328 case2333

private theorem case2337 : CaseRange prefix426 469 (10 ^ 21) 2 :=
  checkedRange (by decide +kernel)

private theorem case2339 : CaseRange prefix424 467 469 3 :=
  onePrime prefix424 467 2 (by decide) (nextExponent prefix424 467 1 469 2 (nodeClosed_of_block (r := 1) case2334) (nextExponent prefix424 467 2 469 2 (nodeClosed_of_block (r := 1) case2337) (finalExponent prefix424 467 3 469 2 (by decide) (by decide +kernel))))

private theorem case2341 : CaseRange prefix424 469 473 3 :=
  checkedRange (by decide +kernel)

private theorem case2342 : CaseRange prefix424 467 473 3 :=
  rangeClosed_append case2339 case2341

private theorem case2343 : CaseRange prefix424 463 473 3 :=
  rangeClosed_append case2326 case2342

private theorem case2345 : CaseRange prefix424 473 483 3 :=
  checkedRange (by decide +kernel)

private theorem case2346 : CaseRange prefix424 463 483 3 :=
  rangeClosed_append case2343 case2345

private theorem case2348 : CaseRange prefix424 483 505 3 :=
  checkedRange (by decide +kernel)

private theorem case2349 : CaseRange prefix424 463 505 3 :=
  rangeClosed_append case2346 case2348

private theorem case2351 : CaseRange prefix424 505 549 3 :=
  checkedRange (by decide +kernel)

private theorem case2352 : CaseRange prefix424 463 549 3 :=
  rangeClosed_append case2349 case2351

private theorem case2354 : CaseRange prefix424 549 637 3 :=
  checkedRange (by decide +kernel)

private theorem case2355 : CaseRange prefix424 463 637 3 :=
  rangeClosed_append case2352 case2354

private theorem case2357 : CaseRange prefix424 637 811 3 :=
  checkedRange (by decide +kernel)

private theorem case2358 : CaseRange prefix424 463 811 3 :=
  rangeClosed_append case2355 case2357

private theorem case2360 : CaseRange prefix424 811 1159 3 :=
  checkedRange (by decide +kernel)

private theorem case2361 : CaseRange prefix424 463 1159 3 :=
  rangeClosed_append case2358 case2360

private theorem case2363 : CaseRange prefix424 1159 (10 ^ 21) 3 :=
  checkedRange (by decide +kernel)

private theorem case2364 : CaseRange prefix424 463 (10 ^ 21) 3 :=
  rangeClosed_append case2361 case2363

private theorem case2365 : CaseRange prefix424 33 (10 ^ 21) 3 :=
  rangeClosed_append case2324 case2364

private theorem case2368 : CaseRange prefix427 33 (10 ^ 21) 3 :=
  checkedRange (by decide +kernel)

private theorem case2371 : CaseRange prefix428 33 (10 ^ 21) 3 :=
  checkedRange (by decide +kernel)

private theorem case2374 : CaseRange prefix429 33 (10 ^ 21) 3 :=
  checkedRange (by decide +kernel)

private theorem case2377 : CaseRange prefix430 33 (10 ^ 21) 3 :=
  checkedRange (by decide +kernel)

private theorem case2380 : CaseRange prefix431 33 (10 ^ 21) 3 :=
  checkedRange (by decide +kernel)

private theorem case2382 : CaseRange prefix423 31 33 4 :=
  onePrime prefix423 31 3 (by decide) (nextExponent prefix423 31 1 33 3 (nodeClosed_of_block (r := 2) case2365) (nextExponent prefix423 31 2 33 3 (nodeClosed_of_block (r := 2) case2368) (nextExponent prefix423 31 3 33 3 (nodeClosed_of_block (r := 2) case2371) (nextExponent prefix423 31 4 33 3 (nodeClosed_of_block (r := 2) case2374) (nextExponent prefix423 31 5 33 3 (nodeClosed_of_block (r := 2) case2377) (nextExponent prefix423 31 6 33 3 (nodeClosed_of_block (r := 2) case2380) (finalExponent prefix423 31 7 33 3 (by decide) (by decide +kernel))))))))

private theorem case2383 : CaseRange prefix423 29 33 4 :=
  rangeClosed_append case2322 case2382

private theorem case2385 : CaseRange prefix423 33 39 4 :=
  checkedRange (by decide +kernel)

private theorem case2386 : CaseRange prefix423 29 39 4 :=
  rangeClosed_append case2383 case2385

private theorem case2388 : CaseRange prefix423 39 51 4 :=
  checkedRange (by decide +kernel)

private theorem case2389 : CaseRange prefix423 29 51 4 :=
  rangeClosed_append case2386 case2388

private theorem case2391 : CaseRange prefix423 51 73 4 :=
  checkedRange (by decide +kernel)

private theorem case2392 : CaseRange prefix423 29 73 4 :=
  rangeClosed_append case2389 case2391

private theorem case2394 : CaseRange prefix423 73 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case2395 : CaseRange prefix423 29 (10 ^ 21) 4 :=
  rangeClosed_append case2392 case2394

private theorem case2396 : CaseRange prefix423 25 (10 ^ 21) 4 :=
  rangeClosed_append case2320 case2395

private theorem case2399 : CaseRange prefix432 25 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case2402 : CaseRange prefix433 25 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case2405 : CaseRange prefix434 25 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case2408 : CaseRange prefix435 25 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case2411 : CaseRange prefix436 25 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case2414 : CaseRange prefix437 25 (10 ^ 21) 4 :=
  checkedRange (by decide +kernel)

private theorem case2416 : CaseRange prefix422 23 25 5 :=
  onePrime prefix422 23 4 (by decide) (nextExponent prefix422 23 1 25 4 (nodeClosed_of_block (r := 3) case2396) (nextExponent prefix422 23 2 25 4 (nodeClosed_of_block (r := 3) case2399) (nextExponent prefix422 23 3 25 4 (nodeClosed_of_block (r := 3) case2402) (nextExponent prefix422 23 4 25 4 (nodeClosed_of_block (r := 3) case2405) (nextExponent prefix422 23 5 25 4 (nodeClosed_of_block (r := 3) case2408) (nextExponent prefix422 23 6 25 4 (nodeClosed_of_block (r := 3) case2411) (nextExponent prefix422 23 7 25 4 (nodeClosed_of_block (r := 3) case2414) (finalExponent prefix422 23 8 25 4 (by decide) (by decide +kernel)))))))))

private theorem case2417 : CaseRange prefix422 21 25 5 :=
  rangeClosed_append case2318 case2416

private theorem case2419 : CaseRange prefix422 25 29 5 :=
  checkedRange (by decide +kernel)

private theorem case2420 : CaseRange prefix422 21 29 5 :=
  rangeClosed_append case2417 case2419

private theorem case2422 : CaseRange prefix422 29 37 5 :=
  checkedRange (by decide +kernel)

private theorem case2423 : CaseRange prefix422 21 37 5 :=
  rangeClosed_append case2420 case2422

private theorem case2425 : CaseRange prefix422 37 53 5 :=
  checkedRange (by decide +kernel)

private theorem case2426 : CaseRange prefix422 21 53 5 :=
  rangeClosed_append case2423 case2425

private theorem case2428 : CaseRange prefix422 53 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case2429 : CaseRange prefix422 21 (10 ^ 21) 5 :=
  rangeClosed_append case2426 case2428

private theorem case2432 : CaseRange prefix438 21 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case2435 : CaseRange prefix439 21 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case2438 : CaseRange prefix440 21 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case2441 : CaseRange prefix441 21 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case2444 : CaseRange prefix442 21 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case2447 : CaseRange prefix443 21 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case2450 : CaseRange prefix444 21 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case2452 : CaseRange prefix445 19 21 6 :=
  onePrime prefix445 19 5 (by decide) (nextExponent prefix445 19 1 21 5 (nodeClosed_of_block (r := 4) case2429) (nextExponent prefix445 19 2 21 5 (nodeClosed_of_block (r := 4) case2432) (nextExponent prefix445 19 3 21 5 (nodeClosed_of_block (r := 4) case2435) (nextExponent prefix445 19 4 21 5 (nodeClosed_of_block (r := 4) case2438) (nextExponent prefix445 19 5 21 5 (nodeClosed_of_block (r := 4) case2441) (nextExponent prefix445 19 6 21 5 (nodeClosed_of_block (r := 4) case2444) (nextExponent prefix445 19 7 21 5 (nodeClosed_of_block (r := 4) case2447) (nextExponent prefix445 19 8 21 5 (nodeClosed_of_block (r := 4) case2450) (finalExponent prefix445 19 9 21 5 (by decide) (by decide +kernel))))))))))

private theorem case2454 : CaseRange prefix445 21 25 6 :=
  checkedRange (by decide +kernel)

private theorem case2455 : CaseRange prefix445 19 25 6 :=
  rangeClosed_append case2452 case2454

private theorem case2457 : CaseRange prefix445 25 33 6 :=
  checkedRange (by decide +kernel)

private theorem case2458 : CaseRange prefix445 19 33 6 :=
  rangeClosed_append case2455 case2457

private theorem case2460 : CaseRange prefix445 33 49 6 :=
  checkedRange (by decide +kernel)

private theorem case2461 : CaseRange prefix445 19 49 6 :=
  rangeClosed_append case2458 case2460

private theorem case2463 : CaseRange prefix445 49 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2464 : CaseRange prefix445 19 (10 ^ 21) 6 :=
  rangeClosed_append case2461 case2463

private theorem case2467 : CaseRange prefix446 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2470 : CaseRange prefix447 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2473 : CaseRange prefix448 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2476 : CaseRange prefix449 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2479 : CaseRange prefix450 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2482 : CaseRange prefix451 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2485 : CaseRange prefix452 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2487 : CaseRange prefix421 17 19 7 :=
  onePrime prefix421 17 6 (by decide) (nextExponent prefix421 17 1 19 6 (nodeClosed_of_block (r := 5) case2464) (nextExponent prefix421 17 2 19 6 (nodeClosed_of_block (r := 5) case2467) (nextExponent prefix421 17 3 19 6 (nodeClosed_of_block (r := 5) case2470) (nextExponent prefix421 17 4 19 6 (nodeClosed_of_block (r := 5) case2473) (nextExponent prefix421 17 5 19 6 (nodeClosed_of_block (r := 5) case2476) (nextExponent prefix421 17 6 19 6 (nodeClosed_of_block (r := 5) case2479) (nextExponent prefix421 17 7 19 6 (nodeClosed_of_block (r := 5) case2482) (nextExponent prefix421 17 8 19 6 (nodeClosed_of_block (r := 5) case2485) (finalExponent prefix421 17 9 19 6 (by decide) (by decide +kernel))))))))))

private theorem case2489 : CaseRange prefix421 19 23 7 :=
  checkedRange (by decide +kernel)

private theorem case2490 : CaseRange prefix421 17 23 7 :=
  rangeClosed_append case2487 case2489

private theorem case2491 : CaseRange prefix421 13 23 7 :=
  rangeClosed_append case2316 case2490

private theorem case2493 : CaseRange prefix421 23 33 7 :=
  checkedRange (by decide +kernel)

private theorem case2494 : CaseRange prefix421 13 33 7 :=
  rangeClosed_append case2491 case2493

private theorem case2496 : CaseRange prefix421 33 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2497 : CaseRange prefix421 13 (10 ^ 21) 7 :=
  rangeClosed_append case2494 case2496

private theorem case2500 : CaseRange prefix453 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2503 : CaseRange prefix454 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2506 : CaseRange prefix455 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2509 : CaseRange prefix456 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2512 : CaseRange prefix457 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2515 : CaseRange prefix458 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2518 : CaseRange prefix459 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2521 : CaseRange prefix460 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2524 : CaseRange prefix461 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2526 : CaseRange prefix397 11 13 8 :=
  onePrime prefix397 11 7 (by decide) (nextExponent prefix397 11 1 13 7 (nodeClosed_of_block (r := 6) case2497) (nextExponent prefix397 11 2 13 7 (nodeClosed_of_block (r := 6) case2500) (nextExponent prefix397 11 3 13 7 (nodeClosed_of_block (r := 6) case2503) (nextExponent prefix397 11 4 13 7 (nodeClosed_of_block (r := 6) case2506) (nextExponent prefix397 11 5 13 7 (nodeClosed_of_block (r := 6) case2509) (nextExponent prefix397 11 6 13 7 (nodeClosed_of_block (r := 6) case2512) (nextExponent prefix397 11 7 13 7 (nodeClosed_of_block (r := 6) case2515) (nextExponent prefix397 11 8 13 7 (nodeClosed_of_block (r := 6) case2518) (nextExponent prefix397 11 9 13 7 (nodeClosed_of_block (r := 6) case2521) (nextExponent prefix397 11 10 13 7 (nodeClosed_of_block (r := 6) case2524) (finalExponent prefix397 11 11 13 7 (by decide) (by decide +kernel))))))))))))

private theorem case2528 : CaseRange prefix462 15 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2531 : CaseRange prefix463 15 17 7 :=
  checkedRange (by decide +kernel)

private theorem case2533 : CaseRange prefix464 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2536 : CaseRange prefix465 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2539 : CaseRange prefix466 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2542 : CaseRange prefix467 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2545 : CaseRange prefix468 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2548 : CaseRange prefix469 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2551 : CaseRange prefix470 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2553 : CaseRange prefix463 17 19 7 :=
  onePrime prefix463 17 6 (by decide) (nextExponent prefix463 17 1 19 6 (nodeClosed_of_block (r := 5) case2533) (nextExponent prefix463 17 2 19 6 (nodeClosed_of_block (r := 5) case2536) (nextExponent prefix463 17 3 19 6 (nodeClosed_of_block (r := 5) case2539) (nextExponent prefix463 17 4 19 6 (nodeClosed_of_block (r := 5) case2542) (nextExponent prefix463 17 5 19 6 (nodeClosed_of_block (r := 5) case2545) (nextExponent prefix463 17 6 19 6 (nodeClosed_of_block (r := 5) case2548) (nextExponent prefix463 17 7 19 6 (nodeClosed_of_block (r := 5) case2551) (finalExponent prefix463 17 8 19 6 (by decide) (by decide +kernel)))))))))

private theorem case2555 : CaseRange prefix463 19 21 7 :=
  checkedRange (by decide +kernel)

private theorem case2556 : CaseRange prefix463 17 21 7 :=
  rangeClosed_append case2553 case2555

private theorem case2557 : CaseRange prefix463 15 21 7 :=
  rangeClosed_append case2531 case2556

private theorem case2559 : CaseRange prefix463 21 27 7 :=
  checkedRange (by decide +kernel)

private theorem case2560 : CaseRange prefix463 15 27 7 :=
  rangeClosed_append case2557 case2559

private theorem case2562 : CaseRange prefix463 27 39 7 :=
  checkedRange (by decide +kernel)

private theorem case2563 : CaseRange prefix463 15 39 7 :=
  rangeClosed_append case2560 case2562

private theorem case2565 : CaseRange prefix463 39 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2566 : CaseRange prefix463 15 (10 ^ 21) 7 :=
  rangeClosed_append case2563 case2565

private theorem case2569 : CaseRange prefix471 15 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2572 : CaseRange prefix472 15 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2575 : CaseRange prefix473 15 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2578 : CaseRange prefix474 15 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2581 : CaseRange prefix475 15 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2584 : CaseRange prefix476 15 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2587 : CaseRange prefix477 15 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2589 : CaseRange prefix397 13 15 8 :=
  onePrime prefix397 13 7 (by decide) (nextExponent prefix397 13 1 15 7 (nodeClosed_of_block (r := 6) case2528) (nextExponent prefix397 13 2 15 7 (nodeClosed_of_block (r := 6) case2566) (nextExponent prefix397 13 3 15 7 (nodeClosed_of_block (r := 6) case2569) (nextExponent prefix397 13 4 15 7 (nodeClosed_of_block (r := 6) case2572) (nextExponent prefix397 13 5 15 7 (nodeClosed_of_block (r := 6) case2575) (nextExponent prefix397 13 6 15 7 (nodeClosed_of_block (r := 6) case2578) (nextExponent prefix397 13 7 15 7 (nodeClosed_of_block (r := 6) case2581) (nextExponent prefix397 13 8 15 7 (nodeClosed_of_block (r := 6) case2584) (nextExponent prefix397 13 9 15 7 (nodeClosed_of_block (r := 6) case2587) (finalExponent prefix397 13 10 15 7 (by decide) (by decide +kernel)))))))))))

private theorem case2590 : CaseRange prefix397 11 15 8 :=
  rangeClosed_append case2526 case2589

private theorem case2591 : CaseRange prefix397 9 15 8 :=
  rangeClosed_append case2218 case2590

private theorem case2593 : CaseRange prefix397 15 23 8 :=
  checkedRange (by decide +kernel)

private theorem case2594 : CaseRange prefix397 9 23 8 :=
  rangeClosed_append case2591 case2593

private theorem case2596 : CaseRange prefix397 23 (10 ^ 21) 8 :=
  checkedRange (by decide +kernel)

private theorem case2597 : CaseRange prefix397 9 (10 ^ 21) 8 :=
  rangeClosed_append case2594 case2596

private theorem case2600 : CaseRange prefix478 9 11 8 :=
  checkedRange (by decide +kernel)

private theorem case2602 : CaseRange prefix479 15 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2605 : CaseRange prefix480 15 17 6 :=
  checkedRange (by decide +kernel)

private theorem case2607 : CaseRange prefix481 19 33 5 :=
  checkedRange (by decide +kernel)

private theorem case2609 : CaseRange prefix481 33 61 5 :=
  checkedRange (by decide +kernel)

private theorem case2611 : CaseRange prefix481 61 91 5 :=
  checkedRange (by decide +kernel)

private theorem case2612 : CaseRange prefix481 33 91 5 :=
  rangeClosed_append case2609 case2611

private theorem case2614 : CaseRange prefix481 91 151 5 :=
  checkedRange (by decide +kernel)

private theorem case2615 : CaseRange prefix481 33 151 5 :=
  rangeClosed_append case2612 case2614

private theorem case2617 : CaseRange prefix481 151 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case2618 : CaseRange prefix481 33 (10 ^ 21) 5 :=
  rangeClosed_append case2615 case2617

private theorem case2619 : CaseRange prefix481 19 (10 ^ 21) 5 :=
  rangeClosed_append case2607 case2618

private theorem case2622 : CaseRange prefix482 19 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case2625 : CaseRange prefix483 19 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case2628 : CaseRange prefix484 19 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case2631 : CaseRange prefix485 19 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case2634 : CaseRange prefix486 19 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case2637 : CaseRange prefix487 19 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case2639 : CaseRange prefix480 17 19 6 :=
  onePrime prefix480 17 5 (by decide) (nextExponent prefix480 17 1 19 5 (nodeClosed_of_block (r := 4) case2619) (nextExponent prefix480 17 2 19 5 (nodeClosed_of_block (r := 4) case2622) (nextExponent prefix480 17 3 19 5 (nodeClosed_of_block (r := 4) case2625) (nextExponent prefix480 17 4 19 5 (nodeClosed_of_block (r := 4) case2628) (nextExponent prefix480 17 5 19 5 (nodeClosed_of_block (r := 4) case2631) (nextExponent prefix480 17 6 19 5 (nodeClosed_of_block (r := 4) case2634) (nextExponent prefix480 17 7 19 5 (nodeClosed_of_block (r := 4) case2637) (finalExponent prefix480 17 8 19 5 (by decide) (by decide +kernel)))))))))

private theorem case2641 : CaseRange prefix480 19 21 6 :=
  checkedRange (by decide +kernel)

private theorem case2642 : CaseRange prefix480 17 21 6 :=
  rangeClosed_append case2639 case2641

private theorem case2643 : CaseRange prefix480 15 21 6 :=
  rangeClosed_append case2605 case2642

private theorem case2645 : CaseRange prefix480 21 29 6 :=
  checkedRange (by decide +kernel)

private theorem case2646 : CaseRange prefix480 15 29 6 :=
  rangeClosed_append case2643 case2645

private theorem case2648 : CaseRange prefix480 29 43 6 :=
  checkedRange (by decide +kernel)

private theorem case2649 : CaseRange prefix480 15 43 6 :=
  rangeClosed_append case2646 case2648

private theorem case2651 : CaseRange prefix480 43 71 6 :=
  checkedRange (by decide +kernel)

private theorem case2652 : CaseRange prefix480 15 71 6 :=
  rangeClosed_append case2649 case2651

private theorem case2654 : CaseRange prefix480 71 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2655 : CaseRange prefix480 15 (10 ^ 21) 6 :=
  rangeClosed_append case2652 case2654

private theorem case2658 : CaseRange prefix488 15 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2661 : CaseRange prefix489 15 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2664 : CaseRange prefix490 15 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2667 : CaseRange prefix491 15 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2670 : CaseRange prefix492 15 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2673 : CaseRange prefix493 15 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2675 : CaseRange prefix494 13 15 7 :=
  onePrime prefix494 13 6 (by decide) (nextExponent prefix494 13 1 15 6 (nodeClosed_of_block (r := 5) case2602) (nextExponent prefix494 13 2 15 6 (nodeClosed_of_block (r := 5) case2655) (nextExponent prefix494 13 3 15 6 (nodeClosed_of_block (r := 5) case2658) (nextExponent prefix494 13 4 15 6 (nodeClosed_of_block (r := 5) case2661) (nextExponent prefix494 13 5 15 6 (nodeClosed_of_block (r := 5) case2664) (nextExponent prefix494 13 6 15 6 (nodeClosed_of_block (r := 5) case2667) (nextExponent prefix494 13 7 15 6 (nodeClosed_of_block (r := 5) case2670) (nextExponent prefix494 13 8 15 6 (nodeClosed_of_block (r := 5) case2673) (finalExponent prefix494 13 9 15 6 (by decide) (by decide +kernel))))))))))

private theorem case2677 : CaseRange prefix494 15 17 7 :=
  checkedRange (by decide +kernel)

private theorem case2678 : CaseRange prefix494 13 17 7 :=
  rangeClosed_append case2675 case2677

private theorem case2680 : CaseRange prefix495 19 21 6 :=
  checkedRange (by decide +kernel)

private theorem case2682 : CaseRange prefix495 21 23 6 :=
  checkedRange (by decide +kernel)

private theorem case2684 : CaseRange prefix496 25 43 5 :=
  checkedRange (by decide +kernel)

private theorem case2686 : CaseRange prefix496 43 63 5 :=
  checkedRange (by decide +kernel)

private theorem case2687 : CaseRange prefix496 25 63 5 :=
  rangeClosed_append case2684 case2686

private theorem case2689 : CaseRange prefix496 63 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case2690 : CaseRange prefix496 25 (10 ^ 21) 5 :=
  rangeClosed_append case2687 case2689

private theorem case2693 : CaseRange prefix497 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case2696 : CaseRange prefix498 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case2699 : CaseRange prefix499 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case2702 : CaseRange prefix500 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case2705 : CaseRange prefix501 25 (10 ^ 21) 5 :=
  checkedRange (by decide +kernel)

private theorem case2707 : CaseRange prefix495 23 25 6 :=
  onePrime prefix495 23 5 (by decide) (nextExponent prefix495 23 1 25 5 (nodeClosed_of_block (r := 4) case2690) (nextExponent prefix495 23 2 25 5 (nodeClosed_of_block (r := 4) case2693) (nextExponent prefix495 23 3 25 5 (nodeClosed_of_block (r := 4) case2696) (nextExponent prefix495 23 4 25 5 (nodeClosed_of_block (r := 4) case2699) (nextExponent prefix495 23 5 25 5 (nodeClosed_of_block (r := 4) case2702) (nextExponent prefix495 23 6 25 5 (nodeClosed_of_block (r := 4) case2705) (finalExponent prefix495 23 7 25 5 (by decide) (by decide +kernel))))))))

private theorem case2708 : CaseRange prefix495 21 25 6 :=
  rangeClosed_append case2682 case2707

private theorem case2709 : CaseRange prefix495 19 25 6 :=
  rangeClosed_append case2680 case2708

private theorem case2711 : CaseRange prefix495 25 33 6 :=
  checkedRange (by decide +kernel)

private theorem case2712 : CaseRange prefix495 19 33 6 :=
  rangeClosed_append case2709 case2711

private theorem case2714 : CaseRange prefix495 33 49 6 :=
  checkedRange (by decide +kernel)

private theorem case2715 : CaseRange prefix495 19 49 6 :=
  rangeClosed_append case2712 case2714

private theorem case2717 : CaseRange prefix495 49 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2718 : CaseRange prefix495 19 (10 ^ 21) 6 :=
  rangeClosed_append case2715 case2717

private theorem case2721 : CaseRange prefix502 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2724 : CaseRange prefix503 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2727 : CaseRange prefix504 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2730 : CaseRange prefix505 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2733 : CaseRange prefix506 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2736 : CaseRange prefix507 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2738 : CaseRange prefix494 17 19 7 :=
  onePrime prefix494 17 6 (by decide) (nextExponent prefix494 17 1 19 6 (nodeClosed_of_block (r := 5) case2718) (nextExponent prefix494 17 2 19 6 (nodeClosed_of_block (r := 5) case2721) (nextExponent prefix494 17 3 19 6 (nodeClosed_of_block (r := 5) case2724) (nextExponent prefix494 17 4 19 6 (nodeClosed_of_block (r := 5) case2727) (nextExponent prefix494 17 5 19 6 (nodeClosed_of_block (r := 5) case2730) (nextExponent prefix494 17 6 19 6 (nodeClosed_of_block (r := 5) case2733) (nextExponent prefix494 17 7 19 6 (nodeClosed_of_block (r := 5) case2736) (finalExponent prefix494 17 8 19 6 (by decide) (by decide +kernel)))))))))

private theorem case2740 : CaseRange prefix494 19 23 7 :=
  checkedRange (by decide +kernel)

private theorem case2741 : CaseRange prefix494 17 23 7 :=
  rangeClosed_append case2738 case2740

private theorem case2742 : CaseRange prefix494 13 23 7 :=
  rangeClosed_append case2678 case2741

private theorem case2744 : CaseRange prefix494 23 33 7 :=
  checkedRange (by decide +kernel)

private theorem case2745 : CaseRange prefix494 13 33 7 :=
  rangeClosed_append case2742 case2744

private theorem case2747 : CaseRange prefix494 33 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2748 : CaseRange prefix494 13 (10 ^ 21) 7 :=
  rangeClosed_append case2745 case2747

private theorem case2751 : CaseRange prefix508 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2754 : CaseRange prefix509 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2757 : CaseRange prefix510 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2760 : CaseRange prefix511 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2763 : CaseRange prefix512 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2766 : CaseRange prefix513 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2769 : CaseRange prefix514 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2772 : CaseRange prefix515 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2774 : CaseRange prefix478 11 13 8 :=
  onePrime prefix478 11 7 (by decide) (nextExponent prefix478 11 1 13 7 (nodeClosed_of_block (r := 6) case2748) (nextExponent prefix478 11 2 13 7 (nodeClosed_of_block (r := 6) case2751) (nextExponent prefix478 11 3 13 7 (nodeClosed_of_block (r := 6) case2754) (nextExponent prefix478 11 4 13 7 (nodeClosed_of_block (r := 6) case2757) (nextExponent prefix478 11 5 13 7 (nodeClosed_of_block (r := 6) case2760) (nextExponent prefix478 11 6 13 7 (nodeClosed_of_block (r := 6) case2763) (nextExponent prefix478 11 7 13 7 (nodeClosed_of_block (r := 6) case2766) (nextExponent prefix478 11 8 13 7 (nodeClosed_of_block (r := 6) case2769) (nextExponent prefix478 11 9 13 7 (nodeClosed_of_block (r := 6) case2772) (finalExponent prefix478 11 10 13 7 (by decide) (by decide +kernel)))))))))))

private theorem case2776 : CaseRange prefix478 13 15 8 :=
  checkedRange (by decide +kernel)

private theorem case2777 : CaseRange prefix478 11 15 8 :=
  rangeClosed_append case2774 case2776

private theorem case2778 : CaseRange prefix478 9 15 8 :=
  rangeClosed_append case2600 case2777

private theorem case2780 : CaseRange prefix478 15 23 8 :=
  checkedRange (by decide +kernel)

private theorem case2781 : CaseRange prefix478 9 23 8 :=
  rangeClosed_append case2778 case2780

private theorem case2783 : CaseRange prefix478 23 (10 ^ 21) 8 :=
  checkedRange (by decide +kernel)

private theorem case2784 : CaseRange prefix478 9 (10 ^ 21) 8 :=
  rangeClosed_append case2781 case2783

private theorem case2787 : CaseRange prefix516 9 11 8 :=
  checkedRange (by decide +kernel)

private theorem case2789 : CaseRange prefix517 13 17 7 :=
  checkedRange (by decide +kernel)

private theorem case2791 : CaseRange prefix518 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2794 : CaseRange prefix519 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2797 : CaseRange prefix520 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2800 : CaseRange prefix521 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2803 : CaseRange prefix522 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2806 : CaseRange prefix523 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2809 : CaseRange prefix524 19 (10 ^ 21) 6 :=
  checkedRange (by decide +kernel)

private theorem case2811 : CaseRange prefix517 17 19 7 :=
  onePrime prefix517 17 6 (by decide) (nextExponent prefix517 17 1 19 6 (nodeClosed_of_block (r := 5) case2791) (nextExponent prefix517 17 2 19 6 (nodeClosed_of_block (r := 5) case2794) (nextExponent prefix517 17 3 19 6 (nodeClosed_of_block (r := 5) case2797) (nextExponent prefix517 17 4 19 6 (nodeClosed_of_block (r := 5) case2800) (nextExponent prefix517 17 5 19 6 (nodeClosed_of_block (r := 5) case2803) (nextExponent prefix517 17 6 19 6 (nodeClosed_of_block (r := 5) case2806) (nextExponent prefix517 17 7 19 6 (nodeClosed_of_block (r := 5) case2809) (finalExponent prefix517 17 8 19 6 (by decide) (by decide +kernel)))))))))

private theorem case2813 : CaseRange prefix517 19 23 7 :=
  checkedRange (by decide +kernel)

private theorem case2814 : CaseRange prefix517 17 23 7 :=
  rangeClosed_append case2811 case2813

private theorem case2815 : CaseRange prefix517 13 23 7 :=
  rangeClosed_append case2789 case2814

private theorem case2817 : CaseRange prefix517 23 33 7 :=
  checkedRange (by decide +kernel)

private theorem case2818 : CaseRange prefix517 13 33 7 :=
  rangeClosed_append case2815 case2817

private theorem case2820 : CaseRange prefix517 33 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2821 : CaseRange prefix517 13 (10 ^ 21) 7 :=
  rangeClosed_append case2818 case2820

private theorem case2824 : CaseRange prefix525 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2827 : CaseRange prefix526 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2830 : CaseRange prefix527 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2833 : CaseRange prefix528 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2836 : CaseRange prefix529 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2839 : CaseRange prefix530 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2842 : CaseRange prefix531 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2844 : CaseRange prefix516 11 13 8 :=
  onePrime prefix516 11 7 (by decide) (nextExponent prefix516 11 1 13 7 (nodeClosed_of_block (r := 6) case2821) (nextExponent prefix516 11 2 13 7 (nodeClosed_of_block (r := 6) case2824) (nextExponent prefix516 11 3 13 7 (nodeClosed_of_block (r := 6) case2827) (nextExponent prefix516 11 4 13 7 (nodeClosed_of_block (r := 6) case2830) (nextExponent prefix516 11 5 13 7 (nodeClosed_of_block (r := 6) case2833) (nextExponent prefix516 11 6 13 7 (nodeClosed_of_block (r := 6) case2836) (nextExponent prefix516 11 7 13 7 (nodeClosed_of_block (r := 6) case2839) (nextExponent prefix516 11 8 13 7 (nodeClosed_of_block (r := 6) case2842) (finalExponent prefix516 11 9 13 7 (by decide) (by decide +kernel))))))))))

private theorem case2846 : CaseRange prefix516 13 15 8 :=
  checkedRange (by decide +kernel)

private theorem case2847 : CaseRange prefix516 11 15 8 :=
  rangeClosed_append case2844 case2846

private theorem case2848 : CaseRange prefix516 9 15 8 :=
  rangeClosed_append case2787 case2847

private theorem case2850 : CaseRange prefix516 15 23 8 :=
  checkedRange (by decide +kernel)

private theorem case2851 : CaseRange prefix516 9 23 8 :=
  rangeClosed_append case2848 case2850

private theorem case2853 : CaseRange prefix516 23 (10 ^ 21) 8 :=
  checkedRange (by decide +kernel)

private theorem case2854 : CaseRange prefix516 9 (10 ^ 21) 8 :=
  rangeClosed_append case2851 case2853

private theorem case2857 : CaseRange prefix532 9 11 8 :=
  checkedRange (by decide +kernel)

private theorem case2859 : CaseRange prefix533 13 17 7 :=
  checkedRange (by decide +kernel)

private theorem case2861 : CaseRange prefix533 17 23 7 :=
  checkedRange (by decide +kernel)

private theorem case2862 : CaseRange prefix533 13 23 7 :=
  rangeClosed_append case2859 case2861

private theorem case2864 : CaseRange prefix533 23 33 7 :=
  checkedRange (by decide +kernel)

private theorem case2865 : CaseRange prefix533 13 33 7 :=
  rangeClosed_append case2862 case2864

private theorem case2867 : CaseRange prefix533 33 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2868 : CaseRange prefix533 13 (10 ^ 21) 7 :=
  rangeClosed_append case2865 case2867

private theorem case2871 : CaseRange prefix534 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2874 : CaseRange prefix535 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2877 : CaseRange prefix536 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2880 : CaseRange prefix537 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2883 : CaseRange prefix538 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2886 : CaseRange prefix539 13 (10 ^ 21) 7 :=
  checkedRange (by decide +kernel)

private theorem case2888 : CaseRange prefix532 11 13 8 :=
  onePrime prefix532 11 7 (by decide) (nextExponent prefix532 11 1 13 7 (nodeClosed_of_block (r := 6) case2868) (nextExponent prefix532 11 2 13 7 (nodeClosed_of_block (r := 6) case2871) (nextExponent prefix532 11 3 13 7 (nodeClosed_of_block (r := 6) case2874) (nextExponent prefix532 11 4 13 7 (nodeClosed_of_block (r := 6) case2877) (nextExponent prefix532 11 5 13 7 (nodeClosed_of_block (r := 6) case2880) (nextExponent prefix532 11 6 13 7 (nodeClosed_of_block (r := 6) case2883) (nextExponent prefix532 11 7 13 7 (nodeClosed_of_block (r := 6) case2886) (finalExponent prefix532 11 8 13 7 (by decide) (by decide +kernel)))))))))

private theorem case2890 : CaseRange prefix532 13 15 8 :=
  checkedRange (by decide +kernel)

private theorem case2891 : CaseRange prefix532 11 15 8 :=
  rangeClosed_append case2888 case2890

private theorem case2892 : CaseRange prefix532 9 15 8 :=
  rangeClosed_append case2857 case2891

private theorem case2894 : CaseRange prefix532 15 23 8 :=
  checkedRange (by decide +kernel)

private theorem case2895 : CaseRange prefix532 9 23 8 :=
  rangeClosed_append case2892 case2894

private theorem case2897 : CaseRange prefix532 23 (10 ^ 21) 8 :=
  checkedRange (by decide +kernel)

private theorem case2898 : CaseRange prefix532 9 (10 ^ 21) 8 :=
  rangeClosed_append case2895 case2897

private theorem case2901 : CaseRange prefix540 9 (10 ^ 21) 8 :=
  checkedRange (by decide +kernel)

private theorem case2904 : CaseRange prefix541 9 (10 ^ 21) 8 :=
  checkedRange (by decide +kernel)

private theorem case2907 : CaseRange prefix542 9 (10 ^ 21) 8 :=
  checkedRange (by decide +kernel)

private theorem case2910 : CaseRange prefix543 9 (10 ^ 21) 8 :=
  checkedRange (by decide +kernel)

private theorem case2913 : CaseRange prefix544 9 (10 ^ 21) 8 :=
  checkedRange (by decide +kernel)

private theorem case2916 : CaseRange prefix545 9 (10 ^ 21) 8 :=
  checkedRange (by decide +kernel)

private theorem case2919 : CaseRange prefix546 9 (10 ^ 21) 8 :=
  checkedRange (by decide +kernel)

private theorem case2922 : CaseRange prefix547 9 (10 ^ 21) 8 :=
  checkedRange (by decide +kernel)

private theorem case2925 : CaseRange prefix548 9 (10 ^ 21) 8 :=
  checkedRange (by decide +kernel)

private theorem case2927 : CaseRange prefix396 7 9 9 :=
  onePrime prefix396 7 8 (by decide) (nextExponent prefix396 7 1 9 8 (nodeClosed_of_block (r := 7) case2597) (nextExponent prefix396 7 2 9 8 (nodeClosed_of_block (r := 7) case2784) (nextExponent prefix396 7 3 9 8 (nodeClosed_of_block (r := 7) case2854) (nextExponent prefix396 7 4 9 8 (nodeClosed_of_block (r := 7) case2898) (nextExponent prefix396 7 5 9 8 (nodeClosed_of_block (r := 7) case2901) (nextExponent prefix396 7 6 9 8 (nodeClosed_of_block (r := 7) case2904) (nextExponent prefix396 7 7 9 8 (nodeClosed_of_block (r := 7) case2907) (nextExponent prefix396 7 8 9 8 (nodeClosed_of_block (r := 7) case2910) (nextExponent prefix396 7 9 9 8 (nodeClosed_of_block (r := 7) case2913) (nextExponent prefix396 7 10 9 8 (nodeClosed_of_block (r := 7) case2916) (nextExponent prefix396 7 11 9 8 (nodeClosed_of_block (r := 7) case2919) (nextExponent prefix396 7 12 9 8 (nodeClosed_of_block (r := 7) case2922) (nextExponent prefix396 7 13 9 8 (nodeClosed_of_block (r := 7) case2925) (finalExponent prefix396 7 14 9 8 (by decide) (by decide +kernel)))))))))))))))

private theorem case2929 : CaseRange prefix396 9 15 9 :=
  checkedRange (by decide +kernel)

private theorem case2931 : CaseRange prefix396 15 (10 ^ 21) 9 :=
  checkedRange (by decide +kernel)

theorem tenPrimeValuationOne : CaseRange prefix396 5 (10 ^ 21) 9 :=
  rangeClosed_append case2216 (rangeClosed_append case2927 (rangeClosed_append case2929 case2931))


end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1.H1 := by
  intro n hn ho ha hprim hthree hcard hval
  apply k10_root hn ho ha hprim hcard hthree
  rw [hval]
  exact OddWeirdSubproblems.tenPrimeValuationOne
