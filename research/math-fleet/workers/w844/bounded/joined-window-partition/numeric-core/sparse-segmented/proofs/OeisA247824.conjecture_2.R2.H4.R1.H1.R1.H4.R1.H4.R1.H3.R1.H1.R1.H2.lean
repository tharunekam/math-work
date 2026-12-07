import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic
import Mathlib

/-!
# Exact middle interval from 0 through 4,718,592

The signed-prefix calculation combines the two ordered cutoff lists and keeps the periodic sieve data for all segments of each width. The original prime sieve is due to @tushargupta-hy. @tharunekam specialized the signed intervals for @VestigeClub’s reduction of Khai-Hoan Nguyen-Dang’s counterexample.
-/

section
/-!
# Cumulative population counts for the W844 middle-sieve certificates

The W844 proportional special-leaf counts use the segmented sieve formalized by
@tushargupta-hy. This evaluator adds the bit count of the newly exposed interval
at each requested prefix. An out-of-order request uses the original count.
-/

namespace W844.PrefixSlices

open Finset

/-- Number of set bits of `mask` below `length`. -/
def rank (mask length : ℕ) : ℕ :=
  ((range length).filter fun i => mask.testBit i).card

theorem rank_add (mask start width : ℕ) :
    rank mask (start + width) = rank mask start + rank (mask >>> start) width := by
  simp only [rank, card_filter, sum_range_add, Nat.testBit_shiftRight]

section

variable (chunk : ℕ → ℕ → ℕ) (limit : ℕ)

/-- Advance one known prefix rank and fall back on the original oracle outside the certified interval. -/
def advance (mask previous next count : ℕ) : ℕ :=
  if previous ≤ next ∧ next ≤ limit then
    count + chunk (mask >>> previous) (next - previous)
  else
    chunk mask next

variable (spec : ∀ mask length, length ≤ limit → chunk mask length = rank mask length)

include spec in
theorem advance_correct (mask previous next count : ℕ) (hc : count = chunk mask previous) :
    advance chunk limit mask previous next count = chunk mask next := by
  unfold advance
  split_ifs with h
  · have hprev := h.1.trans h.2
    have hwidth : next - previous ≤ limit := by omega
    rw [hc, spec mask previous hprev, spec (mask >>> previous) (next - previous) hwidth,
      spec mask next h.2, ← rank_add]
    rw [show previous + (next - previous) = next by omega]
  · rfl

structure State where
  length : ℕ
  count : ℕ
  total : ℕ

/-- Sweep any ordering of requests. Consecutive increasing requests use disjoint bit slices. -/
def sweep (mask : ℕ) (lengthOf : ℕ → ℕ) : List ℕ → State → State
  | [], state => state
  | term :: rest, state =>
    let length := lengthOf term
    let count := advance chunk limit mask state.length length state.count
    sweep mask lengthOf rest ⟨length, count, state.total + count⟩

include spec in
theorem sweep_correct (mask : ℕ) (lengthOf : ℕ → ℕ) (terms : List ℕ) (state : State)
    (hc : state.count = chunk mask state.length) :
    let result := sweep chunk limit mask lengthOf terms state
    result.count = chunk mask result.length ∧
      result.total = state.total + (terms.map (fun n => chunk mask (lengthOf n))).sum := by
  induction terms generalizing state with
  | nil => simpa [sweep] using hc
  | cons n terms ih =>
    let length := lengthOf n
    let count := advance chunk limit mask state.length length state.count
    let next : State := ⟨length, count, state.total + count⟩
    have hcount : count = chunk mask length := advance_correct chunk limit spec _ _ _ _ hc
    have hnext : next.count = chunk mask next.length := hcount
    obtain ⟨hr, ht⟩ := ih next hnext
    exact ⟨hr, by
      change (sweep chunk limit mask lengthOf terms next).total =
        state.total + ((chunk mask length) + (terms.map (fun n => chunk mask (lengthOf n))).sum)
      rw [ht]
      change (state.total + count) + _ = _
      rw [hcount, Nat.add_assoc]⟩

/-- Sum the requested ranks, including a full segment repeated `weight` times. -/
def weighted (mask width weight : ℕ) (lengthOf : ℕ → ℕ) (terms : List ℕ) : ℕ :=
  let state := sweep chunk limit mask lengthOf terms.reverse ⟨0, chunk mask 0, 0⟩
  if weight = 0 then state.total
  else state.total + weight * advance chunk limit mask state.length width state.count

include spec in
theorem weighted_correct (mask width weight : ℕ) (lengthOf : ℕ → ℕ) (terms : List ℕ) :
    weighted chunk limit mask width weight lengthOf terms =
      weight * chunk mask width + (terms.map (fun n => chunk mask (lengthOf n))).sum := by
  let init : State := ⟨0, chunk mask 0, 0⟩
  let state := sweep chunk limit mask lengthOf terms.reverse init
  obtain ⟨hr, ht⟩ := sweep_correct chunk limit spec mask lengthOf terms.reverse init rfl
  have counted : state.count = chunk mask state.length := hr
  have total : state.total = (terms.map (fun n => chunk mask (lengthOf n))).sum := by
    simpa only [init, Nat.zero_add, List.map_reverse, List.sum_reverse] using ht
  have full := advance_correct chunk limit spec mask state.length width state.count counted
  change (if weight = 0 then state.total else
      state.total + weight * advance chunk limit mask state.length width state.count) = _
  split_ifs with h
  · simp [h, total]
  · rw [full, total, Nat.add_comm]

end

end W844.PrefixSlices
end

section
/-!
# Signed prefix events and the first nonempty rough rows

A signed prefix whose exclusive endpoint is q contributes on all earlier cells.
Sweeping the events in order makes the weight constant between consecutive
endpoints. The telescoping identity holds for any prefix functional.
-/

namespace W844.RowEvents

def total : List (ℕ × ℤ) → ℤ
  | [] => 0
  | (_, c) :: tail => c + total tail

def prefixSum (P : ℕ → ℤ) : List (ℕ × ℤ) → ℤ
  | [] => 0
  | (q, c) :: tail => c * P q + prefixSum P tail

def sweep (P : ℕ → ℤ) (start : ℕ) (active : ℤ) : List (ℕ × ℤ) → ℤ
  | [] => 0
  | (q, c) :: tail => active * (P q - P start) + sweep P q (active-c) tail

theorem sweep_correct (P : ℕ → ℤ) (events : List (ℕ × ℤ)) (start : ℕ) :
    sweep P start (total events) events = prefixSum P events - total events * P start := by
  induction events generalizing start with
  | nil => simp [total, prefixSum, sweep]
  | cons entry tail ih =>
    rcases entry with ⟨q, c⟩
    simp only [total, prefixSum, sweep]
    rw [show c + total tail - c = total tail by ring, ih]
    ring

theorem from_zero (P : ℕ → ℤ) (zero : P 0 = 0) (events : List (ℕ × ℤ)) :
    sweep P 0 (total events) events = prefixSum P events := by
  simp [sweep_correct, zero]

end W844.RowEvents
end

section
/-! Integrate both signs of a special-leaf sum in a single pass over the mask. -/

namespace W844.JoinedSlices
open W844.RowEvents W844.PrefixSlices

abbrev Event := ℕ × ℤ

def mergeEvents : ℕ → List Event → List Event → List Event
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, x :: xs, [] => x :: xs
  | n+1, x :: xs, y :: ys =>
    if x.1 ≤ y.1 then x :: mergeEvents n xs (y :: ys)
    else y :: mergeEvents n (x :: xs) ys

theorem prefix_append (P : ℕ → ℤ) (xs ys : List Event) :
    prefixSum P (xs ++ ys) = prefixSum P xs + prefixSum P ys := by
  induction xs with
  | nil => simp [prefixSum]
  | cons x xs ih =>
    obtain ⟨q,c⟩ := x
    simp [prefixSum, ih, add_assoc]

theorem prefix_merge (P : ℕ → ℤ) (fuel : ℕ) (xs ys : List Event) :
    prefixSum P (mergeEvents fuel xs ys) = prefixSum P xs + prefixSum P ys := by
  induction fuel generalizing xs ys with
  | zero => exact prefix_append P xs ys
  | succ n ih =>
    cases xs with
    | nil => simp [mergeEvents, prefixSum]
    | cons x xs =>
      rcases x with ⟨q,c⟩
      cases ys with
      | nil => simp [mergeEvents, prefixSum]
      | cons y ys =>
        rcases y with ⟨r,d⟩
        by_cases h : q ≤ r
        · simp [mergeEvents, h, prefixSum, ih, add_assoc]
        · simp [mergeEvents, h, prefixSum, ih]; ring

theorem constant_events (P : ℕ → ℤ) (c : ℤ) (xs : List ℕ) :
    prefixSum P (xs.map (fun x => (x,c))) = c * (xs.map P).sum := by
  induction xs with
  | nil => simp [prefixSum]
  | cons x xs ih => simp [prefixSum, ih, mul_add]

variable (chunk : ℕ → ℕ → ℕ) (limit : ℕ)
variable (spec : ∀ mask n, n ≤ limit → chunk mask n = rank mask n)

/-- Only count a disjoint slice when the two endpoints are within its certified extent. -/
def difference (mask a b : ℕ) : ℤ :=
  if a ≤ b ∧ b ≤ limit then (chunk (mask >>> a) (b-a) : ℤ)
  else (chunk mask b : ℤ) - chunk mask a

include spec in
theorem difference_eq (mask a b : ℕ) :
    difference chunk limit mask a b = (chunk mask b : ℤ) - chunk mask a := by
  by_cases h : a ≤ b ∧ b ≤ limit
  · rw [difference, if_pos h]
    have add := advance_correct chunk limit spec mask a b (chunk mask a) rfl
    simp only [advance, if_pos h] at add
    have castAdd := congrArg (fun n : ℕ => (n : ℤ)) add
    push_cast at castAdd
    omega
  · simp [difference, h]

/-- A zero net coefficient bypasses the population count on the entire current interval. -/
def integrate (mask : ℕ) : List Event → ℕ → ℤ → ℤ
  | [], _, _ => 0
  | (finish,delta) :: rest, start, active =>
    (if active = 0 then 0 else active * difference chunk limit mask start finish) +
    integrate mask rest finish (active-delta)

include spec in
theorem integrate_eq (mask : ℕ) (events : List Event) (start : ℕ) (active : ℤ) :
    integrate chunk limit mask events start active =
      W844.RowEvents.sweep (fun q => (chunk mask q : ℤ)) start active events := by
  induction events generalizing start active with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨q,c⟩ := e
    simp only [integrate, W844.RowEvents.sweep]
    rw [ih]
    by_cases h : active = 0 <;> simp [h, difference_eq chunk limit spec]

def signedEvents (width : ℕ) (whole : ℤ) (positive negative : List ℕ) : List Event :=
  mergeEvents (positive.length + negative.length)
    (positive.map (fun q => (q,1))) (negative.map (fun q => (q,-1))) ++ [(width,whole)]

def joined (mask width : ℕ) (whole : ℤ) (positive negative : List ℕ) : ℤ :=
  let events := signedEvents width whole positive negative
  integrate chunk limit mask events 0 (total events)

include spec in
theorem joined_correct (mask width : ℕ) (whole : ℤ) (positive negative : List ℕ)
    (zero : chunk mask 0 = 0) :
    joined chunk limit mask width whole positive negative =
      whole * (chunk mask width : ℤ) +
        (positive.map (fun q => (chunk mask q : ℤ))).sum -
        (negative.map (fun q => (chunk mask q : ℤ))).sum := by
  let P : ℕ → ℤ := fun q => (chunk mask q : ℤ)
  have p0 : P 0 = 0 := by simp [P,zero]
  unfold joined
  rw [integrate_eq chunk limit spec]
  change W844.RowEvents.sweep P 0 _ _ = _
  rw [from_zero P p0]
  unfold signedEvents
  rw [prefix_append, prefix_merge, constant_events, constant_events]
  simp [prefixSum,P]; ring


theorem cast_sum (f : ℕ → ℕ) (xs : List ℕ) :
    (xs.map (fun n => (f n : ℤ))).sum = ((xs.map f).sum : ℤ) := by
  induction xs with
  | nil => simp
  | cons n xs ih => simp [ih]

theorem reversed_sum (mask : ℕ) (project : ℕ → ℕ) (xs : List ℕ) :
    ((xs.reverse.map project).map (fun q => (chunk mask q : ℤ))).sum =
      ((xs.map (fun n => chunk mask (project n))).sum : ℤ) := by
  simp only [List.map_reverse, List.sum_reverse, List.map_map]
  exact cast_sum (fun n => chunk mask (project n)) xs

include spec in
/-- Replace the two calls of the donor's weighted rank sweep, for any input ordering. -/
theorem joined_weighted (mask width positiveCount negativeCount : ℕ)
    (project : ℕ → ℕ) (positive negative : List ℕ) (zero : chunk mask 0 = 0) :
    joined chunk limit mask width ((positiveCount : ℤ) - negativeCount)
      (positive.reverse.map project) (negative.reverse.map project) =
      (weighted chunk limit mask width positiveCount project positive : ℤ) -
        weighted chunk limit mask width negativeCount project negative := by
  rw [joined_correct chunk limit spec _ _ _ _ _ zero,
      weighted_correct chunk limit spec mask width positiveCount project positive,
      weighted_correct chunk limit spec mask width negativeCount project negative,
      reversed_sum chunk, reversed_sum chunk]
  push_cast
  ring


end W844.JoinedSlices
end

section
-- Credit: @tharunekam computed the absolute prime-count certificates.
-- The segmented sieve and modular identities are due to @tushargupta-hy
-- (#167887, #168753, #188865). @VestigeClub supplied the endpoint reduction
-- for the counterexample found by Khai-Hoan Nguyen-Dang.

namespace W844MiddleSlice4_1.Slices

open Finset

/-- Number of set bits of `mask` below `length`. -/
def rank (mask length : ℕ) : ℕ :=
  ((range length).filter fun i => mask.testBit i).card

theorem rank_add (mask start width : ℕ) :
    rank mask (start + width) = rank mask start + rank (mask >>> start) width := by
  simp only [rank, card_filter, sum_range_add, Nat.testBit_shiftRight]

section

variable (chunk : ℕ → ℕ → ℕ) (limit : ℕ)

/-- Advance one known prefix rank and fall back on the original oracle outside the certified interval. -/
def advance (mask previous next count : ℕ) : ℕ :=
  if previous ≤ next ∧ next ≤ limit then
    count + chunk (mask >>> previous) (next - previous)
  else
    chunk mask next

variable (spec : ∀ mask length, length ≤ limit → chunk mask length = rank mask length)

include spec in
theorem advance_correct (mask previous next count : ℕ) (hc : count = chunk mask previous) :
    advance chunk limit mask previous next count = chunk mask next := by
  unfold advance
  split_ifs with h
  · have hprev := h.1.trans h.2
    have hwidth : next - previous ≤ limit := by omega
    rw [hc, spec mask previous hprev, spec (mask >>> previous) (next - previous) hwidth,
      spec mask next h.2, ← rank_add]
    rw [show previous + (next - previous) = next by omega]
  · rfl

structure State where
  length : ℕ
  count : ℕ
  total : ℕ

/-- Sweep any ordering of requests. Consecutive increasing requests use disjoint bit slices. -/
def sweep (mask : ℕ) (lengthOf : ℕ → ℕ) : List ℕ → State → State
  | [], state => state
  | term :: rest, state =>
    let length := lengthOf term
    let count := advance chunk limit mask state.length length state.count
    sweep mask lengthOf rest ⟨length, count, state.total + count⟩

include spec in
theorem sweep_correct (mask : ℕ) (lengthOf : ℕ → ℕ) (terms : List ℕ) (state : State)
    (hc : state.count = chunk mask state.length) :
    let result := sweep chunk limit mask lengthOf terms state
    result.count = chunk mask result.length ∧
      result.total = state.total + (terms.map (fun n => chunk mask (lengthOf n))).sum := by
  induction terms generalizing state with
  | nil => simpa [sweep] using hc
  | cons n terms ih =>
    let length := lengthOf n
    let count := advance chunk limit mask state.length length state.count
    let next : State := ⟨length, count, state.total + count⟩
    have hcount : count = chunk mask length := advance_correct chunk limit spec _ _ _ _ hc
    have hnext : next.count = chunk mask next.length := hcount
    obtain ⟨hr, ht⟩ := ih next hnext
    exact ⟨hr, by
      change (sweep chunk limit mask lengthOf terms next).total =
        state.total + ((chunk mask length) + (terms.map (fun n => chunk mask (lengthOf n))).sum)
      rw [ht]
      change (state.total + count) + _ = _
      rw [hcount, Nat.add_assoc]⟩

/-- Sum the requested ranks, including a full segment repeated `weight` times. -/
def weighted (mask width weight : ℕ) (lengthOf : ℕ → ℕ) (terms : List ℕ) : ℕ :=
  let state := sweep chunk limit mask lengthOf terms.reverse ⟨0, chunk mask 0, 0⟩
  if weight = 0 then state.total
  else state.total + weight * advance chunk limit mask state.length width state.count

include spec in
theorem weighted_correct (mask width weight : ℕ) (lengthOf : ℕ → ℕ) (terms : List ℕ) :
    weighted chunk limit mask width weight lengthOf terms =
      weight * chunk mask width + (terms.map (fun n => chunk mask (lengthOf n))).sum := by
  let init : State := ⟨0, chunk mask 0, 0⟩
  let state := sweep chunk limit mask lengthOf terms.reverse init
  obtain ⟨hr, ht⟩ := sweep_correct chunk limit spec mask lengthOf terms.reverse init rfl
  have counted : state.count = chunk mask state.length := hr
  have total : state.total = (terms.map (fun n => chunk mask (lengthOf n))).sum := by
    simpa only [init, Nat.zero_add, List.map_reverse, List.sum_reverse] using ht
  have full := advance_correct chunk limit spec mask state.length width state.count counted
  change (if weight = 0 then state.total else
      state.total + weight * advance chunk limit mask state.length width state.count) = _
  split_ifs with h
  · simp [h, total]
  · rw [full, total, Nat.add_comm]

end

end W844MiddleSlice4_1.Slices


namespace W844MiddleSlice4_1

section
namespace H2Seg
def periodic (step : ℕ) : ℕ → ℕ
  | 0 => 1
  | depth + 1 =>
    let below := periodic step depth
    Nat.lor below (Nat.shiftLeft below (Nat.mul step (Nat.pow 2 depth)))
theorem testBit_periodic {step : ℕ} (hstep : 0 < step) (depth k : ℕ) :
    (periodic step depth).testBit k =
      decide (k < step * 2 ^ depth ∧ k % step = 0) := by
  induction depth generalizing k with
  | zero =>
    simp only [periodic, pow_zero, Nat.mul_one]
    have hone : (1 : ℕ).testBit k = decide (k = 0) := by
      simpa [eq_comm] using (Nat.testBit_two_pow (n := 0) (m := k))
    rw [hone]
    by_cases h : k < step
    · simp [h, Nat.mod_eq_of_lt h]
    · have hk : k ≠ 0 := by omega
      simp [h, hk]
  | succ depth ih =>
    let span := step * 2 ^ depth
    have hspan : span % step = 0 := by simp [span]
    have hdouble : step * 2 ^ (depth + 1) = span + span := by
      simp only [span, pow_succ, Nat.mul_two, Nat.mul_add]
    have hl : Nat.lor (periodic step depth) (Nat.shiftLeft (periodic step depth)
        (Nat.mul step (Nat.pow 2 depth))) =
        (periodic step depth) ||| ((periodic step depth) <<< (step * 2 ^ depth)) := rfl
    simp only [periodic]
    rw [hl]
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ih, hdouble]
    change
      (decide (k < span ∧ k % step = 0) ||
        (decide (span ≤ k) && decide (k - span < span ∧ (k - span) % step = 0))) =
        decide (k < span + span ∧ k % step = 0)
    by_cases hk : k < span
    · have hk' : ¬span ≤ k := by omega
      have hk'' : k < span + span := by omega
      simp [hk, hk', hk'']
    · have hle : span ≤ k := by omega
      have heq : (k - span) % step = k % step := by
        conv_rhs => rw [← Nat.sub_add_cancel hle]
        simp [Nat.add_mod, hspan]
      have hiff : (k - span < span) ↔ (k < span + span) := by omega
      simp [hk, hle, heq, hiff]
def cpat (p depth len : ℕ) : ℕ := Nat.xor (periodic p depth) (Nat.sub (Nat.pow 2 len) 1)
theorem testBit_cpat {p depth len k : ℕ} (hp : 0 < p) (hlen : len ≤ p * 2 ^ depth)
    (hk : k < len) : (cpat p depth len).testBit k = decide (¬ p ∣ k) := by
  have h : cpat p depth len = periodic p depth ^^^ (2 ^ len - 1) := rfl
  rw [h, Nat.testBit_xor, testBit_periodic hp, Nat.testBit_two_pow_sub_one]
  have hk2 : k < p * 2 ^ depth := lt_of_lt_of_le hk hlen
  by_cases hd : p ∣ k
  · simp [hk, hk2, hd, Nat.mod_eq_zero_of_dvd hd]
  · have : k % p ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
    simp [hk, hk2, hd, this]
theorem dvd_odd_iff {p A j : ℕ} (hp : p % 2 = 1) :
    p ∣ 2 * (A + j) + 1 ↔ p ∣ j + (A + (p + 1) / 2) % p := by
  have hp1 : 0 < p := by omega
  have key : 2 * (j + (A + (p + 1) / 2)) = (2 * (A + j) + 1) + p := by omega
  have hcop : Nat.Coprime p 2 := by
    rw [Nat.coprime_comm, Nat.coprime_two_left]; exact Nat.odd_iff.mpr hp
  have h1 : p ∣ 2 * (A + j) + 1 ↔ p ∣ j + (A + (p + 1) / 2) := by
    constructor
    · intro h
      have : p ∣ 2 * (j + (A + (p + 1) / 2)) := by rw [key]; exact dvd_add h dvd_rfl
      exact hcop.dvd_of_dvd_mul_left this
    · intro h
      have : p ∣ 2 * (j + (A + (p + 1) / 2)) := dvd_mul_of_dvd_right h 2
      rw [key] at this
      exact (Nat.dvd_add_right dvd_rfl).mp (by simpa [add_comm] using this)
  rw [h1, Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.add_mod,
    Nat.add_mod j ((A + (p + 1) / 2) % p), Nat.mod_mod]
def clr (A s p depth S : ℕ) : ℕ :=
  Nat.land s (Nat.shiftRight (cpat p depth (Nat.add S p)) (Nat.mod (Nat.add A (Nat.div (Nat.add p 1) 2)) p))
theorem testBit_clr {A s p depth S j : ℕ} (hp : p % 2 = 1) (hlen : S + p ≤ p * 2 ^ depth)
    (hj : j < S) :
    (clr A s p depth S).testBit j = (s.testBit j && decide (¬ p ∣ 2 * (A + j) + 1)) := by
  have hp1 : 0 < p := by omega
  have hr : (A + (p + 1) / 2) % p < p := Nat.mod_lt _ hp1
  have hc : clr A s p depth S = s &&& (cpat p depth (S + p) >>> ((A + (p + 1) / 2) % p)) := rfl
  rw [hc, Nat.testBit_and, Nat.testBit_shiftRight, testBit_cpat hp1 hlen (by omega)]
  have := (dvd_odd_iff (A := A) (j := j) hp)
  rw [add_comm j] at this
  simp only [this]
def sieveSeg (A S : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | e :: t, s => sieveSeg A S t
      (Nat.land s (Nat.shiftRight e.2 (Nat.mod (Nat.add A (Nat.div (Nat.add e.1 1) 2)) e.1)))
def ValidPat (S : ℕ) (e : ℕ × ℕ) : Prop :=
  e.1 % 2 = 1 ∧ ∃ depth, S + e.1 ≤ e.1 * 2 ^ depth ∧ e.2 = cpat e.1 depth (S + e.1)
theorem testBit_sieveSeg {A S j : ℕ} (hj : j < S) : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    (∀ e ∈ L, ValidPat S e) →
    ((sieveSeg A S L s).testBit j = true ↔
      (s.testBit j = true ∧ ∀ e ∈ L, ¬ e.1 ∣ 2 * (A + j) + 1)) := by
  intro L
  induction L with
  | nil => intro s _; simp [sieveSeg]
  | cons e t ih =>
    intro s hv
    obtain ⟨hodd, depth, hlen, hpat⟩ := hv e (by simp)
    have hstep : Nat.land s (Nat.shiftRight e.2 (Nat.mod (Nat.add A (Nat.div (Nat.add e.1 1) 2)) e.1))
        = clr A s e.1 depth S := by
      rw [hpat]; rfl
    simp only [sieveSeg]
    rw [hstep, ih _ (fun e' he' => hv e' (List.mem_cons_of_mem _ he')),
      testBit_clr hodd hlen hj]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
    tauto
end H2Seg
end

section
open H2Seg
namespace H2Small
def ValidC (N : ℕ) (e : ℕ × ℕ) : Prop :=
  0 < e.1 ∧ ∃ depth, N ≤ e.1 * 2 ^ depth ∧ e.2 = cpat e.1 depth N
def landFold : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | e :: t, s => landFold t (Nat.land s e.2)
theorem testBit_landFold {N k : ℕ} (hk : k < N) : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    (∀ e ∈ L, ValidC N e) →
    ((landFold L s).testBit k = true ↔ (s.testBit k = true ∧ ∀ e ∈ L, ¬ e.1 ∣ k)) := by
  intro L
  induction L with
  | nil => intro s _; simp [landFold]
  | cons e t ih =>
    intro s hv
    obtain ⟨hp, depth, hlen, hpat⟩ := hv e (by simp)
    simp only [landFold]
    rw [ih _ (fun e' he' => hv e' (List.mem_cons_of_mem _ he'))]
    have : (Nat.land s e.2).testBit k = (s.testBit k && (cpat e.1 depth N).testBit k) := by
      rw [hpat]; exact Nat.testBit_and _ _ _
    rw [this, testBit_cpat hp hlen hk]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
    tauto
def ValidM (N : ℕ) (e : ℕ × ℕ) : Prop :=
  0 < e.1 ∧ ∃ depth, N ≤ e.1 * 2 ^ depth ∧ e.2 = periodic e.1 depth
def xorFold : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | e :: t, s => xorFold t (Nat.xor s e.2)
theorem testBit_xorFold {N k : ℕ} (hk : k < N) : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    (∀ e ∈ L, ValidM N e) →
    (xorFold L s).testBit k = (s.testBit k ^^ decide ((L.filter (fun e => e.1 ∣ k)).length % 2 = 1)) := by
  intro L
  induction L with
  | nil => intro s _; simp [xorFold]
  | cons e t ih =>
    intro s hv
    obtain ⟨hp, depth, hlen, hpat⟩ := hv e (by simp)
    simp only [xorFold]
    rw [ih _ (fun e' he' => hv e' (List.mem_cons_of_mem _ he'))]
    have : (Nat.xor s e.2).testBit k = (s.testBit k ^^ (periodic e.1 depth).testBit k) := by
      rw [hpat]; exact Nat.testBit_xor _ _ _
    rw [this, testBit_periodic hp]
    have hk' : k < e.1 * 2 ^ depth := lt_of_lt_of_le hk hlen
    by_cases hd : e.1 ∣ k
    · have hm : k % e.1 = 0 := Nat.mod_eq_zero_of_dvd hd
      simp only [hk', hm, and_self, decide_true, List.filter_cons, hd, List.length_cons]
      cases s.testBit k <;> cases h : decide ((List.filter (fun e => decide (e.1 ∣ k)) t).length % 2 = 1) <;>
        simp_all <;> omega
    · have hm : k % e.1 ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
      simp [hm, List.filter_cons, hd]
end H2Small
end

section
open ArithmeticFunction
namespace H2Mu
theorem mu_eq {n : ℕ} (hn : n ≠ 0) (hsq : Squarefree n) :
    moebius n = (-1) ^ n.primeFactors.card := by
  rw [moebius_apply_of_squarefree hsq,
    ← (cardDistinctFactors_eq_cardFactors_iff_squarefree hn).mpr hsq,
    cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]
theorem card_pf_eq {n y : ℕ} {PL : List ℕ} (hnd : PL.Nodup)
    (hPL : ∀ p, p ∈ PL ↔ p.Prime ∧ p ≤ y) (h1 : 1 ≤ n) (hy : n ≤ y) :
    n.primeFactors.card = (PL.filter (fun p => p ∣ n)).length := by
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext p
  simp only [Nat.mem_primeFactors, List.mem_toFinset, List.mem_filter, hPL, decide_eq_true_eq]
  constructor
  · rintro ⟨hp, hd, _⟩
    exact ⟨⟨hp, le_trans (Nat.le_of_dvd (by omega) hd) hy⟩, hd⟩
  · rintro ⟨⟨hp, _⟩, hd⟩
    exact ⟨hp, hd, by omega⟩
theorem sqfree_iff {n y : ℕ} (h1 : 1 ≤ n) (hy : n ≤ y) :
    Squarefree n ↔ ∀ m, 2 ≤ m → m * m ≤ y → ¬ (m * m) ∣ n := by
  constructor
  · intro hs m hm _ hd
    have := hs m hd
    rw [Nat.isUnit_iff] at this
    omega
  · intro h x hx
    rw [Nat.isUnit_iff]
    by_contra hne
    rcases Nat.lt_or_ge x 2 with hlt | hge
    · interval_cases x
      · simp at hx; omega
      · exact hne rfl
    · exact h x hge (le_trans (Nat.le_of_dvd (by omega) hx) hy) hx
end H2Mu
end

section
namespace H2Enum
noncomputable def enumAcc (d : ℕ) : ℕ → ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ → List ℕ)
    (fun m off acc => Bool.rec (List.cons off acc) acc (Nat.beq m 0))
    (fun d ih m off acc => Bool.rec
      (ih (Nat.mod m (Nat.pow 2 (Nat.pow 2 d))) off
        (ih (Nat.shiftRight m (Nat.pow 2 d)) (Nat.add off (Nat.pow 2 d)) acc)) acc (Nat.beq m 0)) d
theorem beq_rec {α : Type} (m : ℕ) (a b : α) :
    Bool.rec (motive := fun _ => α) a b (Nat.beq m 0) = if m = 0 then b else a := by
  by_cases h : m = 0
  · subst h; rfl
  · have hb : Nat.beq m 0 = false := by
      cases h' : Nat.beq m 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h') h
    rw [hb, if_neg h]
theorem enumAcc_zero (m off : ℕ) (acc : List ℕ) :
    enumAcc 0 m off acc = if m = 0 then acc else off :: acc := beq_rec m _ _
theorem enumAcc_succ (d m off : ℕ) (acc : List ℕ) :
    enumAcc (d + 1) m off acc = if m = 0 then acc else
      enumAcc d (m % 2 ^ 2 ^ d) off (enumAcc d (m >>> 2 ^ d) (off + 2 ^ d) acc) :=
  beq_rec m _ _
theorem enumAcc_spec : ∀ (d m off : ℕ) (acc : List ℕ), m < 2 ^ 2 ^ d →
    ∀ i, i ∈ enumAcc d m off acc ↔ (off ≤ i ∧ m.testBit (i - off) = true) ∨ i ∈ acc := by
  intro d
  induction d with
  | zero =>
    intro m off acc hm i
    have hm1 : m = 0 ∨ m = 1 := by simp at hm; omega
    rw [enumAcc_zero]
    rcases hm1 with rfl | rfl
    · simp
    · simp only [one_ne_zero, if_false, List.mem_cons]
      constructor
      · rintro (h | h)
        · left; subst h; simp
        · right; exact h
      · rintro (⟨h1, h2⟩ | h)
        · left
          rcases Nat.eq_or_lt_of_le h1 with h | h
          · exact h.symm
          · rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h2; omega
        · right; exact h
  | succ d ih =>
    intro m off acc hm i
    rw [enumAcc_succ]
    by_cases h0 : m = 0
    · subst h0; simp
    · rw [if_neg h0]
      have hpow : 2 ^ 2 ^ (d + 1) = 2 ^ 2 ^ d * 2 ^ 2 ^ d := by
        rw [pow_succ, pow_mul, sq]
      have hlo : m % 2 ^ 2 ^ d < 2 ^ 2 ^ d := Nat.mod_lt _ (by positivity)
      have hhi : m >>> 2 ^ d < 2 ^ 2 ^ d := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hm)
      rw [ih _ _ _ hlo, ih _ _ _ hhi]
      rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      constructor
      · rintro (⟨h1, h2⟩ | (⟨h1, h2⟩ | h))
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
          left; exact ⟨h1, h2.2⟩
        · left; refine ⟨by have := Nat.zero_le (2 ^ d); omega, ?_⟩
          have : 2 ^ d + (i - (off + 2 ^ d)) = i - off := by have := Nat.zero_le (2 ^ d); omega
          rw [this] at h2; exact h2
        · right; exact h
      · rintro (⟨h1, h2⟩ | h)
        · by_cases hlt : i - off < 2 ^ d
          · left; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1, hlt, h2⟩
          · right; left
            refine ⟨by omega, ?_⟩
            have : 2 ^ d + (i - (off + 2 ^ d)) = i - off := by have := Nat.zero_le (2 ^ d); omega
            rw [this]; exact h2
        · right; right; exact h
theorem enumAcc_nodup : ∀ (d m off : ℕ) (acc : List ℕ), m < 2 ^ 2 ^ d → acc.Nodup →
    (∀ a ∈ acc, off + 2 ^ d ≤ a) → (enumAcc d m off acc).Nodup ∧
      ∀ a ∈ enumAcc d m off acc, off ≤ a := by
  intro d
  induction d with
  | zero =>
    intro m off acc hm hnd hacc
    rw [enumAcc_zero]
    split_ifs
    · exact ⟨hnd, fun a ha => by have := hacc a ha; omega⟩
    · refine ⟨List.nodup_cons.mpr ⟨fun h => by have := hacc off h; simp at this, hnd⟩, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with h | h
      · omega
      · have := hacc a h; omega
  | succ d ih =>
    intro m off acc hm hnd hacc
    rw [enumAcc_succ]
    split_ifs
    · exact ⟨hnd, fun a ha => le_trans (Nat.le_add_right _ _) (hacc a ha)⟩
    · have hpow : 2 ^ 2 ^ (d + 1) = 2 ^ 2 ^ d * 2 ^ 2 ^ d := by
        rw [pow_succ, pow_mul, sq]
      have hlo : m % 2 ^ 2 ^ d < 2 ^ 2 ^ d := Nat.mod_lt _ (by positivity)
      have hhi : m >>> 2 ^ d < 2 ^ 2 ^ d := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hm)
      have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      obtain ⟨n1, b1⟩ := ih _ (off + 2 ^ d) acc hhi hnd
        (fun a ha => by have := hacc a ha; rw [h2] at this; linarith)
      obtain ⟨n2, b2⟩ := ih _ off _ hlo n1 b1
      exact ⟨n2, fun a ha => b2 a ha⟩
theorem sum_enum {d m off : ℕ} (hm : m < 2 ^ 2 ^ d) {s : Finset ℕ}
    (hs : ∀ i, i ∈ s ↔ off ≤ i ∧ m.testBit (i - off) = true)
    {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ i ∈ s, f i = ((enumAcc d m off []).map f).sum := by
  have hnd := (enumAcc_nodup d m off [] hm List.nodup_nil (by simp)).1
  rw [← List.sum_toFinset f hnd]
  congr 1
  ext i
  rw [List.mem_toFinset, enumAcc_spec d m off [] hm, hs]
  simp
end H2Enum
end

section
open Finset
namespace H2Phi
def Φ (z k : ℕ) : ℕ := ((Icc 1 z).filter (fun n => ∀ m < k, 2 ≤ m → ¬ m ∣ n)).card
end H2Phi
end

section
open Finset ArithmeticFunction
open H2Phi
namespace H2Lmo
def SFP (P : ℕ → Prop) [DecidablePred P] (y : ℕ) : Finset ℕ :=
  (Icc 1 y).filter (fun n => Squarefree n ∧ ∀ q ∈ n.primeFactors, P q)
def Inner (r k y z : ℕ) : ℤ :=
  ∑ n ∈ SFP (fun q => r < q ∧ q < k) y,
    if y < n * r then moebius n * ((Φ (z / (n * r)) r : ℕ) : ℤ) else 0
end H2Lmo
end

section
open Finset
open H2Seg H2Small H2Mu H2Enum
namespace H2Masks
noncomputable def lmap (f : ℕ → ℕ × ℕ) (l : List ℕ) : List (ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ)) [] (fun a _ ih => f a :: ih) l
theorem lmap_eq (f : ℕ → ℕ × ℕ) (l : List ℕ) : lmap f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [lmap] at ih ⊢; rw [List.map_cons, ← ih]
def depthC (N m : ℕ) : ℕ := Nat.add (Nat.log2 (Nat.div N m)) 1
def cEntry (N m : ℕ) : ℕ × ℕ := (m, cpat m (depthC N m) N)
def mEntry (N m : ℕ) : ℕ × ℕ := (m, periodic m (depthC N m))
theorem depthC_spec {N m : ℕ} (hm : 0 < m) : N ≤ m * 2 ^ depthC N m := by
  have h1 := @Nat.lt_log2_self (N / m)
  have h2 := Nat.lt_mul_div_succ N hm
  show N ≤ m * 2 ^ (Nat.log2 (N / m) + 1)
  calc N ≤ m * (N / m + 1) := h2.le
    _ ≤ m * 2 ^ (Nat.log2 (N / m) + 1) := Nat.mul_le_mul_left m h1
theorem cEntry_valid {N m : ℕ} (hm : 0 < m) : ValidC N (cEntry N m) :=
  ⟨hm, depthC N m, depthC_spec hm, rfl⟩
theorem mEntry_valid {N m : ℕ} (hm : 0 < m) : ValidM N (mEntry N m) :=
  ⟨hm, depthC N m, depthC_spec hm, rfl⟩
noncomputable def sqPats (N s : ℕ) : List (ℕ × ℕ) :=
  Nat.rec (motive := fun _ => List (ℕ × ℕ)) []
    (fun k ih => cEntry N (Nat.mul (Nat.add k 2) (Nat.add k 2)) :: ih) s
theorem mem_sqPats {N s : ℕ} {e : ℕ × ℕ} :
    e ∈ sqPats N s ↔ ∃ m, 2 ≤ m ∧ m < s + 2 ∧ e = cEntry N (m * m) := by
  induction s with
  | zero =>
    show e ∈ ([] : List (ℕ × ℕ)) ↔ _
    simp only [List.not_mem_nil, false_iff]; rintro ⟨m, h1, h2, _⟩; omega
  | succ s ih =>
    show e ∈ cEntry N ((s + 2) * (s + 2)) :: sqPats N s ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (h | ⟨m, h1, h2, h3⟩)
      · exact ⟨s + 2, by omega, by omega, h⟩
      · exact ⟨m, h1, by omega, h3⟩
    · rintro ⟨m, h1, h2, h3⟩
      rcases (show m = s + 2 ∨ m < s + 2 by omega) with h | h
      · left; rw [h3, h]
      · right; exact ⟨m, h1, h, h3⟩
noncomputable def sqMask (N s : ℕ) : ℕ := landFold (sqPats N s) (Nat.sub (Nat.pow 2 N) 2)
theorem testBit_sqMask {N s n : ℕ} (hn : n < N) (hs : ∀ m, m * m < N → m < s + 2) :
    (sqMask N s).testBit n = true ↔ (1 ≤ n ∧ Squarefree n) := by
  unfold sqMask
  rw [testBit_landFold hn _ _ (fun e he => by
    obtain ⟨m, h1, _, rfl⟩ := mem_sqPats.mp he
    exact cEntry_valid (by nlinarith))]
  have hb : (Nat.sub (Nat.pow 2 N) 2).testBit n = decide (1 ≤ n) := by
    show (2 ^ N - 2).testBit n = _
    have hN : 1 ≤ N := by omega
    have : 2 ^ N - 2 = 2 * (2 ^ (N - 1) - 1) := by
      have : 2 ^ N = 2 * 2 ^ (N - 1) := by
        rw [← pow_succ']; congr 1; omega
      have hp : 1 ≤ 2 ^ (N - 1) := Nat.one_le_two_pow
      omega
    rw [this]
    rcases n with _ | n
    · simp [Nat.testBit_zero]
    · rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by norm_num),
        Nat.testBit_two_pow_sub_one]
      simp; omega
  rw [hb, decide_eq_true_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, (sqfree_iff (y := N - 1) h1 (by omega)).mpr fun m hm hmy hd => ?_⟩
    have := hs m (by omega)
    exact h2 _ (mem_sqPats.mpr ⟨m, hm, this, rfl⟩) hd
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun e he hd => ?_⟩
    obtain ⟨m, hm1, _, rfl⟩ := mem_sqPats.mp he
    have := (sqfree_iff (y := N - 1) h1 (by omega)).mp h2 m hm1
    exact this (le_trans (Nat.le_of_dvd (by omega) hd) (by omega)) hd
noncomputable def parMask (N : ℕ) (PL : List ℕ) : ℕ := xorFold (lmap (mEntry N) PL) 0
theorem testBit_parMask {N n : ℕ} {PL : List ℕ} (hn : n < N) (hpos : ∀ p ∈ PL, 0 < p) :
    (parMask N PL).testBit n = decide ((PL.filter (fun p => p ∣ n)).length % 2 = 1) := by
  unfold parMask
  rw [testBit_xorFold hn _ _ (fun e he => by
    rw [lmap_eq] at he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact mEntry_valid (hpos p hp)), Nat.zero_testBit, Bool.false_xor, lmap_eq]
  congr 3
  rw [List.filter_map, List.length_map]
  rfl
noncomputable def negMask (y s : ℕ) (PL : List ℕ) : ℕ :=
  Nat.land (sqMask (Nat.add y 1) s) (parMask (Nat.add y 1) PL)
noncomputable def posMask (y s : ℕ) (PL : List ℕ) : ℕ :=
  Nat.xor (sqMask (Nat.add y 1) s) (negMask y s PL)
structure PrimeList (y : ℕ) (PL : List ℕ) : Prop where
  nodup : PL.Nodup
  mem : ∀ p, p ∈ PL ↔ p.Prime ∧ p ≤ y
theorem mu_of_bits {y n : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (h1 : 1 ≤ n) (hy : n ≤ y)
    (hsq : Squarefree n) :
    ArithmeticFunction.moebius n =
      if (PL.filter (fun p => p ∣ n)).length % 2 = 1 then -1 else 1 := by
  rw [mu_eq (by omega) hsq, card_pf_eq hPL.nodup hPL.mem h1 hy]
  split_ifs with h
  · rw [← Nat.odd_iff] at h; exact h.neg_one_pow
  · have h' : (PL.filter (fun p => p ∣ n)).length % 2 = 0 := by omega
    rw [← Nat.even_iff] at h'; exact h'.neg_one_pow
theorem testBit_negMask {y s n : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hn : n ≤ y) :
    (negMask y s PL).testBit n = true ↔
      (1 ≤ n ∧ Squarefree n ∧ ArithmeticFunction.moebius n = -1) := by
  have hpos : ∀ p ∈ PL, 0 < p := fun p hp => ((hPL.mem p).mp hp).1.pos
  unfold negMask
  show (sqMask (y + 1) s &&& parMask (y + 1) PL).testBit n = true ↔ _
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_sqMask (by omega) hs,
    testBit_parMask (by omega) hpos, decide_eq_true_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, by rw [mu_of_bits hPL h1 hn h2, if_pos h3]⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    rw [mu_of_bits hPL h1 hn h2] at h3
    by_contra hc; rw [if_neg hc] at h3; norm_num at h3
theorem testBit_posMask {y s n : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hn : n ≤ y) :
    (posMask y s PL).testBit n = true ↔
      (1 ≤ n ∧ Squarefree n ∧ ArithmeticFunction.moebius n = 1) := by
  have hpos : ∀ p ∈ PL, 0 < p := fun p hp => ((hPL.mem p).mp hp).1.pos
  unfold posMask negMask
  show (sqMask (y + 1) s ^^^ (sqMask (y + 1) s &&& parMask (y + 1) PL)).testBit n = true ↔ _
  rw [Nat.testBit_xor, Nat.testBit_and, testBit_parMask (by omega) hpos]
  have hsq := testBit_sqMask (N := y + 1) (s := s) (n := n) (by omega) hs
  cases hb : (sqMask (y + 1) s).testBit n
  · simp only [Bool.false_and, Bool.xor_false, Bool.false_eq_true, false_iff]
    rw [hb] at hsq
    rintro ⟨h1, h2, _⟩; exact absurd (hsq.mpr ⟨h1, h2⟩) (by simp)
  · rw [hb] at hsq
    obtain ⟨h1, h2⟩ := hsq.mp rfl
    rw [mu_of_bits hPL h1 hn h2]
    by_cases hc : (PL.filter (fun p => p ∣ n)).length % 2 = 1
    · simp [hc]
    · simp [hc, h1, h2]
theorem landFold_le : ∀ (L : List (ℕ × ℕ)) (s : ℕ), landFold L s ≤ s := by
  intro L
  induction L with
  | nil => intro s; exact le_rfl
  | cons e t ih => intro s; exact le_trans (ih _) Nat.and_le_left
theorem sqMask_lt (N s : ℕ) : sqMask N s < 2 ^ N := by
  unfold sqMask
  have := landFold_le (sqPats N s) (Nat.sub (Nat.pow 2 N) 2)
  have h2 : Nat.sub (Nat.pow 2 N) 2 < 2 ^ N := by
    show 2 ^ N - 2 < 2 ^ N
    have : 0 < 2 ^ N := by positivity
    omega
  omega
theorem negMask_lt (y s : ℕ) (PL : List ℕ) : negMask y s PL < 2 ^ (y + 1) :=
  lt_of_le_of_lt Nat.and_le_left (sqMask_lt _ _)
theorem posMask_lt (y s : ℕ) (PL : List ℕ) : posMask y s PL < 2 ^ (y + 1) :=
  Nat.xor_lt_two_pow (sqMask_lt _ _) (negMask_lt y s PL)
theorem mask_bit_le {m N n : ℕ} (hm : m < 2 ^ N) (h : m.testBit n = true) : n < N := by
  by_contra hc
  rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
  exact Bool.false_ne_true h
noncomputable def roughMask (N : ℕ) (L : List ℕ) : ℕ :=
  landFold (lmap (cEntry N) L) (Nat.sub (Nat.pow 2 N) 1)
theorem testBit_roughMask {N n : ℕ} {L : List ℕ} (hn : n < N) (hpos : ∀ p ∈ L, 0 < p) :
    (roughMask N L).testBit n = true ↔ ∀ p ∈ L, ¬ p ∣ n := by
  unfold roughMask
  rw [testBit_landFold hn _ _ (fun e he => by
    rw [lmap_eq] at he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact cEntry_valid (hpos p hp))]
  rw [show Nat.sub (Nat.pow 2 N) 1 = 2 ^ N - 1 from rfl, Nat.testBit_two_pow_sub_one, lmap_eq]
  simp [hn, cEntry]
theorem roughMask_lt (N : ℕ) (L : List ℕ) : roughMask N L < 2 ^ N := by
  unfold roughMask
  have := landFold_le (lmap (cEntry N) L) (Nat.sub (Nat.pow 2 N) 1)
  have h2 : Nat.sub (Nat.pow 2 N) 1 < 2 ^ N := by
    show 2 ^ N - 1 < 2 ^ N
    have : 0 < 2 ^ N := by positivity
    omega
  omega
theorem sum_modEq {M : ℤ} (t : Finset ℕ) (f g : ℕ → ℤ) (h : ∀ i ∈ t, f i ≡ g i [ZMOD M]) :
    ∑ i ∈ t, f i ≡ ∑ i ∈ t, g i [ZMOD M] := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a t)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))
noncomputable def leafMask (sgn rough : ℕ) (r y : ℕ) : ℕ :=
  Nat.shiftRight (Nat.land sgn rough) (Nat.add (Nat.div y r) 1)
theorem inner_eq {y s d r x M : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hd : y + 1 ≤ 2 ^ d) (hr : r.Prime) (hry : r ≤ y)
    (F : ℕ → ℕ) (hF : ∀ n, y / r < n → n ≤ y → (F n : ℤ) ≡ (H2Phi.Φ (x / (n * r)) r : ℤ) [ZMOD M]) :
    H2Lmo.Inner r (y + 1) y x ≡
      ((enumAcc d (leafMask (posMask y s PL) (roughMask (y + 1) (PL.filter (· ≤ r))) r y)
          (y / r + 1) []).map (fun n => (F n : ℤ))).sum -
      ((enumAcc d (leafMask (negMask y s PL) (roughMask (y + 1) (PL.filter (· ≤ r))) r y)
          (y / r + 1) []).map (fun n => (F n : ℤ))).sum [ZMOD M] := by
  set R := roughMask (y + 1) (PL.filter (· ≤ r)) with hR
  have hpos : ∀ p ∈ PL.filter (· ≤ r), 0 < p := fun p hp =>
    ((hPL.mem p).mp (List.mem_filter.mp hp).1).1.pos
  have hRbit : ∀ n, 1 ≤ n → n ≤ y → (R.testBit n = true ↔ ∀ q ∈ n.primeFactors, r < q) := by
    intro n h1 hn
    rw [hR, testBit_roughMask (by generalize y / r = Q at *; omega) hpos]
    constructor
    · intro h q hq
      by_contra hc
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hqy : q ≤ y := le_trans (Nat.le_of_dvd (by generalize y / r = Q at *; omega) hqd) hn
      exact h q (List.mem_filter.mpr ⟨(hPL.mem q).mpr ⟨hqp, hqy⟩, by simp; omega⟩) hqd
    · intro h p hp hpd
      obtain ⟨hpl, hpr⟩ := List.mem_filter.mp hp
      have hpp := ((hPL.mem p).mp hpl).1
      have := h p (Nat.mem_primeFactors.mpr ⟨hpp, hpd, by generalize y / r = Q at *; omega⟩)
      simp at hpr; omega
  have hlt : ∀ sg, sg < 2 ^ (y + 1) → leafMask sg R r y < 2 ^ 2 ^ d := by
    intro sg hsg
    unfold leafMask
    show (sg &&& R) >>> (y / r + 1) < _
    rw [Nat.shiftRight_eq_div_pow]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt Nat.and_le_left
      (lt_of_lt_of_le hsg (Nat.pow_le_pow_right (by norm_num) hd)))
  have hbit : ∀ sg n, y / r + 1 ≤ n → ((leafMask sg R r y).testBit (n - (y / r + 1)) =
      (sg.testBit n && R.testBit n)) := by
    intro sg n hn
    unfold leafMask
    show ((sg &&& R) >>> (y / r + 1)).testBit _ = _
    rw [Nat.testBit_shiftRight, Nat.testBit_and, show y / r + 1 + (n - (y / r + 1)) = n by generalize y / r = Q at *; omega]
  have hmem : ∀ n, n ∈ (H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter (fun n => y < n * r) ↔
      (y / r + 1 ≤ n ∧ n ≤ y ∧ Squarefree n ∧ ∀ q ∈ n.primeFactors, r < q) := by
    intro n
    simp only [H2Lmo.SFP, mem_filter, mem_Icc]
    have hdiv : y < n * r ↔ y / r + 1 ≤ n := by
      rw [Nat.add_one_le_iff, Nat.div_lt_iff_lt_mul hr.pos]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
      exact ⟨hdiv.mp h5, h2, h3, fun q hq => (h4 q hq).1⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨⟨by generalize y / r = Q at *; omega, h2⟩, h3, fun q hq => ⟨h4 q hq, ?_⟩⟩, hdiv.mpr h1⟩
      have := Nat.le_of_dvd (by generalize y / r = Q at *; omega) (Nat.dvd_of_mem_primeFactors hq); omega
  unfold H2Lmo.Inner
  rw [← sum_filter]
  have hsplit : ∀ n ∈ (H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter (fun n => y < n * r),
      ArithmeticFunction.moebius n * ((H2Phi.Φ (x / (n * r)) r : ℕ) : ℤ) =
        (if ArithmeticFunction.moebius n = 1 then ((H2Phi.Φ (x / (n * r)) r : ℕ) : ℤ) else 0) -
        (if ArithmeticFunction.moebius n = -1 then ((H2Phi.Φ (x / (n * r)) r : ℕ) : ℤ) else 0) := by
    intro n hn
    have hsq := ((hmem n).mp hn).2.2.1
    have hmu : ArithmeticFunction.moebius n = 1 ∨ ArithmeticFunction.moebius n = -1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      exact neg_one_pow_eq_or ℤ _
    rcases hmu with h | h <;> simp [h]
  rw [sum_congr rfl hsplit, sum_sub_distrib, ← sum_filter, ← sum_filter]
  refine Int.ModEq.sub ?_ ?_
  · rw [← sum_enum (hlt _ (posMask_lt y s PL)) (s := ((H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter
      (fun n => y < n * r)).filter (fun n => ArithmeticFunction.moebius n = 1))]
    · exact Int.ModEq.symm (sum_modEq _ _ _ (fun n hn => by
          obtain ⟨h1, h2, _, _⟩ := (hmem n).mp (mem_filter.mp hn).1
          exact hF n (by generalize y / r = Q at *; omega) h2))
    · intro n
      rw [mem_filter, hmem]
      constructor
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
        refine ⟨h1, ?_⟩
        rw [hbit _ n h1, Bool.and_eq_true, testBit_posMask hPL hs h2, hRbit n (by generalize y / r = Q at *; omega) h2]
        exact ⟨⟨by generalize y / r = Q at *; omega, h3, h5⟩, h4⟩
      · rintro ⟨h1, h2⟩
        rw [hbit _ n h1, Bool.and_eq_true] at h2
        have hny := mask_bit_le (posMask_lt y s PL) h2.1
        rw [testBit_posMask hPL hs (by generalize y / r = Q at *; omega), hRbit n (by generalize y / r = Q at *; omega) (by generalize y / r = Q at *; omega)] at h2
        exact ⟨⟨h1, by generalize y / r = Q at *; omega, h2.1.2.1, h2.2⟩, h2.1.2.2⟩
  · rw [← sum_enum (hlt _ (negMask_lt y s PL)) (s := ((H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter
      (fun n => y < n * r)).filter (fun n => ArithmeticFunction.moebius n = -1))]
    · exact Int.ModEq.symm (sum_modEq _ _ _ (fun n hn => by
          obtain ⟨h1, h2, _, _⟩ := (hmem n).mp (mem_filter.mp hn).1
          exact hF n (by generalize y / r = Q at *; omega) h2))
    · intro n
      rw [mem_filter, hmem]
      constructor
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
        refine ⟨h1, ?_⟩
        rw [hbit _ n h1, Bool.and_eq_true, testBit_negMask hPL hs h2, hRbit n (by generalize y / r = Q at *; omega) h2]
        exact ⟨⟨by generalize y / r = Q at *; omega, h3, h5⟩, h4⟩
      · rintro ⟨h1, h2⟩
        rw [hbit _ n h1, Bool.and_eq_true] at h2
        have hny := mask_bit_le (negMask_lt y s PL) h2.1
        rw [testBit_negMask hPL hs (by generalize y / r = Q at *; omega), hRbit n (by generalize y / r = Q at *; omega) (by generalize y / r = Q at *; omega)] at h2
        exact ⟨⟨h1, by generalize y / r = Q at *; omega, h2.1.2.1, h2.2⟩, h2.1.2.2⟩
end H2Masks
end

section
open Finset
namespace H2Pop
def cntBits (s N : ℕ) : ℕ := ((range N).filter (fun i => s.testBit i)).card
theorem bitIndices_length_eq {t N : ℕ} (hN : t < 2 ^ N) :
    t.bitIndices.length = cntBits t N := by
  unfold cntBits
  rw [← List.toFinset_card_of_nodup Nat.bitIndices_nodup]
  congr 1
  ext i
  simp only [List.mem_toFinset, Nat.mem_bitIndices, mem_filter, mem_range]
  constructor
  · intro h
    refine ⟨?_, h⟩
    by_contra hc
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hN
      (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
    exact Bool.false_ne_true h
  · exact fun h => h.2
theorem modEq_count {g M t N : ℕ} (hg : 2 ^ g ≡ 1 [MOD M])
    (hbits : ∀ i, t.testBit i = true → g ∣ i) (hN : t < 2 ^ N) :
    t ≡ cntBits t N [MOD M] := by
  rw [← bitIndices_length_eq hN]
  conv_lhs => rw [← Nat.sum_map_two_pow_bitIndices t]
  have hall : ∀ i ∈ t.bitIndices, g ∣ i := fun i hi => hbits i (Nat.mem_bitIndices.mp hi)
  generalize t.bitIndices = L at hall ⊢
  induction L with
  | nil => simp; rfl
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    obtain ⟨c, hc⟩ := hall a (by simp)
    have h1 : 2 ^ a ≡ 1 [MOD M] := by
      rw [hc, pow_mul]
      simpa using hg.pow c
    have h2 := ih (fun i hi => hall i (List.mem_cons_of_mem _ hi))
    rw [add_comm L.length 1]
    exact h1.add h2
def classPart (s g W r : ℕ) : ℕ :=
  Nat.shiftRight (Nat.land s (Nat.shiftLeft (H2Seg.periodic g W) r)) r
theorem testBit_classPart {s g W r i : ℕ} (hg : 0 < g) :
    (classPart s g W r).testBit i =
      (s.testBit (i + r) && decide (i < g * 2 ^ W ∧ i % g = 0)) := by
  have h : classPart s g W r = (s &&& (H2Seg.periodic g W <<< r)) >>> r := rfl
  rw [h, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftLeft,
    H2Seg.testBit_periodic hg]
  simp [show r ≤ i + r by omega]
  rw [add_comm r i]
theorem cnt_classPart {s g W r : ℕ} (hg : 0 < g) (hr : r < g) :
    cntBits (classPart s g W r) (g * 2 ^ W) =
      ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g = r)).card := by
  unfold cntBits
  apply card_bij (fun i _ => i + r)
  · intro i hi
    simp only [mem_filter, mem_range, testBit_classPart hg, Bool.and_eq_true,
      decide_eq_true_eq] at hi ⊢
    obtain ⟨_, h1, h2, h3⟩ := hi
    have hdiv : g ∣ g * 2 ^ W := dvd_mul_right _ _
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h3
    obtain ⟨d, hd⟩ := hdiv
    refine ⟨?_, h1, ?_⟩
    · have : c < d := by
        by_contra hcd
        have : g * d ≤ g * c := Nat.mul_le_mul_left g (by omega)
        omega
      have : g * c + g ≤ g * d := by nlinarith
      omega
    · rw [hc, Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  · intro a _ b _ h; omega
  · intro k hk
    simp only [mem_filter, mem_range] at hk
    obtain ⟨h1, h2, h3⟩ := hk
    have hkr : r ≤ k := by
      have := Nat.mod_le k g; omega
    refine ⟨k - r, ?_, by omega⟩
    simp only [mem_filter, mem_range, testBit_classPart hg, Bool.and_eq_true,
      decide_eq_true_eq, Nat.sub_add_cancel hkr]
    refine ⟨by omega, h2, by omega, ?_⟩
    have := Nat.div_add_mod k g
    have : k - r = g * (k / g) := by omega
    rw [this, Nat.mul_mod_right]
def classSum (s g W : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => Nat.add (classSum s g W r) (classPart s g W r)
theorem classSum_modEq {s g W M : ℕ} (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    ∀ n, n ≤ g → classSum s g W n ≡
      ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g < n)).card [MOD M] := by
  intro n
  induction n with
  | zero => intro _; simp [classSum]; rfl
  | succ n ih =>
    intro hn
    have hbits : ∀ i, (classPart s g W n).testBit i = true → g ∣ i := by
      intro i hi
      rw [testBit_classPart hg] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      exact Nat.dvd_of_mod_eq_zero hi.2.2
    have hlt : classPart s g W n < 2 ^ (g * 2 ^ W) := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      rw [testBit_classPart hg]
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      right; omega
    have hpart := (modEq_count hgM hbits hlt)
    rw [cnt_classPart hg (by omega)] at hpart
    have hsplit : ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g < n + 1)).card =
        ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g < n)).card +
        ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g = n)).card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext k; simp only [mem_filter, mem_union]
        by_cases hb : s.testBit k = true <;> simp [hb] <;> omega
      · rw [disjoint_filter]; intro k _ h1 h2; omega
    rw [hsplit]
    exact (ih (by omega)).add hpart
theorem classSum_count {s g W M : ℕ} (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    classSum s g W g ≡ cntBits s (g * 2 ^ W) [MOD M] := by
  have := classSum_modEq (s := s) (W := W) hg hgM g le_rfl
  unfold cntBits
  convert this using 2
  ext k; simp only [mem_filter]
  constructor
  · intro h; exact ⟨h.1, h.2, Nat.mod_lt _ hg⟩
  · intro h; exact ⟨h.1, h.2.1⟩
end H2Pop
end

section
open Finset
open H2Phi H2Seg H2Pop
namespace H2Count
def Surv (k n : ℕ) : Prop := ∀ m < k, 2 ≤ m → ¬ m ∣ n
instance (k n : ℕ) : Decidable (Surv k n) := by unfold Surv; infer_instance
def Complete (k : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  (∀ e ∈ L, 3 ≤ e.1 ∧ e.1 < k) ∧ (∀ p, p.Prime → 3 ≤ p → p < k → ∃ e ∈ L, e.1 = p)
theorem surv_iff {k n : ℕ} {L : List (ℕ × ℕ)} (hk : 3 ≤ k) (hn : n % 2 = 1)
    (hL : Complete k L) : (∀ e ∈ L, ¬ e.1 ∣ n) ↔ Surv k n := by
  constructor
  · intro h m hm h2 hdvd
    have hm1 : m ≠ 1 := by omega
    have hq := Nat.minFac_prime hm1
    have hqm := Nat.minFac_le (show 0 < m by omega)
    have hqn : m.minFac ∣ n := (Nat.minFac_dvd m).trans hdvd
    by_cases h2q : m.minFac = 2
    · rw [h2q] at hqn; omega
    · have h3 : 3 ≤ m.minFac := by have := hq.two_le; omega
      obtain ⟨e, he, hep⟩ := hL.2 _ hq h3 (by omega)
      exact h e he (hep ▸ hqn)
  · intro h e he hdvd
    exact h e.1 (hL.1 e he).2 (by have := (hL.1 e he).1; omega) hdvd
theorem phi_odd {z k : ℕ} (hk : 3 ≤ k) :
    Φ z k = ((range ((z + 1) / 2)).filter (fun i => Surv k (2 * i + 1))).card := by
  unfold Φ
  symm
  apply card_bij (fun i _ => 2 * i + 1)
  · intro i hi
    simp only [mem_filter, mem_range, mem_Icc] at hi ⊢
    exact ⟨⟨by omega, by omega⟩, hi.2⟩
  · intro a _ b _ h; omega
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn
    obtain ⟨⟨h1, h2⟩, h3⟩ := hn
    have hodd : n % 2 = 1 := by
      by_contra hc
      exact h3 2 (by omega) le_rfl (Nat.dvd_of_mod_eq_zero (by omega))
    refine ⟨n / 2, ?_, by omega⟩
    simp only [mem_filter, mem_range]
    refine ⟨by omega, ?_⟩
    have : 2 * (n / 2) + 1 = n := by omega
    rw [this]; exact h3
end H2Count
end

section
open Finset
open H2Phi H2Seg H2Pop H2Count
namespace H2Demo
def depthOf (S p : ℕ) : ℕ := Nat.add (Nat.log2 (Nat.div (Nat.add S p) p)) 1
def oddPats (S k : ℕ) : List (ℕ × ℕ) :=
  ((List.range k).filter (fun m => Nat.ble 3 m && Nat.beq (Nat.mod m 2) 1)).map
    (fun p => (p, cpat p (depthOf S p) (Nat.add S p)))
theorem mem_oddPats {S k : ℕ} {e : ℕ × ℕ} (he : e ∈ oddPats S k) :
    ∃ p, p < k ∧ 3 ≤ p ∧ p % 2 = 1 ∧ e = (p, cpat p (depthOf S p) (Nat.add S p)) := by
  unfold oddPats at he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  obtain ⟨hpk, hb⟩ := List.mem_filter.mp hp
  rw [Bool.and_eq_true] at hb
  exact ⟨p, List.mem_range.mp hpk, Nat.le_of_ble_eq_true hb.1, Nat.eq_of_beq_eq_true hb.2, rfl⟩
theorem oddPats_valid (S k : ℕ) : ∀ e ∈ oddPats S k, ValidPat S e := by
  intro e he
  obtain ⟨p, _, h3, hodd, rfl⟩ := mem_oddPats he
  refine ⟨hodd, depthOf S p, ?_, rfl⟩
  have hp : 0 < p := by omega
  have h1 := @Nat.lt_log2_self ((S + p) / p)
  have h2 := Nat.lt_mul_div_succ (S + p) hp
  show S + p ≤ p * 2 ^ (Nat.log2 ((S + p) / p) + 1)
  calc S + p ≤ p * ((S + p) / p + 1) := h2.le
    _ ≤ p * 2 ^ (Nat.log2 ((S + p) / p) + 1) := Nat.mul_le_mul_left p h1
theorem oddPats_complete {S k : ℕ} : Complete k (oddPats S k) := by
  constructor
  · intro e he
    obtain ⟨p, hk, h3, _, rfl⟩ := mem_oddPats he
    exact ⟨h3, hk⟩
  · intro p hp h3 hk
    refine ⟨(p, cpat p (depthOf S p) (Nat.add S p)), ?_, rfl⟩
    unfold oddPats
    apply List.mem_map.mpr
    refine ⟨p, List.mem_filter.mpr ⟨List.mem_range.mpr hk, ?_⟩, rfl⟩
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    rw [Bool.and_eq_true]
    exact ⟨Nat.ble_eq.mpr h3, Nat.beq_eq.mpr hodd⟩
end H2Demo
end

section
namespace H2Bits
noncomputable def bitsDesc (fuel : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun _ ih b => Bool.rec (Nat.log2 b :: ih (Nat.sub b (Nat.pow 2 (Nat.log2 b)))) []
      (Nat.beq b 0)) fuel
private theorem split_top {b : ℕ} (hb : b ≠ 0) :
    b = 2 ^ b.log2 + (b - 2 ^ b.log2) ∧ b - 2 ^ b.log2 < 2 ^ b.log2 := by
  have h1 := Nat.log2_self_le hb
  have h2 := @Nat.lt_log2_self b
  rw [pow_succ] at h2
  omega
theorem bitsDesc_spec : ∀ (fuel b : ℕ), b < 2 ^ fuel →
    (∀ i, i ∈ bitsDesc fuel b ↔ b.testBit i = true) ∧
    (bitsDesc fuel b).Pairwise (· > ·) ∧ (∀ i ∈ bitsDesc fuel b, i < fuel) := by
  intro fuel
  induction fuel with
  | zero =>
    intro b hb
    have : b = 0 := by simpa using hb
    subst this
    simp [bitsDesc]
  | succ fuel ih =>
    intro b hb
    by_cases h0 : b = 0
    · subst h0
      simp [bitsDesc]
    · have hbeq : Nat.beq b 0 = false := by
        cases h : Nat.beq b 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) h0
      have hdef : bitsDesc (fuel + 1) b = b.log2 :: bitsDesc fuel (b - 2 ^ b.log2) := by
        simp only [bitsDesc, hbeq]; rfl
      obtain ⟨hsplit, hrest⟩ := split_top h0
      have hk : b.log2 < fuel + 1 := (Nat.log2_lt h0).mpr hb
      have hrest' : b - 2 ^ b.log2 < 2 ^ fuel :=
        lt_of_lt_of_le hrest (Nat.pow_le_pow_right (by norm_num) (by omega))
      obtain ⟨hm, hp, hlt⟩ := ih _ hrest'
      rw [hdef]
      set k := b.log2
      set r := b - 2 ^ k
      have hbits : ∀ i, b.testBit i = (if i = k then true else if i < k then r.testBit i else false) := by
        intro i
        rw [hsplit]
        split_ifs with h1 h2
        · subst h1
          rw [Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hrest]; rfl
        · exact Nat.testBit_two_pow_add_gt h2 r
        · have : k < i := by omega
          apply Nat.testBit_eq_false_of_lt
          calc 2 ^ k + r < 2 ^ k + 2 ^ k := by omega
            _ = 2 ^ (k + 1) := by ring
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) this
      have hr_lt : ∀ i, r.testBit i = true → i < k := by
        intro i hi
        by_contra hc
        rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hrest
          (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hi
        exact Bool.false_ne_true hi
      refine ⟨?_, ?_, ?_⟩
      · intro i
        rw [List.mem_cons, hm, hbits]
        constructor
        · rintro (h | h)
          · simp [h]
          · have := hr_lt i h
            simp [show i ≠ k by omega, this, h]
        · intro h
          split_ifs at h with h1 h2
          · exact Or.inl h1
          · exact Or.inr h
      · rw [List.pairwise_cons]
        exact ⟨fun i hi => hr_lt i ((hm i).mp hi), hp⟩
      · intro i hi
        rcases List.mem_cons.mp hi with h | h
        · omega
        · have := hlt i h; omega
end H2Bits
end

section
open Finset
open H2Phi H2Seg H2Pop H2Count H2Demo H2Bits
namespace H2Glue
noncomputable def lsum (f : ℕ → ℕ) (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => Nat.add (f a) ih) l
theorem lsum_eq (f : ℕ → ℕ) (l : List ℕ) : lsum f l = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [lsum] at ih ⊢; rw [List.map_cons, List.sum_cons, ← ih]; rfl
def oddTab (S k : ℕ) : ℕ := sieveSeg 0 S (oddPats S k) (Nat.sub (Nat.pow 2 S) 1)
theorem surv_prime {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (hn : n < k ^ 2) :
    Surv k n ↔ n.Prime := by
  constructor
  · intro h
    have hn1 : n ≠ 1 := by omega
    have hmf := Nat.minFac_prime hn1
    have hge : k ≤ n.minFac := by
      by_contra hlt
      exact h n.minFac (by omega) hmf.two_le (Nat.minFac_dvd n)
    by_contra hnp
    have := Nat.minFac_sq_le_self (by omega) hnp
    have : k ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hge 2
    omega
  · intro hp m hm h2 hd
    rcases (Nat.dvd_prime hp).mp hd with c | c <;> omega
noncomputable def primesIn (S k a b : ℕ) : List ℕ :=
  (bitsDesc (Nat.sub (Nat.div b 2) (Nat.div a 2))
      (Nat.mod (Nat.shiftRight (oddTab S k) (Nat.div a 2))
        (Nat.pow 2 (Nat.sub (Nat.div b 2) (Nat.div a 2))))).map
    (fun j => Nat.add (Nat.mul 2 (Nat.add (Nat.div a 2) j)) 1)
theorem mem_primesIn {S k a b : ℕ} (hk : 3 ≤ k) (hka : k ≤ a) (hb : b ≤ k ^ 2)
    (hS : b / 2 ≤ S) (p : ℕ) :
    p ∈ primesIn S k a b ↔ p.Prime ∧ a ≤ p ∧ p < b := by
  set lo := a / 2 with hlo
  set len := b / 2 - a / 2 with hlen
  have hlt : (oddTab S k >>> lo) % 2 ^ len < 2 ^ len := Nat.mod_lt _ (by positivity)
  obtain ⟨hm, _, _⟩ := bitsDesc_spec len _ hlt
  unfold primesIn
  show p ∈ (bitsDesc len ((oddTab S k >>> lo) % 2 ^ len)).map (fun j => 2 * (lo + j) + 1) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [hm, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight] at hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
    obtain ⟨hjl, hbit⟩ := hj
    have hjS : lo + j < S := by omega
    unfold oddTab at hbit
    rw [show Nat.sub (Nat.pow 2 S) 1 = 2 ^ S - 1 from rfl,
      testBit_sieveSeg hjS _ _ (oddPats_valid S k), Nat.testBit_two_pow_sub_one] at hbit
    rw [zero_add] at hbit
    have hsurv := (surv_iff hk (by omega) oddPats_complete).mp hbit.2
    have h1 : a ≤ 2 * (lo + j) + 1 := by omega
    have h2 : 2 * (lo + j) + 1 < b := by omega
    exact ⟨(surv_prime (by omega) (by omega) (by omega)).mp hsurv, h1, h2⟩
  · rintro ⟨hp, h1, h2⟩
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    refine ⟨p / 2 - lo, ?_, by omega⟩
    rw [hm, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    have hjS : lo + (p / 2 - lo) < S := by omega
    unfold oddTab
    rw [show Nat.sub (Nat.pow 2 S) 1 = 2 ^ S - 1 from rfl,
      testBit_sieveSeg hjS _ _ (oddPats_valid S k), Nat.testBit_two_pow_sub_one]
    refine ⟨by simp; omega, ?_⟩
    have heq : 2 * (0 + (lo + (p / 2 - lo))) + 1 = p := by omega
    rw [heq]
    exact (surv_iff hk hodd oddPats_complete).mpr
      ((surv_prime (by omega) (by omega) (by omega)).mpr hp)
end H2Glue
end

section
open Finset
open H2Glue H2Enum H2Seg H2Count H2Demo H2Masks
namespace H2Primes
noncomputable def lmapN (f : ℕ → ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun a _ ih => f a :: ih) l
theorem lmapN_eq (f : ℕ → ℕ) (l : List ℕ) : lmapN f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [lmapN] at ih ⊢; rw [List.map_cons, ← ih]
noncomputable def primesE (S k a b d : ℕ) : List ℕ :=
  lmapN (fun j => Nat.add (Nat.mul 2 (Nat.add (Nat.div a 2) j)) 1)
    (enumAcc d (Nat.mod (Nat.shiftRight (oddTab S k) (Nat.div a 2))
      (Nat.pow 2 (Nat.sub (Nat.div b 2) (Nat.div a 2)))) 0 [])
theorem primesE_spec {S k a b d : ℕ} (hk : 3 ≤ k) (hka : k ≤ a) (hb : b ≤ k ^ 2)
    (hS : b / 2 ≤ S) (hd : b / 2 - a / 2 ≤ 2 ^ d) :
    (primesE S k a b d).Nodup ∧ ∀ p, p ∈ primesE S k a b d ↔ p.Prime ∧ a ≤ p ∧ p < b := by
  set lo := a / 2 with hlo
  set len := b / 2 - a / 2 with hlen
  set m := (oddTab S k >>> lo) % 2 ^ len with hm
  have hlt : m < 2 ^ 2 ^ d :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) hd)
  have hspec := enumAcc_spec d m 0 [] hlt
  have hnd := (enumAcc_nodup d m 0 [] hlt List.nodup_nil (by simp)).1
  have heq : primesE S k a b d = (enumAcc d m 0 []).map (fun j => 2 * (lo + j) + 1) := by
    unfold primesE; rw [lmapN_eq]; rfl
  rw [heq]
  refine ⟨hnd.map (fun i j h => by simp at h; omega), ?_⟩
  intro p
  have hmem := mem_primesIn hk hka hb hS p
  unfold primesIn at hmem
  rw [List.mem_map] at hmem ⊢
  rw [← hmem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, ?_, rfl⟩
    rw [hspec] at hj
    simp only [Nat.sub_zero, zero_le, true_and, List.not_mem_nil, or_false] at hj
    have hlt2 : m < 2 ^ len := Nat.mod_lt _ (by positivity)
    obtain ⟨hm', -, -⟩ := H2Bits.bitsDesc_spec len m hlt2
    exact (hm' j).mpr hj
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, ?_, rfl⟩
    rw [hspec]
    simp only [Nat.sub_zero, zero_le, true_and, List.not_mem_nil, or_false]
    have hlt2 : m < 2 ^ len := Nat.mod_lt _ (by positivity)
    obtain ⟨hm', -, -⟩ := H2Bits.bitsDesc_spec len m hlt2
    exact (hm' j).mp hj
theorem range_append {l1 l2 : List ℕ} {a b c : ℕ}
    (h1 : l1.Nodup ∧ ∀ p, p ∈ l1 ↔ p.Prime ∧ a ≤ p ∧ p < b)
    (h2 : l2.Nodup ∧ ∀ p, p ∈ l2 ↔ p.Prime ∧ b ≤ p ∧ p < c) (hab : a ≤ b) (hbc : b ≤ c) :
    (l1 ++ l2).Nodup ∧ ∀ p, p ∈ l1 ++ l2 ↔ p.Prime ∧ a ≤ p ∧ p < c := by
  refine ⟨List.nodup_append.mpr ⟨h1.1, h2.1, ?_⟩, ?_⟩
  · intro p hp q hq hpq
    have := ((h1.2 p).mp hp).2.2; have := ((h2.2 q).mp hq).2.1; omega
  · intro p
    rw [List.mem_append, h1.2, h2.2]
    constructor
    · rintro (⟨h, h3, h4⟩ | ⟨h, h3, h4⟩) <;> exact ⟨h, by omega, by omega⟩
    · rintro ⟨h, h3, h4⟩
      by_cases hpb : p < b
      · exact Or.inl ⟨h, h3, hpb⟩
      · exact Or.inr ⟨h, by omega, h4⟩
theorem small_primes (b : ℕ) (l : List ℕ) (hb : b ≤ 64)
    (h : ∀ p < 64, (p ∈ l ↔ (Nat.Prime p ∧ 2 ≤ p ∧ p < b))) (hl : ∀ p ∈ l, p < 64)
    (hnd : l.Nodup) :
    l.Nodup ∧ ∀ p, p ∈ l ↔ p.Prime ∧ 2 ≤ p ∧ p < b := by
  refine ⟨hnd, fun p => ?_⟩
  by_cases hp : p < 64
  · exact h p hp
  · constructor
    · intro hm; exact absurd (hl p hm) hp
    · rintro ⟨_, _, h3⟩; omega
theorem toPrimeList {y : ℕ} {l : List ℕ}
    (h : l.Nodup ∧ ∀ p, p ∈ l ↔ p.Prime ∧ 2 ≤ p ∧ p < y + 1) : PrimeList y l :=
  ⟨h.1, fun p => by rw [h.2]; constructor
                    · rintro ⟨h1, _, h3⟩; exact ⟨h1, by omega⟩
                    · rintro ⟨h1, h3⟩; exact ⟨h1, h1.two_le, by omega⟩⟩
end H2Primes
end

section
open Finset
open H2Phi H2Seg H2Pop H2Count H2Demo H2Glue H2Enum H2Masks H2Primes
namespace H2SegT
def Fc (k n : ℕ) : ℕ := ((range n).filter (fun i => Surv k (2 * i + 1))).card
theorem phi_Fc {z k : ℕ} (hk : 3 ≤ k) : Φ z k = Fc k ((z + 1) / 2) := phi_odd hk
theorem surv_mono {k k' n : ℕ} (hkk : k ≤ k') (h : Surv k' n) : Surv k n :=
  fun m hm h2 => h m (by omega) h2
end H2SegT
end

section
open H2Glue H2Enum H2Masks H2Primes
namespace H2TargetOrd
noncomputable def primes (y : ℕ) : List ℕ :=
  [2,3,5,7,11,13] ++ primesE 128 14 14 177 7 ++ primesE 16384 177 177 (y+1) 14
theorem primes_ok {y : ℕ} (ha : 177 ≤ y + 1) (hb : y ≤ 31110) : PrimeList y (primes y) := by
  apply toPrimeList
  refine range_append (range_append (small_primes 14 _ (by norm_num) (by decide) (by decide) (by decide))
    (primesE_spec (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num))
    (primesE_spec (by norm_num) le_rfl (by norm_num; omega) (by omega) (by norm_num; omega)) (by norm_num) ha
end H2TargetOrd
end

section
open Finset H2Count H2Seg H2Pop H2Phi H2SegT H2Masks H2Glue H2Enum H2Demo
namespace H2Middle
def Matches (T A S r : ℕ) : Prop :=
  ∀ j < S, T.testBit j = true ↔ Surv r (2*(A+j)+1)
theorem clear_spec {T A S p : ℕ} (ht : Matches T A S p) (hp : p.Prime) (h3 : 3 ≤ p) :
    Matches (clr A T p (depthOf S p) S) A S (p+1) := by
  intro j hj
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  have hlen : S+p ≤ p*2^(depthOf S p) :=
    (Nat.lt_mul_div_succ (S+p) hp.pos).le.trans
      (Nat.mul_le_mul_left p (@Nat.lt_log2_self ((S+p)/p)))
  rw [testBit_clr hodd hlen hj, Bool.and_eq_true, decide_eq_true_eq, ht j hj]
  constructor
  · rintro ⟨h,hp'⟩ m hm h2
    by_cases he : m = p
    · simpa [he] using hp'
    · exact h m (by omega) h2
  · intro h
    exact ⟨fun m hm => h m (by omega), h p (by omega) (by omega)⟩
theorem skip_spec {T A S a b : ℕ} (ht : Matches T A S a) (ha : 2 ≤ a)
    (hab : a ≤ b) (hgap : ∀ p, a ≤ p → p < b → ¬p.Prime) : Matches T A S b := by
  intro j hj
  rw [ht j hj]
  constructor
  · intro h m hm h2 hd
    have hpr := Nat.minFac_prime (show m ≠ 1 by omega)
    have hle := Nat.minFac_le (show 0 < m by omega)
    have hlt : m.minFac < a := by
      by_contra! hma
      exact hgap _ hma (by omega) hpr
    exact h _ hlt hpr.two_le ((Nat.minFac_dvd m).trans hd)
  · exact surv_mono hab
theorem initial (A S : ℕ) : Matches (2^S-1) A S 3 := by
  intro j hj
  rw [Nat.testBit_two_pow_sub_one]
  simp only [hj, decide_true, true_iff]
  intro m hm h2 hd
  have : m = 2 := by omega
  subst m
  omega
def clip (A S t : ℕ) := min S (t-A)
end H2Middle
end

section
open Finset
open H2Phi H2Seg H2Pop H2Count H2Demo H2Glue H2Enum H2Masks H2Primes H2SegT
namespace H2P2
theorem lt_seg {x p c : ℕ} (hp : 0 < p) (hc : 1 ≤ c) : (x / p + 1) / 2 < c ↔ x / (2 * c - 1) < p := by
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  constructor
  · intro h; have : x / p < 2 * c - 1 := by omega
    rw [Nat.div_lt_iff_lt_mul hp] at this
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith [mul_comm p (2 * c - 1)])
  · intro h
    have : x < p * (2 * c - 1) := (Nat.div_lt_iff_lt_mul (by omega)).mp h
    have : x / p < 2 * c - 1 := (Nat.div_lt_iff_lt_mul hp).mpr (by linarith [mul_comm p (2 * c - 1)])
    omega
theorem le_seg {x p c : ℕ} (hp : 0 < p) (hc : 1 ≤ c) : c ≤ (x / p + 1) / 2 ↔ p ≤ x / (2 * c - 1) := by
  have := lt_seg (x := x) hp hc
  constructor
  · intro h; by_contra hc'; push Not at hc'; exact absurd (this.mpr hc') (by omega)
  · intro h; by_contra hc'; push Not at hc'; exact absurd (this.mp hc') (by omega)
end H2P2
end

section
open Finset
open H2Enum H2Glue H2P2 H2SegT
namespace H2EasyI
noncomputable def ival (B a b dd : ℕ) : List ℕ :=
  enumAcc dd (Nat.mod (Nat.shiftRight B a) (Nat.pow 2 (Nat.sub b a))) a []
theorem ival_spec {B a b dd : ℕ} (h : b - a ≤ 2 ^ dd) :
    (ival B a b dd).Nodup ∧ ∀ i, i ∈ ival B a b dd ↔ a ≤ i ∧ i < b ∧ B.testBit i = true := by
  have hlt : (B >>> a) % 2 ^ (b - a) < 2 ^ 2 ^ dd :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) h)
  refine ⟨(enumAcc_nodup dd _ a [] hlt List.nodup_nil (by simp)).1, fun i => ?_⟩
  show i ∈ enumAcc dd ((B >>> a) % 2 ^ (b - a)) a [] ↔ _
  rw [enumAcc_spec dd _ a [] hlt, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp only [List.not_mem_nil, or_false, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, by rwa [show a + (i - a) = i by omega] at h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, by rwa [show a + (i - a) = i by omega]⟩
theorem sum_ival {B a b dd : ℕ} (h : b - a ≤ 2 ^ dd) {s : Finset ℕ}
    (hs : ∀ i, i ∈ s ↔ a ≤ i ∧ i < b ∧ B.testBit i = true) (f : ℕ → ℕ) :
    ∑ i ∈ s, f i = lsum f (ival B a b dd) := by
  obtain ⟨hnd, hm⟩ := ival_spec (B := B) h
  rw [lsum_eq, ← List.sum_toFinset f hnd]
  congr 1; ext i; rw [List.mem_toFinset, hm, hs]
noncomputable def ivalA (B a b : ℕ) : List ℕ := ival B a b (Nat.add (Nat.log2 (Nat.sub b a)) 1)
end H2EasyI
end

section
open Finset H2Middle H2SegT H2EasyI H2Glue H2P2 H2Pop
namespace H2MiddleRange
def bits (B a b : ℕ) := (Ico a b).filter (fun i => B.testBit i)
def cut (w a b t : ℕ) := max a (min b (w / (2*t+1)+1))
def target (w n : ℕ) := (w/n+1)/2
theorem before {w a b n t : ℕ} (ha : a ≤ n) (hb : n < b) (hn : 0 < n) :
    n < cut w a b t ↔ t < target w n := by
  have h := le_seg (x := w) (c := t+1) hn (by omega)
  rw [show 2*(t+1)-1 = 2*t+1 by omega] at h
  unfold target cut
  omega
theorem bits_split {a b c B : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℕ) :
    ∑ n ∈ bits B a c, f n = (∑ n ∈ bits B a b, f n) + ∑ n ∈ bits B b c, f n := by
  have hu : bits B a c = bits B a b ∪ bits B b c := by
    ext n
    simp only [bits, mem_union, mem_filter, mem_Ico]
    by_cases h : n < b
    · simp [h, show ¬b ≤ n by omega, and_assoc, show n < c by omega]
    · simp [h, show b ≤ n by omega, show a ≤ n by omega]
  have hd : Disjoint (bits B a b) (bits B b c) := by
    rw [disjoint_left]
    intro n h1 h2
    exact (mem_Ico.mp (mem_filter.mp h1).1).2.not_ge (mem_Ico.mp (mem_filter.mp h2).1).1
  rw [hu,sum_union hd]
def prefixTotal (B w a b k A : ℕ) := ∑ n ∈ bits B a b, Fc k (min (target w n) A)
end H2MiddleRange
end

section
open Finset H2Lmo H2Middle H2MiddleRange H2SegT H2Phi H2Masks H2Enum
namespace H2MiddleTotal
noncomputable def rough (y r : ℕ) (PL : List ℕ) := roughMask (y+1) (PL.filter (· ≤ r))
def signTotal (x y r A sg R : ℕ) :=
  prefixTotal (sg &&& R) (x/r) (y/r+1) (y+1) r A
def level (x y r A P N R : ℕ) : ℤ :=
  (signTotal x y r A P R : ℤ) - signTotal x y r A N R
theorem evalSign {x y r A sg R d : ℕ} (hr : 3 ≤ r) (hs : sg < 2^(y+1))
    (hd : y+1 ≤ 2^d) (hA : (x/(y+1)+1)/2 ≤ A) :
    ((enumAcc d (leafMask sg R r y) (y/r+1) []).map
      (fun n => (Φ (x/(n*r)) r : ℤ))).sum = (signTotal x y r A sg R : ℤ) := by
  have hlt : leafMask sg R r y < 2 ^ 2^d := by
    change ((sg &&& R) >>> (y/r+1)) < _
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_le_self _ _).trans_lt ((Nat.and_le_left.trans_lt hs).trans_le
      (Nat.pow_le_pow_right (by decide) hd))
  rw [← sum_enum hlt (s := bits (sg &&& R) (y/r+1) (y+1))]
  · unfold signTotal prefixTotal
    push_cast
    apply sum_congr rfl
    intro n hn
    obtain ⟨hl,_⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have hnr := (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mp (show y/r < n by omega)
    have hw := Nat.div_le_div_left (a := x) (show y+1 ≤ n*r by omega) (by omega)
    have he : (x/r)/n = x/(n*r) := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm r n]
    rw [phi_Fc hr]
    simp only [target, he, min_eq_left (show (x/(n*r)+1)/2 ≤ A by omega)]
  · intro n
    simp only [bits, mem_filter, mem_Ico]
    change ((y/r+1 ≤ n ∧ n < y+1) ∧ (sg &&& R).testBit n = true) ↔
      y/r+1 ≤ n ∧ ((sg &&& R) >>> (y/r+1)).testBit (n-(y/r+1)) = true
    by_cases h : y/r+1 ≤ n
    · rw [Nat.testBit_shiftRight, Nat.add_sub_of_le h]
      have hh := mask_bit_le (Nat.and_le_left.trans_lt hs) (n := n) (m := sg &&& R)
      tauto
    · simp [h]
theorem level_final {x y r s d M A : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m*m < y+1 → m < s+2) (hd : y+1 ≤ 2^d)
    (hr : r.Prime) (h3 : 3 ≤ r) (hy : r ≤ y) (hA : (x/(y+1)+1)/2 ≤ A) :
    Inner r (y+1) y x ≡ level x y r A (posMask y s PL) (negMask y s PL) (rough y r PL) [ZMOD M] := by
  have he := inner_eq (x := x) (M := M) hPL hs hd hr hy (fun n => Φ (x/(n*r)) r) (fun _ _ _ => rfl)
  rw [evalSign (A := A) h3 (posMask_lt ..) hd hA, evalSign (A := A) h3 (negMask_lt ..) hd hA] at he
  exact he
theorem level_zero (x y r P N R : ℕ) : level x y r 0 P N R = 0 := by
  simp [level, signTotal, prefixTotal, Fc]
end H2MiddleTotal
end

section
open Finset H2Middle H2MiddleRange H2MiddleTotal H2Masks H2Seg H2Demo
namespace H2MiddleSweep
noncomputable def prior (y k : ℕ) (PL : List ℕ) :=
  roughMask (y+1) (PL.filter (· < k))
def nextR (R y p : ℕ) := Nat.land R (cEntry (Nat.add y 1) p).2
theorem nextR_ok {y p : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (hp : p.Prime) (hy : p ≤ y) :
    nextR (prior y p PL) y p = rough y p PL := by
  have hpos (f : ℕ → Bool) : ∀ n ∈ PL.filter f, 0 < n :=
    fun n hn => ((hPL.mem n).mp (List.mem_filter.mp hn).1).1.pos
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < y+1
  · apply Bool.eq_iff_iff.mpr
    change ((prior y p PL &&& cpat p (depthC (y+1) p) (y+1)).testBit j = true) ↔ _
    rw [Nat.testBit_and, Bool.and_eq_true, testBit_cpat hp.pos (depthC_spec hp.pos) hj,
      decide_eq_true_eq, prior, rough, testBit_roughMask hj (hpos _), testBit_roughMask hj (hpos _)]
    constructor
    · rintro ⟨h1,h2⟩ q hq
      have ⟨hm,hb⟩ := List.mem_filter.mp hq
      have hle : q ≤ p := of_decide_eq_true hb
      by_cases he : q = p
      · simpa [he] using h2
      · exact h1 q (List.mem_filter.mpr ⟨hm,decide_eq_true (by omega : q < p)⟩)
    · intro h
      refine ⟨fun q hq => ?_, h p (List.mem_filter.mpr ⟨(hPL.mem p).mpr ⟨hp,hy⟩,by simp⟩)⟩
      have ⟨hq,hb⟩ := List.mem_filter.mp hq
      have hlt : q < p := of_decide_eq_true hb
      exact h q (List.mem_filter.mpr ⟨hq,decide_eq_true hlt.le⟩)
  · have hb := Nat.pow_le_pow_right (n := 2) (by decide) (show y+1 ≤ j by omega)
    have h1 : nextR (prior y p PL) y p < 2^j :=
      (Nat.and_le_left.trans_lt (roughMask_lt _ _)).trans_le hb
    have h2 : rough y p PL < 2^j := (roughMask_lt _ _).trans_le hb
    rw [Nat.testBit_eq_false_of_lt h1, Nat.testBit_eq_false_of_lt h2]
theorem gap {y a p : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (hap : a ≤ p)
    (hn : ∀ q, a ≤ q → q < p → ¬q.Prime) : prior y a PL = prior y p PL := by
  unfold prior
  congr 1
  apply List.filter_congr
  intro q hq
  have hp := ((hPL.mem q).mp hq).1
  have h : q < a ↔ q < p := ⟨fun h => by omega, fun h => by
    by_contra! h'
    exact hn q h' h hp⟩
  simp [h]
theorem succ_prior (y p : ℕ) (PL : List ℕ) : prior y (p+1) PL = rough y p PL := by
  unfold prior rough
  congr 1
  apply List.filter_congr
  intro q _
  simp [Nat.lt_succ_iff]
noncomputable def total (x y A P N : ℕ) (PL ps : List ℕ) :=
  (ps.map (fun p => if 17 ≤ p then level x y p A P N (rough y p PL) else 0)).sum
def Covers (a b : ℕ) (ps : List ℕ) :=
  ps.Pairwise (· < ·) ∧ ∀ p, p ∈ ps ↔ p.Prime ∧ a ≤ p ∧ p < b
end H2MiddleSweep
end

section
open H2TargetOrd
namespace W844Order
noncomputable def incFrom (l : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun p _ ih a => Bool.rec false (ih p) (Nat.blt a p)) l
theorem incFrom_spec : ∀ (l : List ℕ) (a : ℕ), incFrom l a = true →
    (∀ q ∈ l, a < q) ∧ l.Pairwise (· < ·) := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons p t ih =>
    intro a h
    have h' : Bool.rec (motive := fun _ => Bool) false (incFrom t p) (Nat.blt a p) = true := h
    cases hb : Nat.blt a p with
    | false => rw [hb] at h'; exact absurd h' (by simp)
    | true =>
      rw [hb] at h'
      have hap := Nat.blt_eq.mp hb
      obtain ⟨h1, h2⟩ := ih p h'
      refine ⟨fun q hq => ?_, List.pairwise_cons.mpr ⟨h1, h2⟩⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hap
      · exact lt_trans hap (h1 q hq)
set_option maxRecDepth 200000 in
def sortedB31110 : incFrom (primes 31110) 0 = true := by decide +kernel
theorem sorted31110 : (primes 31110).Pairwise (· < ·) := (incFrom_spec _ _ sortedB31110).2
end W844Order
end

section
open W844Order
open Finset H2Middle H2MiddleTotal H2MiddleSweep H2Masks H2TargetOrd
namespace H2MiddleChain
def primesIn (PL : List ℕ) (Re : ℕ) := PL.filter (fun p => decide (3 ≤ p ∧ p < Re))
theorem covers {y Re : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : PL.Pairwise (· < ·)) (hRe : Re ≤ y+1) : Covers 3 Re (primesIn PL Re) := by
  refine ⟨hs.filter _,fun p => ?_⟩
  simp only [primesIn, List.mem_filter, hPL.mem, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h,_⟩,h'⟩; exact ⟨h,h'⟩
  · rintro ⟨h,h'⟩; exact ⟨⟨h,by omega⟩,h'⟩
noncomputable def state (x y Re s A : ℕ) :=
  total x y A (posMask y s (primes y)) (negMask y s (primes y)) (primes y) (primesIn (primes y) Re)
theorem start (x y Re s : ℕ) : state x y Re s 0 = 0 := by
  simp [state,total,level_zero]
theorem finish {x y Re s d A M : ℕ} (hy0 : 177 ≤ y+1) (hy1 : y ≤ 31110)
    (hRe : Re ≤ y+1) (hs : ∀ m, m*m < y+1 → m < s+2) (hd : y+1 ≤ 2^d)
    (hA : (x/(y+1)+1)/2 ≤ A) :
    (∑ p ∈ (Ico 17 Re).filter Nat.Prime, H2Lmo.Inner p (y+1) y x) ≡ state x y Re s A [ZMOD M] := by
  let l := primesIn (primes y) Re
  have hPL := primes_ok hy0 hy1
  have hl (p : ℕ) : p ∈ l ↔ (p.Prime ∧ p ≤ y) ∧ 3 ≤ p ∧ p < Re := by
    simp [l,primesIn,hPL.mem]
  have he : (Ico 17 Re).filter Nat.Prime = l.toFinset.filter (fun p => 17 ≤ p) := by
    ext p
    simp only [mem_filter,mem_Ico,List.mem_toFinset,hl]
    constructor
    · rintro ⟨⟨h1,h2⟩,hp⟩; exact ⟨⟨⟨hp,by omega⟩,by omega,h2⟩,h1⟩
    · rintro ⟨⟨⟨hp,_⟩,_,h2⟩,h1⟩; exact ⟨⟨h1,h2⟩,hp⟩
  rw [he, sum_filter]
  unfold state total
  have hn : (primesIn (primes y) Re).Nodup := hPL.nodup.filter _
  rw [← List.sum_toFinset _ hn]
  apply H2Masks.sum_modEq
  intro p hp
  change p ∈ l.toFinset at hp
  obtain ⟨⟨hpr,hpy⟩,h3,_⟩ := (hl p).mp (List.mem_toFinset.mp hp)
  by_cases h : 17 ≤ p
  · simp only [if_pos h]
    exact level_final hPL hs hd hpr h3 hpy hA
  · simp [h, Int.ModEq]
end H2MiddleChain
end

section
open W844Order
open Finset H2Middle H2MiddleTotal H2MiddleRange H2MiddleSweep H2Masks H2Seg H2Demo
namespace H2MiddlePrune
theorem frozen {x y r A S P N : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hr : 0 < r) (hy : r ≤ y) (h : x/r/(2*A+1) ≤ r) :
    level x y r (A+S) P N (rough y r PL) = level x y r A P N (rough y r PL) := by
  have hsign (sg : ℕ) : signTotal x y r (A+S) sg (rough y r PL) = signTotal x y r A sg (rough y r PL) := by
    unfold signTotal prefixTotal
    apply sum_congr rfl
    intro n hn
    obtain ⟨hn,hbit⟩ := mem_filter.mp hn
    obtain ⟨hn1,hn2⟩ := mem_Ico.mp hn
    have h1 := (Nat.le_div_iff_mul_le hr).mpr (show 1*r ≤ y by simpa)
    have h2 : n ≠ 1 := by omega
    rw [Nat.testBit_and,Bool.and_eq_true] at hbit
    have hb := (testBit_roughMask hn2 (L := PL.filter (· ≤ r))
      (fun p hp => ((hPL.mem p).mp (List.mem_filter.mp hp).1).1.pos)).mp hbit.2
    have hgt : r < n := by
      by_contra! hnr
      have hp := Nat.minFac_prime h2
      have hsmall := Nat.minFac_le (show 0 < n by omega)
      exact hb n.minFac (List.mem_filter.mpr ⟨(hPL.mem _).mpr ⟨hp,by omega⟩,
        decide_eq_true (by omega : n.minFac ≤ r)⟩) (Nat.minFac_dvd _)
    have he := H2P2.le_seg (x := x/r) (p := n) (c := A+1) (by omega) (by omega)
    rw [show 2*(A+1)-1 = 2*A+1 by omega] at he
    have hA : target (x/r) n ≤ A := by unfold target; omega
    rw [min_eq_left (by omega), min_eq_left hA]
  unfold level
  rw [hsign,hsign]
theorem frozen_total {x y A S P N q : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hq : 0 < q) (h : x/q/(2*A+1) ≤ q) (l : List ℕ) (hl : ∀ r ∈ l, q ≤ r ∧ r ≤ y) :
    total x y (A+S) P N PL l = total x y A P N PL l := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  obtain ⟨hqr,hry⟩ := hl r hr
  have hx := Nat.div_le_div_right (c := 2*A+1) (Nat.div_le_div_left (a := x) hqr hq)
  rw [frozen hPL (by omega) hry (by omega)]
end H2MiddlePrune
end

section
open W844Order
open Finset H2Lmo H2EasyI
namespace H2Finish
def mid (x y Re : ℕ) : ℤ :=
  ∑ r ∈ (Ico 17 Re).filter Nat.Prime, H2Lmo.Inner r (y+1) y x
end H2Finish
end

section
open W844Order
open Finset H2Phi H2Seg H2Pop H2Count H2Demo H2Glue H2Enum H2Masks H2Primes H2SegT H2P2
namespace H1P2E
theorem cntBits_congr {u a N1 N2 : ℕ} (hu : u < 2 ^ a) (h1 : a ≤ N1) (h2 : a ≤ N2) :
    cntBits u N1 = cntBits u N2 := by
  have key : ∀ N, a ≤ N → cntBits u N = cntBits u a := by
    intro N hN
    unfold cntBits
    congr 1
    ext i
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hi, hb⟩
      refine ⟨?_, hb⟩
      by_contra hia
      push Not at hia
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by norm_num) hia))
      rw [this] at hb; exact absurd hb (by simp)
    · rintro ⟨hi, hb⟩; exact ⟨by omega, hb⟩
  rw [key N1 h1, key N2 h2]
theorem cntBits_le {u a : ℕ} : cntBits u a ≤ a := by
  unfold cntBits
  exact (card_filter_le _ _).trans_eq (card_range _)
def Lv (e : ℕ × ℕ × ℕ × ℕ) : Prop :=
  0 < e.2.1 ∧ 2 ^ e.2.1 ≡ 1 [MOD e.2.2.2] ∧ e.1 < e.2.2.2 ∧ e.1 ≤ e.2.1 * 2 ^ e.2.2.1
instance (e : ℕ × ℕ × ℕ × ℕ) : Decidable (Lv e) := by unfold Lv; infer_instance
theorem lvl {u l N : ℕ} {e : ℕ × ℕ × ℕ × ℕ} (he : Lv e) (hu : u < 2 ^ l) (hl : l ≤ e.1)
    (hN : l ≤ N) : classSum u e.2.1 e.2.2.1 e.2.1 % e.2.2.2 = cntBits u N := by
  obtain ⟨hg, hgM, hlt, hW⟩ := he
  have h := classSum_count (s := u) (W := e.2.2.1) hg hgM
  have hc : cntBits u (e.2.1 * 2 ^ e.2.2.1) = cntBits u N := cntBits_congr hu (by omega) hN
  have hb : cntBits u N ≤ l := by
    rw [cntBits_congr hu hN le_rfl]; exact cntBits_le
  rw [hc] at h
  unfold Nat.ModEq at h
  rw [h, Nat.mod_eq_of_lt (by omega)]
def levels : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14,4,2,15), (62,6,4,63), (254,8,5,255), (1022,10,7,1023), (4094,12,9,4095),
   (16382,14,11,16383), (16384,16,10,65535), (32768,16,11,65535),
   (65534,16,12,65535), (65536,17,12,131071), (131072,18,13,262143),
   (262144,19,14,524287), (524286,19,15,524287)]
def ecntL (u l : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → ℕ :=
  List.rec (motive := fun _ => ℕ) 0
    (fun e _ ih => Bool.rec ih (Nat.mod (classSum u e.2.1 e.2.2.1 e.2.1) e.2.2.2) (Nat.ble l e.1))
theorem ecntL_spec {u l N : ℕ} (hu : u < 2 ^ l) (hN : l ≤ N) :
    ∀ L : List (ℕ × ℕ × ℕ × ℕ), (∀ e ∈ L, Lv e) → (∃ e ∈ L, l ≤ e.1) → ecntL u l L = cntBits u N := by
  intro L
  induction L with
  | nil => intro _ h; simp at h
  | cons e t ih =>
    intro hv hex
    show Bool.rec (motive := fun _ => ℕ) (ecntL u l t) (Nat.mod (classSum u e.2.1 e.2.2.1 e.2.1) e.2.2.2)
      (Nat.ble l e.1) = _
    cases hb : Nat.ble l e.1 with
    | true => exact lvl (hv e (by simp)) hu (Nat.ble_eq.mp hb) hN
    | false =>
      have hlt : ¬ l ≤ e.1 := fun h => by rw [Nat.ble_eq_true_of_le h] at hb; exact absurd hb (by simp)
      apply ih (fun e' he' => hv e' (by simp [he']))
      obtain ⟨e', he', hle⟩ := hex
      rcases List.mem_cons.mp he' with rfl | h
      · exact absurd hle hlt
      · exact ⟨e', h, hle⟩
set_option maxRecDepth 10000 in
theorem levels_ok : ∀ e ∈ levels, Lv e := by decide
noncomputable def ecnt (u l : ℕ) : ℕ := ecntL u l levels
theorem ecnt_spec {u l N : ℕ} (hu : u < 2 ^ l) (hl : l ≤ 524286) (hN : l ≤ N) :
    ecnt u l = cntBits u N :=
  ecntL_spec hu hN levels levels_ok ⟨(524286,19,15,524287), by simp [levels], hl⟩
end H1P2E
end

section
open W844Order
open Finset H2Lmo H2Middle H2MiddleRange H2MiddleTotal H2MiddleSweep H2MiddlePrune H2MiddleChain
open H2SegT H2Phi H2Masks H2Enum H2Seg H2Demo H2Pop H2EasyI H2TargetOrd H2Glue H2Count
namespace W844MiddleExact
noncomputable def chunkExact (T u : ℕ) : ℕ :=
  Bool.rec (H1P2E.ecnt (Nat.mod T (Nat.pow 2 u)) u) 0 (Nat.beq u 0)
theorem chunkExact_spec {T A S r u : ℕ} (ht : Matches T A S r) (hu : u ≤ S) (hS : S ≤ 524286) :
    Fc r (A+u) ≡ Fc r A + chunkExact T u [MOD 0] := by
  have he : cntBits (T % 2^u) u = ((range u).filter (fun j => Surv r (2*(A+j)+1))).card := by
    apply congrArg Finset.card
    ext j
    simp only [cntBits, mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨hj, _, hb⟩; exact ⟨hj, (ht j (by omega)).mp hb⟩
    · rintro ⟨hj, hs⟩; exact ⟨hj, hj, (ht j (by omega)).mpr hs⟩
  have hc : Fc r (A+u) = Fc r A + ((range u).filter (fun j => Surv r (2*(A+j)+1))).card := by
    simp only [Fc, card_filter, sum_range_add]
  rw [hc]
  apply Nat.ModEq.add_left
  unfold chunkExact
  cases hb : Nat.beq u 0 with
  | true =>
    have : u = 0 := Nat.eq_of_beq_eq_true hb
    subst u
    simp [Nat.ModEq]
  | false =>
    have e := H1P2E.ecnt_spec (u := T % 2^u) (l := u) (N := u)
      (Nat.mod_lt _ (Nat.two_pow_pos _)) (hu.trans hS) le_rfl
    show _ ≡ H1P2E.ecnt (T % 2^u) u [MOD 0]
    rw [e,he]
theorem chunkExact_zero (T : ℕ) : chunkExact T 0 = 0 := rfl
theorem chunkExact_clip {T A S r : ℕ} (ht : Matches T A S r) (hS : S ≤ 524286) (t : ℕ) :
    Fc r (min t (A+S)) ≡ Fc r (min t A) + chunkExact T (clip A S t) [MOD 0] := by
  by_cases h : t < A
  · rw [min_eq_left (by omega), min_eq_left h.le, show clip A S t = 0 by simp [clip, Nat.sub_eq_zero_of_le h.le],
      chunkExact_zero, Nat.add_zero]
  · rw [min_eq_right (by omega : A ≤ t), show min t (A+S) = A+clip A S t by unfold clip; omega]
    exact chunkExact_spec ht (min_le_left ..) hS
noncomputable def cutCountE (B a b : ℕ) :=
  H1P2E.ecnt (Nat.mod (Nat.shiftRight B a) (Nat.pow 2 (Nat.sub b a))) (Nat.sub b a)
theorem cutCountE_ok {B a b : ℕ} (hb : b - a ≤ 524286) : cutCountE B a b = (bits B a b).card := by
  unfold cutCountE
  show H1P2E.ecnt ((B >>> a) % 2^(b-a)) (b-a) = _
  rw [H1P2E.ecnt_spec (N := b - a) (Nat.mod_lt _ (Nat.two_pow_pos _)) hb le_rfl]
  unfold cntBits bits
  apply card_bij (fun j _ => a+j)
  · intro j hj
    simp only [mem_filter,mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq, Nat.testBit_shiftRight] at hj
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hj.2.2⟩
  · intro i hi j hj h
    omega
  · intro n hn
    obtain ⟨hab,hbit⟩ := mem_filter.mp hn
    obtain ⟨han,hnb⟩ := mem_Ico.mp hab
    refine ⟨n-a, ?_, by omega⟩
    simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq, Nat.testBit_shiftRight]
    exact ⟨by omega, by omega, by simpa [Nat.add_sub_of_le han] using hbit⟩
noncomputable def pieceExact (T B w a b A S : ℕ) :=
  let u := cut w a b (A+S)
  let v := cut w a b A
  Nat.add (Nat.mul (cutCountE B a u) (chunkExact T S))
    (lsum (fun n => chunkExact T (Nat.sub (target w n) A)) (ivalA B u v))
theorem pieceExact_ok {T B w a b A S k : ℕ} (ht : Matches T A S k)
    (ha : 0 < a) (hab : a ≤ b) (hb : b-a ≤ 524286) (hS : S ≤ 524286) :
    prefixTotal B w a b k (A+S) ≡ prefixTotal B w a b k A + pieceExact T B w a b A S [MOD 0] := by
  let u := cut w a b (A+S)
  let v := cut w a b A
  have hau : a ≤ u := le_max_left ..
  have hvb : v ≤ b := max_le hab (min_le_left ..)
  have huv : u ≤ v := by
    apply max_le_max_left
    apply min_le_min_left
    exact Nat.add_le_add_right (Nat.div_le_div_left (by omega) (by omega)) 1
  let f := fun n => chunkExact T (clip A S (target w n))
  have hmain : prefixTotal B w a b k (A+S) ≡ prefixTotal B w a b k A +
      ∑ n ∈ bits B a b, f n [MOD 0] := by
    unfold prefixTotal
    rw [← sum_add_distrib]
    generalize bits B a b = l
    induction l using Finset.induction_on with
    | empty => rfl
    | insert e l he ih =>
      rw [sum_insert he, sum_insert he]
      exact (chunkExact_clip ht hS _).add ih
  refine hmain.trans (Nat.ModEq.add_left _ ?_)
  rw [bits_split hau (huv.trans hvb), bits_split huv hvb]
  have full : ∑ n ∈ bits B a u, f n = (bits B a u).card * chunkExact T S := by
    trans ∑ _n ∈ bits B a u, chunkExact T S
    swap
    · simp
    apply sum_congr rfl
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have he := (before (w := w) h1 (h2.trans_le (huv.trans hvb)) (by omega)).mp h2
    change chunkExact T _ = _
    rw [show clip A S (target w n) = S by unfold clip; omega]
  have zero : ∑ n ∈ bits B v b, f n = 0 := by
    apply sum_eq_zero
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have he := (before (w := w) (t := A) ((hau.trans huv).trans h1) h2 (by omega)).not.mp (not_lt.mpr h1)
    have hz : clip A S (target w n) = 0 := by unfold clip; omega
    change chunkExact T _ = _
    rw [hz, chunkExact_zero]
  have loc : ∑ n ∈ bits B u v, f n =
      lsum (fun n => chunkExact T (target w n-A)) (ivalA B u v) := by
    change _ = lsum _ (ival B u v (Nat.log2 (v-u)+1))
    rw [← sum_ival (B := B) (a := u) (b := v) (le_of_lt Nat.lt_log2_self) (s := bits B u v)
      (fun n => by simp [bits, and_assoc]) (fun n => chunkExact T (target w n-A))]
    apply sum_congr rfl
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have he := (before (w := w) (t := A+S) (hau.trans h1) (h2.trans_le hvb) (by omega)).not.mp (not_lt.mpr h1)
    change chunkExact T _ = _
    rw [show clip A S (target w n) = target w n-A by unfold clip; omega]
  rw [full, zero, Nat.add_zero, loc]
  apply Nat.ModEq.add_right
  rw [cutCountE_ok (B := B) (a := a) (b := u) (by omega)]
  exact Nat.ModEq.refl _
noncomputable def incrementExact (x y r A S T P N R : ℕ) : ℤ :=
  (pieceExact T (P &&& R) (x/r) (y/r+1) (y+1) A S : ℤ) -
   pieceExact T (N &&& R) (x/r) (y/r+1) (y+1) A S
theorem level_stepExact {x y r A S T P N R : ℕ} (hr : 1 ≤ r) (ht : Matches T A S r)
    (hy : y+1 ≤ 524286) (hS : S ≤ 524286) :
    level x y r (A+S) P N R ≡ level x y r A P N R + incrementExact x y r A S T P N R [ZMOD 0] := by
  have hle := Nat.div_le_self y r
  have hh (sg : ℕ) := pieceExact_ok (w := x/r) (B := sg &&& R) (a := y/r+1) (b := y+1)
    ht (Nat.zero_lt_succ _) (Nat.succ_le_succ hle) ((Nat.sub_le ..).trans hy) hS
  have h := ((Int.natCast_modEq_iff).mpr (hh P)).sub ((Int.natCast_modEq_iff).mpr (hh N))
  push_cast at h
  convert h using 1 <;> simp only [level, incrementExact, signTotal] <;> ring
noncomputable def sweepExact (x y A S P N : ℕ) : List ℕ → ℕ → ℕ → ℤ
  | [], _, _ => 0
  | p::ps,T,R =>
    let R' := nextR R y p
    let val := if 17 ≤ p then incrementExact x y p A S T P N R' else 0
    val + sweepExact x y A S P N ps (clr A T p (depthOf S p) S) R'
theorem sweep_stepExact {x y A S P N b : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hb : b ≤ y+1) (hy : y+1 ≤ 524286) (hS : S ≤ 524286) (ps : List ℕ) {a T : ℕ} (ha : 3 ≤ a)
    (hc : Covers a b ps) (ht : Matches T A S a) :
    total x y (A+S) P N PL ps ≡ total x y A P N PL ps +
      sweepExact x y A S P N ps T (prior y a PL) [ZMOD 0] := by
  induction ps generalizing a T with
  | nil => rfl
  | cons p ps ih =>
    have ⟨hs,he⟩ := hc
    have ⟨hp, hap,hpb⟩ := (he p).mp (by simp)
    have hlt := (List.pairwise_cons.mp hs).1
    have hgap (q : ℕ) (hqa : a ≤ q) (hqp : q < p) : ¬q.Prime := by
      intro hq
      have hmem := (he q).mpr ⟨hq,hqa,by omega⟩
      rcases List.mem_cons.mp hmem with h | h
      · omega
      · have := hlt q h; omega
    have hc' : Covers (p+1) b ps := by
      refine ⟨(List.pairwise_cons.mp hs).2, fun q => ?_⟩
      constructor
      · intro hq
        obtain ⟨hpr,_,hq'⟩ := (he q).mp (List.mem_cons_of_mem _ hq)
        exact ⟨hpr,hlt q hq,hq'⟩
      · rintro ⟨hpr,hle,hub⟩
        have := (he q).mpr ⟨hpr,by omega,hub⟩
        exact (List.mem_cons.mp this).resolve_left (by omega)
    have ht' := skip_spec ht (by omega) hap hgap
    have htail := ih (by omega : 3 ≤ p+1) hc' (clear_spec ht' hp (by omega))
    have hs' := level_stepExact (x := x) (y := y) (P := P) (N := N) (R := rough y p PL)
      (by omega : 1 ≤ p) ht' hy hS
    simp only [total, List.map_cons, List.sum_cons, sweepExact] at htail ⊢
    rw [gap hPL hap hgap, nextR_ok hPL hp (by omega)]
    rw [succ_prior] at htail
    by_cases h17 : 17 ≤ p
    · simp only [if_pos h17]
      exact (hs'.add htail).trans (by apply congrArg (fun z : ℤ => z % (0:ℤ)); ring)
    · simp only [if_neg h17, zero_add]
      exact htail
noncomputable def fastSweepExact (x y A S P N : ℕ) (ps : List ℕ) (T R : ℕ) : ℤ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℤ) (fun _ _ => 0)
    (fun p _ ih t mask =>
      if Nat.ble (Nat.div (Nat.div x p) (Nat.add (Nat.mul 2 A) 1)) p then 0 else
        let next := nextR mask y p
        (if 17 ≤ p then incrementExact x y p A S t P N next else 0) +
        ih (clr A t p (depthOf S p) S) next) ps T R
theorem fast_okExact {x y A S P N b : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hb : b ≤ y+1) (hy : y+1 ≤ 524286) (hS : S ≤ 524286) (ps : List ℕ) {a T : ℕ} (ha : 3 ≤ a)
    (hc : Covers a b ps) (ht : Matches T A S a) :
    fastSweepExact x y A S P N ps T (prior y a PL) ≡
      sweepExact x y A S P N ps T (prior y a PL) [ZMOD 0] := by
  induction ps generalizing a T with
  | nil => rfl
  | cons p ps ih =>
    have ⟨hs,he⟩ := hc
    have ⟨hp, hap,hpb⟩ := (he p).mp (by simp)
    have hlt := (List.pairwise_cons.mp hs).1
    have hgap (q : ℕ) (hqa : a ≤ q) (hqp : q < p) : ¬q.Prime := by
      intro hq
      rcases List.mem_cons.mp ((he q).mpr ⟨hq,hqa,by omega⟩) with h | h
      · omega
      · have := hlt q h; omega
    have hc' : Covers (p+1) b ps := by
      refine ⟨(List.pairwise_cons.mp hs).2, fun q => ?_⟩
      constructor
      · intro hq
        obtain ⟨hpr,_,hq'⟩ := (he q).mp (List.mem_cons_of_mem _ hq)
        exact ⟨hpr,hlt q hq,hq'⟩
      · rintro ⟨hpr,hle,hub⟩
        exact (List.mem_cons.mp ((he q).mpr ⟨hpr,by omega,hub⟩)).resolve_left (by omega)
    by_cases hf : x/p/(2*A+1) ≤ p
    · have heq := frozen_total (S := S) (P := P) (N := N) hPL hp.pos hf (p::ps) (fun r hr => by
        have hry := ((he r).mp hr).2.2
        rcases List.mem_cons.mp hr with rfl | h
        · omega
        · have := hlt r h; omega)
      have hsw := sweep_stepExact (P := P) (N := N) (x := x) hPL hb hy hS (p::ps) ha hc ht
      rw [heq] at hsw
      change (if Nat.ble (x/p/(2*A+1)) p then _ else _) ≡ _ [ZMOD 0]
      rw [Nat.ble_eq.mpr hf, if_pos rfl]
      exact Int.ModEq.add_left_cancel' (total x y A P N PL (p::ps)) (by simpa using hsw)
    · have ht' := skip_spec ht (by omega) hap hgap
      have hi := ih (by omega : 3 ≤ p+1) hc' (clear_spec ht' hp (by omega))
      rw [succ_prior] at hi
      change (if Nat.ble (x/p/(2*A+1)) p then _ else _) ≡ _ [ZMOD 0]
      rw [if_neg (fun h => hf (Nat.ble_eq.mp h))]
      simp only [sweepExact, gap hPL hap hgap, nextR_ok hPL hp (by omega)]
      exact hi.add_left _
noncomputable def blockValueExact (x y Re s A S : ℕ) : ℤ :=
  fastSweepExact x y A S (posMask y s (primes y)) (negMask y s (primes y))
    (primesIn (primes y) Re) (Nat.sub (Nat.pow 2 S) 1) (prior y 3 (primes y))
noncomputable def runExact (x y Re s S : ℕ) (n : ℕ) (A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (blockValueExact x y Re s a S) (ih (Nat.add a S))) n A
theorem chainExact {x y Re s S : ℕ} (hy0 : 177 ≤ y+1) (hy1 : y ≤ 31110)
    (hsort : (primes y).Pairwise (· < ·)) (hRe : Re ≤ y+1)
    (hS : S ≤ 524286) (n A : ℕ) :
    state x y Re s (A+n*S) ≡ state x y Re s A + runExact x y Re s S n A [ZMOD 0] := by
  induction n generalizing A with
  | zero => simp [runExact, Int.ModEq]
  | succ n ih =>
    have hPL := primes_ok hy0 hy1
    have h := sweep_stepExact (x := x) (A := A) (P := posMask y s (primes y)) (N := negMask y s (primes y)) hPL hRe (by omega) hS _ le_rfl
      (covers hPL hsort hRe) (initial A S)
    have hf : blockValueExact x y Re s A S ≡ sweepExact x y A S (posMask y s (primes y)) (negMask y s (primes y))
        (primesIn (primes y) Re) (Nat.sub (Nat.pow 2 S) 1) (prior y 3 (primes y)) [ZMOD 0] :=
      fast_okExact (P := posMask y s (primes y)) (N := negMask y s (primes y)) hPL hRe (by omega) hS _ le_rfl (covers hPL hsort hRe) (initial A S)
    have h' : state x y Re s (A+S) ≡ state x y Re s A + blockValueExact x y Re s A S [ZMOD 0] :=
      h.trans (hf.symm.add_left _)
    rw [show A+(n+1)*S = (A+S)+n*S by ring]
    change _ ≡ state x y Re s A + (blockValueExact x y Re s A S + runExact x y Re s S n (A+S)) [ZMOD 0]
    rw [← add_assoc]
    exact (ih (A+S)).trans (h'.add_right _)
/-- The original kernel popcount counts precisely the bits below the specified prefix. -/
theorem chunk_rank (mask length : ℕ) (bound : length ≤ 524286) :
    chunkExact mask length = W844MiddleSlice4_1.Slices.rank mask length := by
  by_cases hzero : length = 0
  · subst length
    simp [chunkExact, W844MiddleSlice4_1.Slices.rank]
  · have hb : Nat.beq length 0 = false := by
      cases h : Nat.beq length 0 with
      | false => rfl
      | true => exact False.elim (hzero (Nat.eq_of_beq_eq_true h))
    unfold chunkExact
    rw [hb]
    change H1P2E.ecnt (mask % 2^length) length = _
    rw [H1P2E.ecnt_spec (N := length) (Nat.mod_lt _ (Nat.two_pow_pos _)) bound le_rfl]
    unfold H2Pop.cntBits W844MiddleSlice4_1.Slices.rank
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_mod_two_pow,
      Bool.and_eq_true, decide_eq_true_eq]
    tauto

/-- Traverse increasing prefix lengths and count each newly exposed interval once. -/
noncomputable def pieceSlices (T B w a b A S : ℕ) : ℕ :=
  let u := cut w a b (A+S)
  let v := cut w a b A
  W844MiddleSlice4_1.Slices.weighted chunkExact 524286 T S (cutCountE B a u)
    (fun n => target w n - A) (ivalA B u v)

theorem pieceSlices_eq (T B w a b A S : ℕ) :
    pieceSlices T B w a b A S = pieceExact T B w a b A S := by
  let u := cut w a b (A+S)
  let v := cut w a b A
  let lengthOf := fun n => target w n - A
  let terms := ivalA B u v
  have swept := W844MiddleSlice4_1.Slices.weighted_correct chunkExact 524286 chunk_rank
    T S (cutCountE B a u) lengthOf terms
  have sumForm := congrArg (fun total : ℕ => cutCountE B a u * chunkExact T S + total)
    (H2Glue.lsum_eq (fun n => chunkExact T (lengthOf n)) terms).symm
  exact swept.trans sumForm

noncomputable def incrementSlices (x y r A S T P N R : ℕ) : ℤ :=
  (pieceSlices T (P &&& R) (x/r) (y/r+1) (y+1) A S : ℤ) -
    pieceSlices T (N &&& R) (x/r) (y/r+1) (y+1) A S

theorem incrementSlices_eq (x y r A S T P N R : ℕ) :
    incrementSlices x y r A S T P N R = incrementExact x y r A S T P N R := by
  simp only [incrementSlices, incrementExact, pieceSlices_eq]

noncomputable def fastSweepSlices (x y A S P N : ℕ) (ps : List ℕ) (T R : ℕ) : ℤ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℤ) (fun _ _ => 0)
    (fun p _ ih t mask =>
      if Nat.ble (Nat.div (Nat.div x p) (Nat.add (Nat.mul 2 A) 1)) p then 0 else
        let next := nextR mask y p
        (if 17 ≤ p then incrementSlices x y p A S t P N next else 0) +
        ih (clr A t p (depthOf S p) S) next) ps T R

theorem fastSweepSlices_eq (x y A S P N : ℕ) (ps : List ℕ) (T R : ℕ) :
    fastSweepSlices x y A S P N ps T R = fastSweepExact x y A S P N ps T R := by
  induction ps generalizing T R with
  | nil => rfl
  | cons p ps ih =>
    let next := nextR R y p
    let cleared := clr A T p (depthOf S p) S
    change (if Nat.ble (x / p / (2*A+1)) p then 0 else
        (if 17 ≤ p then incrementSlices x y p A S T P N next else 0) +
        fastSweepSlices x y A S P N ps cleared next) =
      (if Nat.ble (x / p / (2*A+1)) p then 0 else
        (if 17 ≤ p then incrementExact x y p A S T P N next else 0) +
        fastSweepExact x y A S P N ps cleared next)
    rw [incrementSlices_eq, ih]

end W844MiddleExact
end

section
open W844Order
open Finset H2MiddlePrune H2MiddleChain H2MiddleSweep H2MiddleTotal H2Masks H2TargetOrd H2Middle
namespace W844Large4
def PLm : ℕ := 73857956926286802594624444475430969391768524741673773564569271751060541199465138065989129875891502601544082338850077919557115700787553942461960972531581911808196352198022707403531001781155863788888076430218959529851957966319505088321321698253577613247521518315830564871013890845820176800189259823044607102072160990504139006894638000776454193768100186723461240567236137337173127438870081293012123196694385285279941108431094345959913849065132097514698505080807935039616615591754896987032204722988818412105025522435622998418395793180859573123135276027908576750966340652367444676118015283629893644732923571443198870239025679184293722602045948859555307605042873754264464180305253387310327063648625346113118187337615270426138245630897733174179463332646982211532448268392539996184933354851390758219822714187219804911068917024514161109630641602853426941429072515471482469971338753470792351203676419614481728728310123957567661707066878832407515140708695377081222576892592496832269508514382799749160374619880794618592480211191606178255287114687820496104647090382450066371850536153783971321861686121191767490631790929002828368029559698050402649339805660072830750902212713831091219334974935783899195106160630587869873758843550060177466176712374712737225812457145907309088742286301624700834708154828854369697380376680440967199197645727879896119457797270149058075350319320370717692585271774651281376902063315145308950041778871751266778069576956679332671227103203859463340282581356388973796750940317606862169413244776761772179348347503489462082987111551496331152903905946334307386806108621048308616625677562017458208106654987333765863353726128178623808828715124614492235651180608357970425202849998359324209858964470088222886655151008697428890885674237781393060399932858070817431630312620314447881424490522264507446483900240335988977484150895776937499162505500772424655027924355313050618693551459795379459304049427473118980813689084569935136886787818703529784575285178881774777482559408712661273298196587388694120913986308581844582260965065260399504739281484919791410501690513375599016321292704369823932750646384131251812497668606273838013643364019275978350786759195398823775220441227300211312588123846036122321526532638221495943053297401116539586065339938951815333468753799488282171287678385531189992626395619396552233327240565079590024934296162471562903061822662983904752623725011571443001679703677330964522248014208665156255885064003429844386711264256305444040362148859432235423406329709320997628381636627804396115170166157999143515812994720283282974537571264793024042577601401219223622359661292366756622618328936035999372336793099317042107981880490604082658102626928804619092757425963058233051539474592980997794783105826455987387096401777058880991908986076762494641776012996231147974410284389808459615095579323714064916244738140675423253242764211165390459515755642498924526447885068819534288783100476607290525013931236605931251009478829041142251663582007137056468311593864098326644547488109407538607751525957209768621256988330824724261610376714843441146554117872977693490414823177674967231478850306090614250376374723387542160555262154960819421189224512699510769125388822140819100706731992404426882048523810572621940966739736630408802805457836308478461227568321161372564991531268422406434833766991969973917697675059546502857825540483358215120813831245181860452941864018383458248739830098393331921999047966001069960482799594240835997222702231529993671327918968961945084883423930453980443757483732690772032827207249516082667794543415454660376354055688225609221852520983026028442189583713141640998044306278415236373387679950905004883536445398217526699263080937587543299544066390556264353373624297034367648112294760864848702911963944872500194379416747033754938162511593973609224448601985113289130463109768933489947595296790411694573860853443336003128939162806274215144054211260170295354972477540867379632559153893284924287327549008701124076687361628855595917237953847830933963471079992810052772383894031673784236400542778481792169734044793047126866507173837480946927382555875275774842410256262436544127846698593847185355578166314906304964610544073616990024481253261162282842922112096723506769013365491008487658210419532183109297206952706091962149243569189016581602013873854514604655052775964107506135304575759595852933142377707884238754987177696116655806876152647029920923384236946324711702966226691324580167259411332216465351197698048190860640186299895664229146329832042547242994517589956588712984490427997299473274425700648804366716606705099609611714187266061483964183564163176444974305082600674692225296146885092255245785178334864341069235783574794278730626981375615139576277522465248365624963161834971895232231773574326536506923790516588374595998609123705985771691700970228116883989436139974467711473810298087536362008801739712832164415450096400143441126618747353690048441093064099719981542425376715459473658833163015139040362045686130030423029199375804696014699853008120427022351719247834537637947631104335049511541486757035871627585432617971315665713584595470254042294870680841471987901845135237421810070630378076923942600933655524070174480716777745257202855468006545476369243249312393377880247210164556860054635532943214435344872502754002185897639729492480511705880450467359432679144073893787114612043650942066727600551415608627168614067014584714357084561082474527239087536008298443424064798795697716031631830065078629275320591882851724634297884751525624983241518953102969843177380350101731677975871161975096279819509206846729197116983819372128671216705257667127979227001948695029740675669527406235547666958312162958641071673930495622884534474323850090240996633007065662466420802452846687838315872155896570603071964865115566860450363545307974248404971591633402287888964149849979457027317556955654163211732991953353193768109113057737197484794833561299150561520906256860498689956464775576472040651676579777039256595230299099760756020750442011289437440010971530360604613309653092600861213195632432804130032107405002464491632226937551641223091420271641575018118758673584974482799350359721197746359525243750541004704393591675883195183637106127415875643355028954263451148268243082347099120276816194800475938351778411823671391046421903416456042057234840579379968545231123664332330171994241820297242672417111645595858126909263861885045541846179160672722007900402276710952295020867741848169754585837208314842262783736582890745020158596659583846852267839033309829831221625229946690131350834154502976560579761642380855033362492265278322748806041229478010503132377798093886527966965370689517385877089523237280072115105652329653158275736720226283256972132253341186302450996857991519583314626998163741154183166440274611674881321906639134666223477014612612757252157573696034042050566831117266668263007299353763434093807285029512158332032760438366047556120631602642970562355794232919017304355316193786185834617648737231091428669609092564161429202926022266340229849660316570186342103929448720386674598661072722845667729310697237081727098508062329892012961815068409793169999875357976768054178046106704144867213508155051388000275388194575264132403431272154374496094166041000972222638192867736698247941025487325757380806782497905144420834254422816428940659562302010813723054702644371430711573314214029846125304198255529374807117406473515243215185867946155466776366297784352585645148112776741940989397640235940614475688341269990450078173845149988176500046145158765555963569824998977389555924472534932570655762701673312921176536640833608038124430812177496981343673096407681421565886151804120094045807134098198953300278717636967581619818274300373222042399079924750071728820094550745460315901414981974155905896552909846190292810307766305294046546480822343683999072247787440367002801067050770732503396735693072177420632977292366519487958423254130089104568424499547764864479967428156181340184535671553394001090488977672455302199867037707241023740467180189391328277666732250453198105466125899599401821161560837492608929793608151894167546367813146795332549675685587073498198487685130939438605072844086235843554274166404418056925852473219851036567617731675460346200289227305927606888951315264699488990215341287920034891576065836212214687383265369422747586743702244545423775804600959103798523630387950726812525860121700996169756486505121352015308480059974897436465669662020632645218175795348829188067315733417547090593144231836840832092509919760901711472007340914055567088968596505877201766975230751059073993124416624270585997389284908184497625195266269104884141839275361832444064363603411119321999331028928100179607197341560444815304360126532535545221892570826259333403727149691172301564039666215797638438611330480387227758672636980560973519933712342405742290549137221815885797827635888239522136834603089674486910885311054029560474756025221008979429340956025452466975631009607192347818489286361373099648191092910424381590755454642424906040565075735212363223162566793996573976562329800990511067822340178099943501149380962006153303847852789455525692507464146402599673797776744178765638347145357538507682773880543674333297360970002110678232571242355214614661591681068511794770689679578906710490041875591635588243721204251714566534335803834526964947188068880035960971162897803837945092745039113688480520733592641247218325742412279721443728467120919145085634862203296722142944002146465790375699957986619343938
def NLm : ℕ := 117571579276726923777908179825046241177007811215049292239724140192155387620214471479641367848197409411305336573748483061934569663391869717873606155987923209296425298247009349505654119594832035052748454856620021740548303811261415516798089373222512971969496717403309235067111072960772254417810436124123742139070515147986037679022408128973027547237759858774956517936177834051008308988885860126297077180138948010684535162144461969253540685524972097172905558898027490715921756146036573267592149282873642499536181410236770021304225983596483391334298433420132902554795743626827331051719021262649538007643827308989446216779775445271611782146133889434442559845951820103475293992224442228655115619480567454404489787531499120620841613687157903354972060498444428153895371991626583282373933610355735216776203281162414760273101124793311667819140666200518394964525354849153158080064825997952954501935410531138334516085151561998664112789939038285745356445472489782579206333135156639789747827477550187352736195549364183248843244661003949087303973525669855017954059230194726314662239314103535423431076513412127218908713988659477102872203194079114159229661739297732976546140781579518305367383511888037764760139280781749533840022238148033531436286099876663905486904887024895646883994369792253428130566892423911490075361730661726789118341229266170714625095393263318057700508082406100118721816583616693764846601478240121565375685831668587620706530775893525508096834436416740411327445664055023847393963652601380476014934776259371526916867373096107615911053615060509768751830130093490875165036954769932240498551141732897809364539446814567881016915896720843500434616387341134542642454857288697533624449396164165186154372439906028962449418759967992857251553179601921717209678709026153918755756425091612141396218029599427767439728341816969953133242917385277634529670392915723273593312882667413638217940211509684700235187477630993982116776610967156165930402095807920763867820698533840539727117605847063452451353256602552365251703043622179479104594490406199567897349856018449028034925490332562408019370184476838409951195973663199179380856731184541108576021759619506754636138176383349740623615881317114801793276038410076655371983781605500569740647344458654115441680006077766597332575536428074604659056024203786176912942938899163725043204596156822224903160212591653082775513907491360837854892227102761554523569989112109525477613534343796660813887087155290358208122383522234825412677552242220824771113470660621352793290881235790613643631975971970969331317619224387696925960040965349803259883259519993503662303862315160761046175135565328127072595286464799604123338521713035301978543003341981692898390126352118425030565052198848427403892511183478539111013559954219352331651392465599926209708285071139961326764791884148124454791368665922614072152850662012284045222348507143919545590520147131354760601110350789479569946517319102790798627567381216433816589920487375071432788944901401422373996996267789690631192596213929646335927619514632635453807967126376727334539217243447027830627872359733861571125773771337217997083348394595400100550381030070267715180991440517510105117884701254991124969578724536102155681151153902556098679489426523700942203868986374261109451237414156446603877530404726910422993927028862581074201159108820608463965992696206323350264539070318826919962139714082981307774770223582341568639456648349615450693785425384168995802744797359835671004518858082776997695009276014836596807993045464548313517195042781406471521616700555347512110916189590026224515721513464054972933623454830382369393835258602075616098684895461215051015822326872584970116761757420674811352669493402777429642808827693811131910159082185251376811962536791822094581735770353788423162677361024773199148019711638701571901961383451889438846343038816397686959122424700460712889408431541033992608649744727890441028278361111565828772972669913523331280981574989260348689523956731082159234136968358224816816737495607563110741895212183261794440824892385649009361469271247435599400003520719463486222578850882162694774265580348094362101206329732244070640887271724493856421882396485688589951644946452552337355411587492744993563624747247182430653480354919123295239747430555181717032533763391930017535686464830134648050934514732004065839945081636972836476280884192127548170226162363677673066908032882181936830808648508730199122364184920392127262423880394301571555835778403254196699746530411245766711043196264138165087153506837846145111338183251808702716384123599870301236087139381397111139675467608769277485186402962230186678947842075106474958019542599982670004804133826855955241254935349233787450930650662916718295083141721260456627366975897859919148956884844489331430994234235778307162532771570814461202035875378010268886583152546098021597639685012461035706881820286512415547859321632972600805734334089687045065297642676267250034385551655482180298724068975711662556520250872587747338871640637273796319745921161504790176887209423197576719886133811263632635297907383391913329705424204806541937017488928257788910508394149928998482444635725060265861745287426203788491453732401187342534070128632631668309160707019808066372172621343943526330254286906651163563558866908510817483509816026382882793979677232811477507071348849983925239533627429964778276467480738978307644005745110786203601012412918986217330338363734031980566402346414741366151519966804530598651759952704359289325690479386138473165816431464489063760108584277313746832537322631554916559991339812170679223577558054495957335516960314128775684002769152212835397118470077177285284726041022351213387087324021189102631154282051045429129935320536926976587142291654654274769316241957763724656211094502453210223071840366985435077578830219880750355740127049479298278006735282408186580079839935729860315121523566163612261140217729332110620708680725677038600743831518593551711170900864061148907469862034700522190948599066911583908748396982338566136772331053285209642607113980708520966853691072542187524431153282301557828345445179487013773108739095180739040413994122805843065656748718609190695373253360747082162845276561016646367696258778230951838830833242985894904241279119747799147477730839690169445412077704296847505791537806714199396692197790977894329835596452903739051339987833424701071314770733810838863981736887003643996891580458183577643611925701941850955946793003248247782766924920600797455152589959613973134885472305184963697038611845207033372525925827474943248355364865703939407412722818314352327448190918521018934908327702578416787093595466062425862871306535355405328406038178103384174600814075296047349826524668145559211765442622064758960213017816522928445494761076875057829003981231955257306438220038919959418078048980879001030618268580759472577253764578962574310530498654335346685163775755500265062652361765981560614720928958040634950892319238896248530824460254048829055726557846682869062015237147129982900045846490685800318627449841430291755021818395214296380523375438641804424689755081687451655221891124125222753893782037077314190645890140113583523224949451639501131827250976086992825335998889435067918751652946590323799218825021435015571390860181405070288768757230634495086794562614580708976716795975587099718203715321242971549503313420352381958065997119185125268737809721335274067487347271942729475612212948111479118396927928991421128684926912006311256567991225644887748590894792528882594155751436585835744102946887981385590098699113156174213142654775999673681936455021672927035278855525675127889543990441705303430685136099482027405269945358739091640818577071818101485780654462859925808717735155437898936911928367587347257995582147362879599224368221817305575185966775135100471302529217881906781744696093930012335527678452743292525293546647823711712058596967462809027856269161748190742873382541980578060150040601936900006197678740029391979900041463578237610555037614983283425245568496280021795602397500065888409329854388738031670245886194409990905895405516618312559434303086103933594231646199629783227321377882781877909949828790396348641602400477490573604248513742833986451706518498038986585402559039009968539656347903888847613275457989021853921535934157882673861716733155757598698832477552669406714993401384721201351420948899143827473861276012816620332689126676098521434176347669251323631104715212002633289143485380771336308692193939766487807228729824612733307363485949656942206946347165456872569831882170031097619667504423758699653573053738666458136643779514501371132760524288309063293030601839633333837056970711012643044248132413277015952237001177579018653841373559846167603238606963573158797868941122230910351229107878495685521011928341187310323095264365486536059110314237231925462969229246511863558609222176820034298495490668797794565710968631546922600852814746398204193117150358994995879979220525891935533445162128286587813924449140740466052619550725857035475003550542317401219600747974374231242818163303416691389809528733538617442548107698436920293937258285262483742052924351300527990245262047619748213541130755074334947567046282162549451681171558051927019314540754090248038553321968656333903326388916615650028960542786807625319808329205630757160328491377553470429960652586280158879437076505838963638745953693744421570839485706485905586898716364644754252677274863418695704889470071746517974323831233564524544587679099456361925707590665428570244526692051577154971820
def RLm : ℕ := 73633229273507100180524046410189785248333565773901791462917659797821827283351746120501348881178138973801890206580006277931181532225143457280679717145532771950278237240107420205268732184515979402683714714201633961306112823831723272079021211530545719694154552461866424323444805180174927925197662417085095590025748196690820562737859963880677212639713643709851396312750868398923508553788610829177814689477245132695613162040521665021739394582159922351095765329282143693657996912330179159454058441064132686169803840796692398457496008290946952284196604347190487044290058515496098372106858611593461258843481793802318705420370825241381236037996788707121175166981322667693293227919993443767541604788397637398798023988971973863919928634642629079939020940785502178019030692932691792161892140966737352280510187354739850667113640865771376468673451361471961016191861593661391805362531950286378848465472200360069543197229925310797184917611236625185889286449237445958872354734504613496386100373468091657123942268639353849231141337250936189434706402137152394107551492379201858559308575975975126398153420454935187918880233144178863109119035551204597671213276902390469678534902059474253895114657200976927860496904731111034324926758395520693096832408935653318216143128421237587096319546303494292640568637909258715646892945437583235836577671285246020925566205834949129458513479088191232535971305378506251295857546810658925715437153271779165504404488317706774991386188637043776243959070086205623385414656795748642793544677790267858543599692976033683227699651600184598258353216315965356840124099833640833450499847121790378710962248999231818826061770638884414169514408232667509911003922167610442761753685956061264393531252678864379958627788210837054822981286433339972938164415187877476228717308901167375370425853082151691007885336717692313936340610881776154927169650146818712296872003969368642291272242947695188738069167052255696758587502569260988751112311868995540758069214243330906474551101768823793270896991595798461859224719027864183276587576871478569821420697402476250655503391610999970903996447402410998322680598359460239697012177050270798915171058089149209781051681265886248243249389637499470217391212838138866596786102797462087683629959020135913099429522906440291505544594498677330863738124097348188453657430920481362020255503989745791021095336628958866408724563914351294734114489738644961396623997465075336714008302256092855451041894663335512802923392010782753420479210713133914126445317514225678020347226111570799834140168161201767901059038201221272684363094468445627406806348300009459004182042651650329741774954153630797034267239374944884520828524612261081776283612046409358888680382856332490597589589996666958096424785824726871829397372507069107736812926884056676028600949162193570553338145893711609535762180361353257735274026355754836879846668937463146875433446438136456805725588414603967410394679735436989064996695989453717864681265513430198786932962532541378264699854278020281621854189381855928092025329828262535469091774237088128336837567417577491562127050969111338362729717574503707135684076849402059872854403752387667855216677987418875125916101481518617248514662584754927246497021013001315544380016590855687148823136951072733123111892022927559438518260769086925589633027130334429807602974361492579796855465662082043672924022466872775400933683918263945488418638943689437227082162468389128627621547703891293660321214282126722629260624673965683772661320119841640692597913055001754103400960983769815937375041481722438314178380250824263705587830899107069414855851340134822558760186580504296562494065252781436622726780997193258765661667939019963653440984211118026497005682015065574673505950839981701687516742902169666810004165872392996566850060607664339623346111064957784071889530454243228582979979807919790885417097640884681400598390711032684989441723647764184498088133494249224847657981174485333695478630837897863230220109374819634921986645456734086590128391206056120259250924750493843711510193765605519465807766250935679471493023665392825868654066983799046614996261032158759986226300230661755395849261987654021623347028361968923412676733474620438666812059833049632406615443037957913914401371795907213550787996765982388162241565341659867117537722412790945262195737486856793818928540866034140887791493062200420365945570054349097299217846723481766886351108191987163806633856909016834248313344135072256764903639417411402947062755426174868089494451004045139989936300506217914717241581667109906839435878831462776821784868428756325484064682771271473851340035254091401579521336503002763864848713148101216378255694536815226685789200291039173323110761108052267947998887132912491544449820179685761521274213228806305246932632817077279591880949171302066672294028442453390649502946905312591072164993134001457717414955834116495322296176046704273618885948043626707362496164259867389301447202622289361376166375585395797998748351844529275428487644360323098952720722318741564503834749426356841201447451111702182002691692094264874445067711260768747686493735036565840256022150732300491159317431353817046557095473667311388002412452967030766784450611109286437235618848513620505171875356799543364376001103200318149587988040780933625788059816396220673029242674501702147106064060843277680587861909107324599539481431063914485823776275293129949494495547302583297545082621486859686759777336188387653149308920453318676656457405968557148444466234030270368001948663018749120464333835262323715675232515525969677793460239060845692907658066267323928085133569224955636950276872870018840814424798888139440394412039059768606222036251056043466806817956022477084533262901726410061863580539294130485294832097339501143774484164513502728910171514198349714010214443886572578734116109851629517965419411411951838634748156999713160962334619123755161375857028052958181856083168573673961445068666581180886773725405855143927449820540169690799286809382089686218457581863904602813841255766850394639603195740655969368148398656352164139429656607310227322846406072532245082364696253028880723138578847713763858920474340646076198057353675092521182228895296269432893939154887041307164837437035596175972756170818606597513425985590126891717796351268905520267500383703086176931771497891192183881073573857747095499555514724099982799252436517313033565290912516638126430358879080799961740546094831569828128825246805021071669653135350228816643718896668647247220520601854996420813542791947778977483242246141882059912524016681635980160941324074890584666503246600691204973562707897290249222894595860742441946331598529818419962215987346646536799840909073601137195974847043720632937448072680556533928360130125140966276197266940795536016723563711010735107456153983670737858544255072003895063422454066442362622322035144453565023719998376967372839570221309920215663577018236871351433864833560773105114734663281433439227033551898765139267039552570100816870711396007113570031521127815422694676732143041579975759839550276573799819096111290855494792717756717810954005340022043590075326791801757881780450890921890312897514038621699538459877076218029920648591751240322387472062507616327613346464054794580902880529578970978431388487601370888846517182665623434575170624794624455432656683772457907427458317287809415551746604908275648018955877826997124905151249792018216126711131625227948317183967734041706162420380573131777137937480000924618675902285046467592903661534992477655315055200361994618473684150183422887840523828634601614696388064314294233311165488201638903411454044461636514241986316035668131896670296002889065275177101242875616472295742467938818103040374500286554176271621160625366265930767877916759646093565527067929798408598584543472658442392593081275626626568786234726820054737724358391758146564721456752352279011211627620060146359318456301334988093004325305876523812598945636650975076192839265644169548227975304173561735042838786708382903671046496560082766632727581275118752630406943524965267219994344627447315863052990310524358651822541827404205908023284248912092520047324156252452354212101288685087460577019384007391238935791461642418062593738808657605081438286534714343344504492267121592584931988236502642787073649018785187063618216375654234153528616754269223534639542648758111140585468689402740426109965481191572199845659760716578739266192864388679832003724963580244061032197644296369895653743441255893212602205026025793005760321864877382649002460116512650909974742822974403001460394122621029626273784515645627346601542797602207951075178505052760784495292831014678785973867910796901130382658824454398458172539659567179677673388078390271183900534276296131812773246258029188119511210844454471267399452148451039961638413001168772939924152738525333266719489971250101556659913482423773346651067122994172954866472249720471359961279083307834932247425941001067332825069026097862628237938277734800292605261878450247268887983245668207554522283935044718139172168423948772410056508955689134373334835786993467529117156159836588777672033937925572848478978006248106241293449340485185497376971185491954391863565011144750016339473775854560414685542571870958064951375404329683401818896891732853398733766340175701114492728371957477781704175163125146744571413671136492315594461747962448881402040599920843427622282235200345598785431965784380703070589724156651189128483850051623303685594364125600670594625717013385695507938648053499423018669055165762877696682
def MLm : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341]
set_option maxRecDepth 200000 in
theorem PLm_eq : PLm = posMask 31110 175 (primes 31110) := by decide +kernel
set_option maxRecDepth 200000 in
theorem NLm_eq : NLm = negMask 31110 175 (primes 31110) := by decide +kernel
set_option maxRecDepth 200000 in
theorem RLm_eq : RLm = prior 31110 3 (primes 31110) := by decide +kernel
set_option maxRecDepth 200000 in
theorem MLm_eq : MLm = primesIn (primes 31110) 2343 := by decide +kernel
noncomputable def blockL (A S : ℕ) : ℤ :=
  W844MiddleExact.fastSweepSlices 30110134441897 31110 A S PLm NLm MLm (Nat.sub (Nat.pow 2 S) 1) RLm
noncomputable def runL (S n A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (blockL a S) (ih (Nat.add a S))) n A
theorem runL_eq (S n A : ℕ) : runL S n A = W844MiddleExact.runExact 30110134441897 31110 2343 175 S n A := by
  have hb : ∀ a, blockL a S = W844MiddleExact.blockValueExact 30110134441897 31110 2343 175 a S := by
    intro a
    unfold blockL W844MiddleExact.blockValueExact
    rw [W844MiddleExact.fastSweepSlices_eq, PLm_eq, NLm_eq, MLm_eq, RLm_eq]
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    show Int.add (blockL A S) (runL S n (Nat.add A S)) =
      Int.add (W844MiddleExact.blockValueExact 30110134441897 31110 2343 175 A S)
        (W844MiddleExact.runExact 30110134441897 31110 2343 175 S n (Nat.add A S))
    rw [hb, ih]
abbrev At (A : ℕ) (v : ℤ) := state 30110134441897 31110 2343 175 A = v
theorem beginState : At 0 0 := start _ _ _ _
theorem midAdvance {A : ℕ} (S n : ℕ) {before after : ℤ} (delta : ℤ) (h : At A before)
    (hS : S ≤ 524286 := by decide)
    (he : runL S n A = delta := by set_option maxRecDepth 200000 in decide +kernel)
    (hadd : before + delta = after := by decide) : At (A+n*S) after := by
  have hstep := W844MiddleExact.chainExact (x := 30110134441897) (y := 31110) (Re := 2343) (s := 175)
    (by decide) (by decide) sorted31110 (by decide) hS n A
  have eqStep : state 30110134441897 31110 2343 175 (A+n*S) =
      state 30110134441897 31110 2343 175 A + W844MiddleExact.runExact 30110134441897 31110 2343 175 S n A := by
    exact Int.modEq_zero_iff.mp hstep
  exact eqStep.trans (by rw [← runL_eq, he, h, hadd])
end W844Large4
end

section
open Finset ArithmeticFunction H2Masks H2MiddleRange H2MiddleTotal H2MiddleSweep
open H2MiddleChain H2TargetOrd H2SegT H2Count

namespace PublicPrefix

noncomputable def entries (y r : ℕ) (z : ℤ) : Finset ℕ :=
  (Ico (y / r + 1) (y + 1)).filter
    (fun j => (Squarefree j ∧ moebius j = z) ∧ ∀ q ∈ j.primeFactors, r < q)

noncomputable def signed (x y r A : ℕ) (z : ℤ) : ℕ :=
  ∑ j ∈ entries y r z, ((range (min ((x / r / j + 1) / 2) A)).filter
    (fun i => ∀ m < r, 2 ≤ m → ¬ m ∣ (2 * i + 1))).card

noncomputable def part (x y Re A : ℕ) : ℤ :=
  ∑ p ∈ (Ico 17 Re).filter Nat.Prime, ((signed x y p A 1 : ℤ) - signed x y p A (-1))

theorem rough_iff {y r n : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (h1 : 1 ≤ n) (hn : n ≤ y) :
    (rough y r PL).testBit n = true ↔ ∀ q ∈ n.primeFactors, r < q := by
  have hpos : ∀ p ∈ PL.filter (· ≤ r), 0 < p := fun p hp =>
    ((hPL.mem p).mp (List.mem_filter.mp hp).1).1.pos
  unfold rough
  rw [testBit_roughMask (by omega) hpos]
  constructor
  · intro h q hq
    by_contra hc
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hqy : q ≤ y := le_trans (Nat.le_of_dvd (by omega) hqd) hn
    exact h q (List.mem_filter.mpr ⟨(hPL.mem q).mpr ⟨hqp, hqy⟩, by simp; omega⟩) hqd
  · intro h p hp hpd
    obtain ⟨hpl, hpr⟩ := List.mem_filter.mp hp
    have hpp := ((hPL.mem p).mp hpl).1
    have := h p (Nat.mem_primeFactors.mpr ⟨hpp, hpd, by omega⟩)
    simp at hpr; omega

theorem sign_eq {x y r A mask : ℕ} {z : ℤ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hsign : ∀ j ≤ y, mask.testBit j = true ↔ 1 ≤ j ∧ Squarefree j ∧ moebius j = z) :
    signTotal x y r A mask (rough y r PL) = signed x y r A z := by
  have hset : bits (mask &&& rough y r PL) (y / r + 1) (y + 1) = entries y r z := by
    ext j
    by_cases hb : j ∈ Ico (y / r + 1) (y + 1)
    · obtain ⟨hlo, hhi⟩ := mem_Ico.mp hb
      have h1 : 1 ≤ j := (Nat.succ_le_succ (Nat.zero_le (y / r))).trans hlo
      have h2 : j ≤ y := by omega
      simp only [bits, entries, mem_filter, hb, true_and, Nat.testBit_and, Bool.and_eq_true,
        hsign j h2, rough_iff (r := r) hPL h1 h2, h1, true_and]
    · simp [bits, entries, hb]
  unfold signTotal prefixTotal signed
  rw [hset] <;> rfl

theorem part_eq_state (x y Re s A : ℕ) (hy0 : 177 ≤ y + 1) (hy1 : y ≤ 31110)
    (hRe : Re ≤ y + 1) (hs : ∀ m, m * m < y + 1 → m < s + 2) :
    part x y Re A = state x y Re s A := by
  let l := primesIn (primes y) Re
  have hPL := primes_ok hy0 hy1
  have hl (p : ℕ) : p ∈ l ↔ (p.Prime ∧ p ≤ y) ∧ 3 ≤ p ∧ p < Re := by
    simp [l,primesIn,hPL.mem]
  have he : (Ico 17 Re).filter Nat.Prime = l.toFinset.filter (fun p => 17 ≤ p) := by
    ext p
    simp only [mem_filter,mem_Ico,List.mem_toFinset,hl]
    constructor
    · rintro ⟨⟨h1,h2⟩,hp⟩; exact ⟨⟨⟨hp,by omega⟩,by omega,h2⟩,h1⟩
    · rintro ⟨⟨⟨hp,_⟩,_,h2⟩,h1⟩; exact ⟨⟨h1,h2⟩,hp⟩
  unfold part
  rw [he, sum_filter]
  unfold state total
  have hn : (primesIn (primes y) Re).Nodup := hPL.nodup.filter _
  rw [← List.sum_toFinset _ hn]
  apply sum_congr rfl
  intro p hp
  by_cases h : 17 ≤ p
  · simp only [if_pos h, level]
    rw [sign_eq (mask := posMask y s (primes y)) (z := (1 : ℤ)) hPL
          (fun j hj => testBit_posMask hPL hs hj),
        sign_eq (mask := negMask y s (primes y)) (z := (-1 : ℤ)) hPL
          (fun j hj => testBit_negMask hPL hs hj)]
  · simp [h]

end PublicPrefix
end

end W844MiddleSlice4_1
end

section
/-!
# Reuse sieve data across consecutive W844 segments of the same width

The complementary periodic pattern is the one in @tushargupta-hy's segmented sieve.
The W844 endpoint masks and the special-leaf ordering are unchanged. Each prepared row
contains the values that depend on the prime and the shared width. The starting offset
is supplied only when the segment is evaluated.
-/

namespace W844MiddleSlice4_1.Prepared

open H2Seg H2Demo H2MiddleSweep W844MiddleExact

structure PrimeRow where
  prime : ℕ
  quotient : ℕ
  lower : ℕ
  pattern : ℕ
  positive : ℕ
  negative : ℕ

/-- Prepare the two rough masks and the alignment-independent composite mask. -/
def rows (x y S P N : ℕ) : List ℕ → ℕ → List PrimeRow
  | [], _ => []
  | p :: ps, rough =>
    let next := nextR rough y p
    let row : PrimeRow :=
      ⟨p, x / p, y / p + 1, cpat p (depthOf S p) (S + p), P &&& next, N &&& next⟩
    row :: rows x y S P N ps next

/-- Evaluate one segment using the common prime rows. -/
noncomputable def evaluate (y A S : ℕ) : List PrimeRow → ℕ → ℤ
  | [], _ => 0
  | row :: rest, mask =>
    if Nat.ble (row.quotient / (2 * A + 1)) row.prime then 0 else
      let part := if 17 ≤ row.prime then
        (pieceSlices mask row.positive row.quotient row.lower (y + 1) A S : ℤ)
        - pieceSlices mask row.negative row.quotient row.lower (y + 1) A S
        else 0
      let phase := (A + (row.prime + 1) / 2) % row.prime
      part + evaluate y A S rest (mask &&& (row.pattern >>> phase))

theorem evaluate_eq (x y A S P N : ℕ) (ps : List ℕ) (rough mask : ℕ) :
    evaluate y A S (rows x y S P N ps rough) mask =
      fastSweepSlices x y A S P N ps mask rough := by
  induction ps generalizing rough mask with
  | nil => rfl
  | cons p ps ih =>
    let next := nextR rough y p
    let cleared := clr A mask p (depthOf S p) S
    change (if Nat.ble (x / p / (2 * A + 1)) p then 0 else
        (if 17 ≤ p then incrementSlices x y p A S mask P N next else 0) +
          evaluate y A S (rows x y S P N ps next) cleared) =
      (if Nat.ble (x / p / (2 * A + 1)) p then 0 else
        (if 17 ≤ p then incrementSlices x y p A S mask P N next else 0) +
          fastSweepSlices x y A S P N ps cleared next)
    rw [ih]

/-- All segments in this run share the same prepared data and initial all-ones mask. -/
noncomputable def many (y S : ℕ) (shared : List PrimeRow) (initial : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n + 1, A => evaluate y A S shared initial + many y S shared initial n (A + S)

open W844Large4

noncomputable def run (S n A : ℕ) : ℤ :=
  many 31110 S (rows 30110134441897 31110 S PLm NLm MLm RLm) (2 ^ S - 1) n A

theorem run_eq (S n A : ℕ) : run S n A = runL S n A := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    change evaluate 31110 A S (rows 30110134441897 31110 S PLm NLm MLm RLm) (2 ^ S - 1) +
      run S n (A + S) = blockL A S + runL S n (A + S)
    rw [evaluate_eq, ih] <;> rfl

end W844MiddleSlice4_1.Prepared
end

section
namespace W844MiddleSlice4_1.Joined

open H2MiddleRange H2EasyI W844MiddleExact Prepared

/-- Combine the two sign masks already cached in this prepared prime row. -/
noncomputable def piece (mask positive negative w a b A S : ℕ) : ℤ :=
  let u := cut w a b (A+S)
  let v := cut w a b A
  let project := fun n => target w n - A
  W844.JoinedSlices.joined chunkExact 524286 mask S
    ((cutCountE positive a u : ℤ) - cutCountE negative a u)
    ((ivalA positive u v).reverse.map project) ((ivalA negative u v).reverse.map project)

theorem piece_eq (mask positive negative w a b A S : ℕ) :
    piece mask positive negative w a b A S =
      (pieceSlices mask positive w a b A S : ℤ) - pieceSlices mask negative w a b A S := by
  unfold piece pieceSlices
  have spec (m n : ℕ) (bound : n ≤ 524286) :
      chunkExact m n = W844.PrefixSlices.rank m n := chunk_rank m n bound
  let u := cut w a b (A+S)
  let v := cut w a b A
  have transported := W844.JoinedSlices.joined_weighted chunkExact 524286 spec mask S
    (cutCountE positive a u) (cutCountE negative a u) (fun n => target w n - A)
    (ivalA positive u v) (ivalA negative u v) (chunkExact_zero mask)
  simp only [W844.PrefixSlices.weighted_correct chunkExact 524286 spec] at transported
  simp only [W844MiddleSlice4_1.Slices.weighted_correct chunkExact 524286 chunk_rank]
  exact transported

noncomputable def evaluate (y A S : ℕ) : List PrimeRow → ℕ → ℤ
  | [], _ => 0
  | row :: rest, mask =>
    if Nat.ble (row.quotient / (2*A+1)) row.prime then 0 else
      let part := if 17 ≤ row.prime then
        piece mask row.positive row.negative row.quotient row.lower (y+1) A S else 0
      let phase := (A + (row.prime+1)/2) % row.prime
      part + evaluate y A S rest (mask &&& (row.pattern >>> phase))

theorem evaluate_eq (y A S : ℕ) (rows : List PrimeRow) (mask : ℕ) :
    evaluate y A S rows mask = Prepared.evaluate y A S rows mask := by
  induction rows generalizing mask with
  | nil => rfl
  | cons row rest ih => simp only [evaluate, Prepared.evaluate, piece_eq, ih]

noncomputable def many (y S : ℕ) (rows : List PrimeRow) (initial : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n+1, A => evaluate y A S rows initial + many y S rows initial n (A+S)

theorem many_eq (y S : ℕ) (rows : List PrimeRow) (initial n A : ℕ) :
    many y S rows initial n A = Prepared.many y S rows initial n A := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih => simp only [many, Prepared.many, evaluate_eq, ih]

open W844Large4

noncomputable def run (S n A : ℕ) : ℤ :=
  many 31110 S (Prepared.rows 30110134441897 31110 S PLm NLm MLm RLm) (2^S-1) n A

theorem run_eq (S n A : ℕ) : run S n A = runL S n A := by
  unfold run
  rw [many_eq]
  exact Prepared.run_eq S n A

end W844MiddleSlice4_1.Joined
end

namespace W844MiddleSlice4_1.SegmentSplit
open H2Seg H2Demo H2MiddleSweep

structure Result where
  rough : ℕ
  mask : ℕ
  total : ℤ
  stopped : Bool
deriving DecidableEq

noncomputable def block (x y A S P N : ℕ) : List ℕ → ℕ → ℕ → Result
  | [], rough, mask => ⟨rough, mask, 0, false⟩
  | p :: rest, rough, mask =>
    let w := x / p
    if Nat.ble (w / (2*A+1)) p then ⟨rough, mask, 0, true⟩ else
    let next := nextR rough y p
    let positive := P &&& next
    let negative := N &&& next
    let phase := (A + (p+1)/2) % p
    let kept := mask &&& (cpat p (depthOf S p) (S+p) >>> phase)
    let contribution := if 17 ≤ p then
      Joined.piece mask positive negative w (y/p+1) (y+1) A S else 0
    let following := block x y A S P N rest next kept
    ⟨following.rough, following.mask, contribution + following.total, following.stopped⟩

theorem append_block (x y A S P N : ℕ) (ps qs : List ℕ) (r m : ℕ) :
    Joined.evaluate y A S (Prepared.rows x y S P N (ps ++ qs) r) m =
      let result := block x y A S P N ps r m
      result.total + if result.stopped then 0 else
        Joined.evaluate y A S (Prepared.rows x y S P N qs result.rough) result.mask := by
  induction ps generalizing r m with
  | nil => simp [block]
  | cons p ps ih =>
    simp only [List.cons_append, Prepared.rows, Joined.evaluate, block]
    split
    · simp_all
    · simp_all [Int.add_assoc]

theorem continue_block (x y A S P N : ℕ) (ps qs : List ℕ) (r m nr nm : ℕ)
    (v : ℤ) (h : block x y A S P N ps r m = ⟨nr, nm, v, false⟩) :
    Joined.evaluate y A S (Prepared.rows x y S P N (ps ++ qs) r) m =
      v + Joined.evaluate y A S (Prepared.rows x y S P N qs nr) nm := by
  rw [append_block, h]
  rfl

theorem block_append (x y A S P N : Nat) (ps qs : List Nat) (r m : Nat) :
    block x y A S P N (ps ++ qs) r m =
      let left := block x y A S P N ps r m
      if left.stopped then left else
        let right := block x y A S P N qs left.rough left.mask
        {right with total := left.total + right.total} := by
  induction ps generalizing r m with
  | nil => simp [block]
  | cons p ps ih =>
    simp only [List.cons_append, block]
    split
    · rfl
    · rw [ih]
      generalize block x y A S P N ps _ _ = left
      rcases left with ⟨rough, mask, value, stopped⟩
      cases stopped <;> simp [Int.add_assoc]

theorem block_join (x y A S P N : Nat) (ps qs : List Nat)
    (r0 m0 r1 m1 r2 m2 : Nat) (v1 v2 : Int)
    (first : block x y A S P N ps r0 m0 = ⟨r1,m1,v1,false⟩)
    (last : block x y A S P N qs r1 m1 = ⟨r2,m2,v2,false⟩) :
    block x y A S P N (ps ++ qs) r0 m0 = ⟨r2,m2,v1+v2,false⟩ := by
  rw [block_append, first]
  simpa only [Bool.false_eq_true, ↓reduceIte] using
    congrArg (fun t : Result => {t with total := v1 + t.total}) last

end W844MiddleSlice4_1.SegmentSplit

namespace W844MiddleSlice4_1.RowCertificate
open W844Large4 Prepared Joined SegmentSplit

private def removedBits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, code => (1 <<< (code % 32768)) + removedBits n (code / 32768)

private def intermediateRough (primes : List Nat) (r : Nat) : Nat :=
  primes.foldl (fun prev prime => H2MiddleSweep.nextR prev 31110 prime) r

private def intermediateMask (A : Nat) (primes : List Nat) (m : Nat) : Nat :=
  primes.foldl (fun prev prime =>
    let phase := (A + (prime + 1)/2) % prime
    prev &&& (H2Seg.cpat prime (H2Demo.depthOf 32768 prime) (32768+prime) >>> phase)) m


private def g0 : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227]

private def rough1 : ℕ := 0x8028020800800820008200000008208000020220800008000200200a00828028020020208000020200820000000800208820200208020020820800000000200020000a20008020020200228000028000200008800000800a00000800008200008820800200000a00820020000800808200820020200000a20008220820a00008008008000200028000020800000800800008220000000028208800800220008000800200000028200200008200000000800a08000020220000800800820228000000208800000200008020000200820208008028028800008000808208000808200800020000808008020028200800820800208020a08000020000020008800000208a20200000008000200200020820020200000808808000820000220800220000800828000020800808200800020a20208008828008820800828008028220000220008200020008000808220000a08020800000000a00000008028020208a00000000000200808020000a00008008000000800a00a00820020020800008808000220008000820208a00000a00020200800000008800008820208828008208800a08a20000000220a00020000208000800208000000a00000008028028000200000828000020200208800028020000000820000020200000008000a20800820028000000800208008000000008000800028800800220828000800800208000208200000828800008200008028028000a00200820020200200008200008000020a08228028208a00200000820208000000208000200220000800000200220200800008020020808200808208000800200808000220200220000008a00a00200800020800208208020200200000828808000800000020020020220008a00020020000808828008200800200020800028200000800028200000808800820200020008020008208020008820020020a00208a00020000220008000000000000a08220808000800a00008000208020208800020028a00000000020208820200800000020800a08020800008220800200800200020000228000200000200a08800200800008a00800020020000808820000200200820020008800200020000020020808208008000000808008000200000800008800208020200800020220000008800028208000800828008000020200200000000200000008808020800008200028020000800220020228820808208020020800208800820200220800200000020020a00820808220020000028808200200200020820208a00000800000028020a08000000228800208820020008a20200a08000020020000020008008000800200008000000a00200008208200800228008020000800000800020a20200020808000800800200008008200808a20028028220808020000200a00008200020008200000208028200000000208800008820200008028008220200a08008020000808a00028200000000028800020a00800008020000a00200020820200000200208020028000208000000008800808a28008008000200000000220000800a20800220800a00028008208800800a08800200820800200020000820200008000200200808808028000220008800800208020800a00800200200008020020028000000228028028020208a00000020a20008828820008000000020008008220808a00000008200008a20000000820200000800008200800028808020820208800020008200200000828000000808a28020000a00008800808020200008a00808200020200000000028000200028008228800800a00800200200008000028008000800820000000800a08020020028000008a00000000a00800008808220000200a20820208800000200800020200200028008000200008220020028800208220820020000808008800020a00800228008200a00200200808200000a00000820200a00000820020200020008828008008020200a00820000200000000000020820008208008200a00800000820020820a08200820228a20008008828200000000020008020200200020808020020800828800000a00008200028000200000000828220000800208000220200000820008008000000a28008000000200800008000000008220800200020208008008200200800808020000020000200000208800000020028000a20008020020000220808820800200220000808800200200200028820028000200228000220820800808020020000208028828000020200200028028a00000020000028220800a00008020a00a08008020000800800a00800008000a08000020028020200020800000a00200a00000008800200a00028220000800800008020020a08208800020800800a00020228820000808020208220000828000000020000808000028800a08000808000020008200808200020000020820228200800020828000800008208820000a00208808000000800a08008000008000008800820020000008828000200220a00028008008800000020820208000200800000208220000028800208220800000020020a00200820008000200000020800220000a08200000228800000000028008000808208800228a20000020000008200800028008000020008820820028220000800000000820208208800208200200a28800000000008808820028a00200800820000a00200808020008000800220000208200808800800200200808220028020000a00820808028020a08800020208020000820800200200200a08020008200808220020200000800220000000800200208808020800000208808028000808008820200020008808808208220808220008000800200220008228200000028000000a20a08220008000800200800020028020808808820028000200000820008a00008020020000000a08000020008020000220008220800000000800008a00800208000220000a00a00000008800000028020208a00008a20008000200a00000808020200008a08000020a00a00228828020000200020808200020800200800200020008020008008020208208020000220800a00020008000000a08800220020800000808020200200a00000008820808808800008200208820000000800208220000028a00008820808200200008a08808220000000020020020a00200808020000820008800020200820200008008208220000828020020820200020828008020808208808200020800220020220200800a20000008800208000020020220208028028008000808200000000a20208000008228220000028000020a20000008800008200a00820028208800208200800008800000828820208200208a00000000800800a00028020220000200000200220000220808000000a00000808000820a08008800008820008008008200800200028000020220800800808200220808800000200020000228028020000800a20000208800a00a00800008000008020808200020200a00000020800a08000828208020800000008020200800020008220800a00008800008820800808800208220200000808000000a00020028008020008a20000228000000808000020020008228020200a00200028808208800008008000200220208808028200000808828008028200000a00000028000000020800020200a08000820008800800a08008220020808008820028000208820028000020200a00020020800a08820020008000000008808200200800208008208a00000a28028200820800208000020a20008808000200a20000200028008200208800820200220800220800020800800000808020a00200028828000000a08008020220800000020800008a00200a08028008800008800020208220800820808220220208000820028800200a00020200800008a00820200200000000820008800a08800000028020208020000020020800228800220800008228028020000800808820008000008208020228200200820008000020a00020000000800a00220808008200008a20800200200208200000220000000a20020008820008808820220000208800020008800a08220028028220208200808028220000a08000200020800020000020000a00028020028020008000000208820200828800208020000808000028200208000008020020008800808200220808208828028000000208808000800a08200020228800008028028000a00000220008020a00a00820028200020000800808000220a08028800020200000008020220000a00000820000020200820828200820208208028008020a08200800020220808a00000200800808028020200200a00820800208820200008800008200000020008008800008200028028220a08800820208200808800000020a20000208020220800200a28828000800000008020220820000008828008a00008a08000020a20800a20808208200000008800200800208200028200200000228800020020200808800208000000820828008220000808008000a00a08820800228020808228008020800200208020000000800220028228800000808000220a00008008008200820a08a00020000820808000820028000008a20800200a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a20008228000800828008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a0820802822000000000000000000000000000000000000000000000000000000002

private def g1 : List ℕ := [229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509]

private def rough2 : ℕ := 0x8028020800800820008200000008208000020220800008000200200a00828028020020208000020200820000000800208820200208020020820800000000200020000a20008020020200228000028000200008800000800a00000800008200008820800200000a00820020000800808200820020200000a20008220820a00008008008000200028000020800000800800008220000000028208800800220008000800200000028200200008200000000800a08000020220000800800820228000000208800000200008020000200820208008028028800008000808208000808200800020000808008020028200800820800208020a08000020000020008800000208a20200000008000200200020820020200000808808000820000220800220000800828000020800808200800020a20208008828008820800828008028220000220008200020008000808220000a08020800000000a00000008028020208a00000000000200808020000a00008008000000800a00a00820020020800008808000220008000820208a00000a00020200800000008800008820208828008208800a08a20000000220a00020000208000800208000000a00000008028028000200000828000020200208800028020000000820000020200000008000a20800820028000000800208008000000008000800028800800220828000800800208000208200000828800008200008028028000a00200820020200200008200008000020a08228028208a00200000820208000000208000200220000800000200220200800008020020808200808208000800200808000220200220000008a00a00200800020800208208020200200000828808000800000020020020220008a00020020000808828008200800200020800028200000800028200000808800820200020008020008208020008820020020a00208a00020000220008000000000000a08220808000800a00008000208020208800020028a00000000020208820200800000020800a08020800008220800200800200020000228000200000200a08800200800008a00800020020000808820000200200820020008800200020000020020808208008000000808008000200000800008800208020200800020220000008800028208000800828008000020200200000000200000008808020800008200028020000800220020228820808208020020800208800820200220800200000020020a00820808220020000028808200200200020820208a00000800000028020a08000000228800208820020008a20200a08000020020000020008008000800200008000000a00200008208200800228008020000800000800020a20200020808000800800200008008200808a20028028220808020000200a00008200020008200000208028200000000208800008820200008028008220200a08008020000808a00028200000000028800020a00800008020000a00200020820200000200208020028000208000000008800808a28008008000200000000220000800a20800220800a00028008208800800a08800200820800200020000820200008000200200808808028000220008800800208020800a00800200200008020020028000000228028028020208a00000020a20008828820008000000020008008220808a00000008200008a20000000820200000800008200800028808020820208800020008200200000828000000808a28020000a00008800808020200008a00808200020200000000028000200028008228800800a00800200200008000028008000800820000000800a08020020028000008a00000000a00800008808220000200a20820208800000200800020200200028008000200008220020028800208220820020000808008800020a00800228008200a00200200808200000a00000820200a00000820020200020008828008008020200a00820000200000000000020820008208008200a00800000820020820a08200820228a20008008828200000000020008020200200020808020020800828800000a00008200028000200000000828220000800208000220200000820008008000000a28008000000200800008000000008220800200020208008008200200800808020000020000200000208800000020028000a20008020020000220808820800200220000808800200200200028820028000200228000220820800808020020000208028828000020200200028028a00000020000028220800a00008020a00a08008020000800800a00800008000a08000020028020200020800000a00200a00000008800200a00028220000800800008020020a08208800020800800a00020228820000808020208220000828000000020000808000028800a08000808000020008200808200020000020820228200800020828000800008208820000a00208808000000800a08008000008000008800820020000008828000200220a00028008008800000020820208000200800000208220000028800208220800000020020a00200820008000200000020800220000a08200000228800000000028008000808208800228a20000020000008200800028008000020008820820028220000800000000820208208800208200200a28800000000008808820028a00200800820000a00200808020008000800220000208200808800800200200808220028020000a00820808028020a08800020208020000820800200200200a08020008200808220020200000800220000000800200208808020800000208808028000808008820200020008808808208220808220008000800200220008228200000028000000a20a08220008000800200800020028020808808820028000200000820008a00008020020000000a08000020008020000220008220800000000800008a00800208000220000a00a00000008800000028020208a00008a20008000200a00000808020200008a08000020a00a00228828020000200020808200020800200800200020008020008008020208208020000220800a00020008000000a08800220020800000808020200200a00000008820808808800008200208820000000800208220000028a00008820808200200008a08808220000000020020020a00200808020000820008800020200820200008008208220000828020020820200020828008020808208808200020800220020220200800a20000008800208000020020220208028028008000808200000000a20208000008228220000028000020a20000008800008200a00820028208800208200800008800000828820208200208a00000000800800a00028020220000200000200220000220808000000a00000808000820a08008800008820008008008200800200028000020220800800808200220808800000200020000228028020000800a20000208800a00a00800008000008020808200020200a00000020800a08000828208020800000008020200800020008220800a00008800008820800808800208220200000808000000a00020028008020008a20000228000000808000020020008228020200a00200028808208800008008000200220208808028200000808828008028200000a00000028000000020800020200a08000820008800800a08008220020808008820028000208820028000020200a00020020800a08820020008000000008808200200800208008208a00000a28028200820800208000020a20008808000200a20000200028008200208800820200220800220800020800800000808020a00200028828000000a08008020220800000020800008a00200a08028008800008800020208220800820808220220208000820028800200a00020200800008a00820200200000000820008800a08800000028020208020000020020800228800220800008228028020000800808820008000008208020228200200820008000020a00020000000800a00220808008200008a20800200200208200000220000000a20020008820008808820220000208800020008800a08220028028220208200808028220000a08000200020800020000020000a00028020028020008000000208820200828800208020000808000028200208000008020020008800808200220808208828028000000208808000800a08200020228800008028028000a00000220008020a00a00820028200020000800808000220a08028800020200000008020220000a00000820000020200820828200820208208028008020a08200800020220808a00000200800808028020200200a00820800208820200008800008200000020008008800008200028028220a08800820208200808800000020a20000208020220800200a28828000800000008020220820000008828008a00008a08000020a20800a20808208200000008800200800208200028200200000228800020020200808800208000000820828008220000808008000a00a08820800228020808228008020800200208020000000800220028228800000808000220a00008008008200820a08a00020000820808000820028000008a20800200a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a20008228000800828008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002

private def g2 : List ℕ := [521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829]

private def rough3 : ℕ := 0x8028020800800820008200000008208000020220800008000200200a00828028020020208000020200820000000800208820200208020020820800000000200020000a20008020020200228000028000200008800000800a00000800008200008820800200000a00820020000800808200820020200000a20008220820a00008008008000200028000020800000800800008220000000028208800800220008000800200000028200200008200000000800a08000020220000800800820228000000208800000200008020000200820208008028028800008000808208000808200800020000808008020028200800820800208020a08000020000020008800000208a20200000008000200200020820020200000808808000820000220800220000800828000020800808200800020a20208008828008820800828008028220000220008200020008000808220000a08020800000000a00000008028020208a00000000000200808020000a00008008000000800a00a00820020020800008808000220008000820208a00000a00020200800000008800008820208828008208800a08a20000000220a00020000208000800208000000a00000008028028000200000828000020200208800028020000000820000020200000008000a20800820028000000800208008000000008000800028800800220828000800800208000208200000828800008200008028028000a00200820020200200008200008000020a08228028208a00200000820208000000208000200220000800000200220200800008020020808200808208000800200808000220200220000008a00a00200800020800208208020200200000828808000800000020020020220008a00020020000808828008200800200020800028200000800028200000808800820200020008020008208020008820020020a00208a00020000220008000000000000a08220808000800a00008000208020208800020028a00000000020208820200800000020800a08020800008220800200800200020000228000200000200a08800200800008a00800020020000808820000200200820020008800200020000020020808208008000000808008000200000800008800208020200800020220000008800028208000800828008000020200200000000200000008808020800008200028020000800220020228820808208020020800208800820200220800200000020020a00820808220020000028808200200200020820208a00000800000028020a08000000228800208820020008a20200a08000020020000020008008000800200008000000a00200008208200800228008020000800000800020a20200020808000800800200008008200808a20028028220808020000200a00008200020008200000208028200000000208800008820200008028008220200a08008020000808a00028200000000028800020a00800008020000a00200020820200000200208020028000208000000008800808a28008008000200000000220000800a20800220800a00028008208800800a08800200820800200020000820200008000200200808808028000220008800800208020800a00800200200008020020028000000228028028020208a00000020a20008828820008000000020008008220808a00000008200008a20000000820200000800008200800028808020820208800020008200200000828000000808a28020000a00008800808020200008a00808200020200000000028000200028008228800800a00800200200008000028008000800820000000800a08020020028000008a00000000a00800008808220000200a20820208800000200800020200200028008000200008220020028800208220820020000808008800020a00800228008200a00200200808200000a00000820200a00000820020200020008828008008020200a00820000200000000000020820008208008200a00800000820020820a08200820228a20008008828200000000020008020200200020808020020800828800000a00008200028000200000000828220000800208000220200000820008008000000a28008000000200800008000000008220800200020208008008200200800808020000020000200000208800000020028000a20008020020000220808820800200220000808800200200200028820028000200228000220820800808020020000208028828000020200200028028a00000020000028220800a00008020a00a08008020000800800a00800008000a08000020028020200020800000a00200a00000008800200a00028220000800800008020020a08208800020800800a00020228820000808020208220000828000000020000808000028800a08000808000020008200808200020000020820228200800020828000800008208820000a00208808000000800a08008000008000008800820020000008828000200220a00028008008800000020820208000200800000208220000028800208220800000020020a00200820008000200000020800220000a08200000228800000000028008000808208800228a20000020000008200800028008000020008820820028220000800000000820208208800208200200a28800000000008808820028a00200800820000a00200808020008000800220000208200808800800200200808220028020000a00820808028020a08800020208020000820800200200200a08020008200808220020200000800220000000800200208808020800000208808028000808008820200020008808808208220808220008000800200220008228200000028000000a20a08220008000800200800020028020808808820028000200000820008a00008020020000000a08000020008020000220008220800000000800008a00800208000220000a00a00000008800000028020208a00008a20008000200a00000808020200008a08000020a00a00228828020000200020808200020800200800200020008020008008020208208020000220800a00020008000000a08800220020800000808020200200a00000008820808808800008200208820000000800208220000028a00008820808200200008a08808220000000020020020a00200808020000820008800020200820200008008208220000828020020820200020828008020808208808200020800220020220200800a20000008800208000020020220208028028008000808200000000a20208000008228220000028000020a20000008800008200a00820028208800208200800008800000828820208200208a00000000800800a00028020220000200000200220000220808000000a00000808000820a08008800008820008008008200800200028000020220800800808200220808800000200020000228028020000800a20000208800a00a00800008000008020808200020200a00000020800a08000828208020800000008020200800020008220800a00008800008820800808800208220200000808000000a00020028008020008a20000228000000808000020020008228020200a00200028808208800008008000200220208808028200000808828008028200000a00000028000000020800020200a08000820008800800a08008220020808008820028000208820028000020200a00020020800a08820020008000000008808200200800208008208a00000a28028200820800208000020a20008808000200a20000200028008200208800820200220800220800020800800000808020a00200028828000000a08008020220800000020800008a00200a08028008800008800020208220800820808220220208000820028800200a00020200800008a00820200200000000820008800a08800000028020208020000020020800228800220800008228028020000800808820008000008208020228200200820008000020a00020000000800a00220808008200008a20800200200208200000220000000a20020008820008808820220000208800020008800a08220028028220208200808028220000a08000200020800020000020000a00028020028020008000000208820200828800208020000808000028200208000008020020008800808200220808208828028000000208808000800a08200020228800008028028000a00000220008020a00a00820028200020000800808000220a08028800020200000008020220000a00000820000020200820828200820208208028008020a08200800020220808a00000200800808028020200200a00820800208820200008800008200000020008008800008200028028220a08800820208200808800000020a20000208020220800200a28828000800000008020220820000008828008a00008a08000020a20800a20808208200000008800200800208200028200200000228800020020200808800208000000820828008220000808008000a00a08820800228020808228008020800200208020000000800220028228800000808000220a00008008008200820a08a00020000820808000820028000008a20800200a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a20008228000800828008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a2000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002

private def g3 : List ℕ := [839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171]

private def rough4 : ℕ := 0x8028020800800820008200000008208000020220800008000200200a00828028020020208000020200820000000800208820200208020020820800000000200020000a20008020020200228000028000200008800000800a00000800008200008820800200000a00820020000800808200820020200000a20008220820a00008008008000200028000020800000800800008220000000028208800800220008000800200000028200200008200000000800a08000020220000800800820228000000208800000200008020000200820208008028028800008000808208000808200800020000808008020028200800820800208020a08000020000020008800000208a20200000008000200200020820020200000808808000820000220800220000800828000020800808200800020a20208008828008820800828008028220000220008200020008000808220000a08020800000000a00000008028020208a00000000000200808020000a00008008000000800a00a00820020020800008808000220008000820208a00000a00020200800000008800008820208828008208800a08a20000000220a00020000208000800208000000a00000008028028000200000828000020200208800028020000000820000020200000008000a20800820028000000800208008000000008000800028800800220828000800800208000208200000828800008200008028028000a00200820020200200008200008000020a08228028208a00200000820208000000208000200220000800000200220200800008020020808200808208000800200808000220200220000008a00a00200800020800208208020200200000828808000800000020020020220008a00020020000808828008200800200020800028200000800028200000808800820200020008020008208020008820020020a00208a00020000220008000000000000a08220808000800a00008000208020208800020028a00000000020208820200800000020800a08020800008220800200800200020000228000200000200a08800200800008a00800020020000808820000200200820020008800200020000020020808208008000000808008000200000800008800208020200800020220000008800028208000800828008000020200200000000200000008808020800008200028020000800220020228820808208020020800208800820200220800200000020020a00820808220020000028808200200200020820208a00000800000028020a08000000228800208820020008a20200a08000020020000020008008000800200008000000a00200008208200800228008020000800000800020a20200020808000800800200008008200808a20028028220808020000200a00008200020008200000208028200000000208800008820200008028008220200a08008020000808a00028200000000028800020a00800008020000a00200020820200000200208020028000208000000008800808a28008008000200000000220000800a20800220800a00028008208800800a08800200820800200020000820200008000200200808808028000220008800800208020800a00800200200008020020028000000228028028020208a00000020a20008828820008000000020008008220808a00000008200008a20000000820200000800008200800028808020820208800020008200200000828000000808a28020000a00008800808020200008a00808200020200000000028000200028008228800800a00800200200008000028008000800820000000800a08020020028000008a00000000a00800008808220000200a20820208800000200800020200200028008000200008220020028800208220820020000808008800020a00800228008200a00200200808200000a00000820200a00000820020200020008828008008020200a00820000200000000000020820008208008200a00800000820020820a08200820228a20008008828200000000020008020200200020808020020800828800000a00008200028000200000000828220000800208000220200000820008008000000a28008000000200800008000000008220800200020208008008200200800808020000020000200000208800000020028000a20008020020000220808820800200220000808800200200200028820028000200228000220820800808020020000208028828000020200200028028a00000020000028220800a00008020a00a08008020000800800a00800008000a08000020028020200020800000a00200a00000008800200a00028220000800800008020020a08208800020800800a00020228820000808020208220000828000000020000808000028800a08000808000020008200808200020000020820228200800020828000800008208820000a00208808000000800a08008000008000008800820020000008828000200220a00028008008800000020820208000200800000208220000028800208220800000020020a00200820008000200000020800220000a08200000228800000000028008000808208800228a20000020000008200800028008000020008820820028220000800000000820208208800208200200a28800000000008808820028a00200800820000a00200808020008000800220000208200808800800200200808220028020000a00820808028020a08800020208020000820800200200200a08020008200808220020200000800220000000800200208808020800000208808028000808008820200020008808808208220808220008000800200220008228200000028000000a20a08220008000800200800020028020808808820028000200000820008a00008020020000000a08000020008020000220008220800000000800008a00800208000220000a00a00000008800000028020208a00008a20008000200a00000808020200008a08000020a00a00228828020000200020808200020800200800200020008020008008020208208020000220800a00020008000000a08800220020800000808020200200a00000008820808808800008200208820000000800208220000028a00008820808200200008a08808220000000020020020a00200808020000820008800020200820200008008208220000828020020820200020828008020808208808200020800220020220200800a20000008800208000020020220208028028008000808200000000a20208000008228220000028000020a20000008800008200a00820028208800208200800008800000828820208200208a00000000800800a00028020220000200000200220000220808000000a00000808000820a08008800008820008008008200800200028000020220800800808200220808800000200020000228028020000800a20000208800a00a00800008000008020808200020200a00000020800a08000828208020800000008020200800020008220800a00008800008820800808800208220200000808000000a00020028008020008a20000228000000808000020020008228020200a00200028808208800008008000200220208808028200000808828008028200000a00000028000000020800020200a08000820008800800a08008220020808008820028000208820028000020200a00020020800a08820020008000000008808200200800208008208a00000a28028200820800208000020a20008808000200a20000200028008200208800820200220800220800020800800000808020a00200028828000000a08008020220800000020800008a00200a08028008800008800020208220800820808220220208000820028800200a00020200800008a00820200200000000820008800a08800000028020208020000020020800228800220800008228028020000800808820008000008208020228200200820008000020a00020000000800a00220808008200008a20800200200208200000220000000a20020008820008808820220000208800020008800a08220028028220208200808028220000a08000200020800020000020000a00028020028020008000000208820200828800208020000808000028200208000008020020008800808200220808208828028000000208808000800a08200020228800008028028000a00000220008020a00a00820028200020000800808000220a08028800020200000008020220000a00000820000020200820828200820208208028008020a08200800020220808a00000200800808028020200200a00820800208820200008800008200000020008008800008200028028220a08800820208200808800000020a20000208020220800200a28828000800000008020220820000008828008a00008a08000020a20800a20808208200000008800200800208200028200200000228800020020200808800208000000820828008220000808008000a00a08820800228020808228008020800200208020000000800220028228800000808000220a00008008008200820a08a00020000820808000820028000008a20800200a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a20008228000800828008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a0822002020820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002

private def g4 : List ℕ := [1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523]

private def rough5 : ℕ := 0x8028020800800820008200000008208000020220800008000200200a00828028020020208000020200820000000800208820200208020020820800000000200020000a20008020020200228000028000200008800000800a00000800008200008820800200000a00820020000800808200820020200000a20008220820a00008008008000200028000020800000800800008220000000028208800800220008000800200000028200200008200000000800a08000020220000800800820228000000208800000200008020000200820208008028028800008000808208000808200800020000808008020028200800820800208020a08000020000020008800000208a20200000008000200200020820020200000808808000820000220800220000800828000020800808200800020a20208008828008820800828008028220000220008200020008000808220000a08020800000000a00000008028020208a00000000000200808020000a00008008000000800a00a00820020020800008808000220008000820208a00000a00020200800000008800008820208828008208800a08a20000000220a00020000208000800208000000a00000008028028000200000828000020200208800028020000000820000020200000008000a20800820028000000800208008000000008000800028800800220828000800800208000208200000828800008200008028028000a00200820020200200008200008000020a08228028208a00200000820208000000208000200220000800000200220200800008020020808200808208000800200808000220200220000008a00a00200800020800208208020200200000828808000800000020020020220008a00020020000808828008200800200020800028200000800028200000808800820200020008020008208020008820020020a00208a00020000220008000000000000a08220808000800a00008000208020208800020028a00000000020208820200800000020800a08020800008220800200800200020000228000200000200a08800200800008a00800020020000808820000200200820020008800200020000020020808208008000000808008000200000800008800208020200800020220000008800028208000800828008000020200200000000200000008808020800008200028020000800220020228820808208020020800208800820200220800200000020020a00820808220020000028808200200200020820208a00000800000028020a08000000228800208820020008a20200a08000020020000020008008000800200008000000a00200008208200800228008020000800000800020a20200020808000800800200008008200808a20028028220808020000200a00008200020008200000208028200000000208800008820200008028008220200a08008020000808a00028200000000028800020a00800008020000a00200020820200000200208020028000208000000008800808a28008008000200000000220000800a20800220800a00028008208800800a08800200820800200020000820200008000200200808808028000220008800800208020800a00800200200008020020028000000228028028020208a00000020a20008828820008000000020008008220808a00000008200008a20000000820200000800008200800028808020820208800020008200200000828000000808a28020000a00008800808020200008a00808200020200000000028000200028008228800800a00800200200008000028008000800820000000800a08020020028000008a00000000a00800008808220000200a20820208800000200800020200200028008000200008220020028800208220820020000808008800020a00800228008200a00200200808200000a00000820200a00000820020200020008828008008020200a00820000200000000000020820008208008200a00800000820020820a08200820228a20008008828200000000020008020200200020808020020800828800000a00008200028000200000000828220000800208000220200000820008008000000a28008000000200800008000000008220800200020208008008200200800808020000020000200000208800000020028000a20008020020000220808820800200220000808800200200200028820028000200228000220820800808020020000208028828000020200200028028a00000020000028220800a00008020a00a08008020000800800a00800008000a08000020028020200020800000a00200a00000008800200a00028220000800800008020020a08208800020800800a00020228820000808020208220000828000000020000808000028800a08000808000020008200808200020000020820228200800020828000800008208820000a00208808000000800a08008000008000008800820020000008828000200220a00028008008800000020820208000200800000208220000028800208220800000020020a00200820008000200000020800220000a08200000228800000000028008000808208800228a20000020000008200800028008000020008820820028220000800000000820208208800208200200a28800000000008808820028a00200800820000a00200808020008000800220000208200808800800200200808220028020000a00820808028020a08800020208020000820800200200200a08020008200808220020200000800220000000800200208808020800000208808028000808008820200020008808808208220808220008000800200220008228200000028000000a20a08220008000800200800020028020808808820028000200000820008a00008020020000000a08000020008020000220008220800000000800008a00800208000220000a00a00000008800000028020208a00008a20008000200a00000808020200008a08000020a00a00228828020000200020808200020800200800200020008020008008020208208020000220800a00020008000000a08800220020800000808020200200a00000008820808808800008200208820000000800208220000028a00008820808200200008a08808220000000020020020a00200808020000820008800020200820200008008208220000828020020820200020828008020808208808200020800220020220200800a20000008800208000020020220208028028008000808200000000a20208000008228220000028000020a20000008800008200a00820028208800208200800008800000828820208200208a00000000800800a00028020220000200000200220000220808000000a00000808000820a08008800008820008008008200800200028000020220800800808200220808800000200020000228028020000800a20000208800a00a00800008000008020808200020200a00000020800a08000828208020800000008020200800020008220800a00008800008820800808800208220200000808000000a00020028008020008a20000228000000808000020020008228020200a00200028808208800008008000200220208808028200000808828008028200000a00000028000000020800020200a08000820008800800a08008220020808008820028000208820028000020200a00020020800a08820020008000000008808200200800208008208a00000a28028200820800208000020a20008808000200a20000200028008200208800820200220800220800020800800000808020a00200028828000000a08008020220800000020800008a00200a08028008800008800020208220800820808220220208000820028800200a00020200800008a00820200200000000820008800a08800000028020208020000020020800228800220800008228028020000800808820008000008208020228200200820008000020a00020000000800a00220808008200008a20800200200208200000220000000a20020008820008808820220000208800020008800a08220028028220208200808028220000a08000200020800020000020000a00028020028020008000000208820200828800208020000808000028200208000008020020008800808200220808208828028000000208808000800a08200020228800008028028000a00000220008020a00a00820028200020000800808000220a08028800020200000008020220000a00000820000020200820828200820208208028008020a08200800020220808a00000200800808028020200200a00820800208820200008800008200000020008008800008200028028220a08800820208200808800000020a20000208020220800200a28828000800000008020220820000008828008a00008a08000020a20800a20808208200000008800200800208200028200200000228800020020200808800208000000820828008220000808008000a00a08820800228020808228008020800200208020000000800220028228800000808000220a00008008008200820a08a00020000820808000820028000008a20800200a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a20008228000800828008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a2000002882000020082822822000880880822080080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002

private def g5 : List ℕ := [1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879]

private def rough6 : ℕ := 0x8028020800800820008200000008208000020220800008000200200a00828028020020208000020200820000000800208820200208020020820800000000200020000a20008020020200228000028000200008800000800a00000800008200008820800200000a00820020000800808200820020200000a20008220820a00008008008000200028000020800000800800008220000000028208800800220008000800200000028200200008200000000800a08000020220000800800820228000000208800000200008020000200820208008028028800008000808208000808200800020000808008020028200800820800208020a08000020000020008800000208a20200000008000200200020820020200000808808000820000220800220000800828000020800808200800020a20208008828008820800828008028220000220008200020008000808220000a08020800000000a00000008028020208a00000000000200808020000a00008008000000800a00a00820020020800008808000220008000820208a00000a00020200800000008800008820208828008208800a08a20000000220a00020000208000800208000000a00000008028028000200000828000020200208800028020000000820000020200000008000a20800820028000000800208008000000008000800028800800220828000800800208000208200000828800008200008028028000a00200820020200200008200008000020a08228028208a00200000820208000000208000200220000800000200220200800008020020808200808208000800200808000220200220000008a00a00200800020800208208020200200000828808000800000020020020220008a00020020000808828008200800200020800028200000800028200000808800820200020008020008208020008820020020a00208a00020000220008000000000000a08220808000800a00008000208020208800020028a00000000020208820200800000020800a08020800008220800200800200020000228000200000200a08800200800008a00800020020000808820000200200820020008800200020000020020808208008000000808008000200000800008800208020200800020220000008800028208000800828008000020200200000000200000008808020800008200028020000800220020228820808208020020800208800820200220800200000020020a00820808220020000028808200200200020820208a00000800000028020a08000000228800208820020008a20200a08000020020000020008008000800200008000000a00200008208200800228008020000800000800020a20200020808000800800200008008200808a20028028220808020000200a00008200020008200000208028200000000208800008820200008028008220200a08008020000808a00028200000000028800020a00800008020000a00200020820200000200208020028000208000000008800808a28008008000200000000220000800a20800220800a00028008208800800a08800200820800200020000820200008000200200808808028000220008800800208020800a00800200200008020020028000000228028028020208a00000020a20008828820008000000020008008220808a00000008200008a20000000820200000800008200800028808020820208800020008200200000828000000808a28020000a00008800808020200008a00808200020200000000028000200028008228800800a00800200200008000028008000800820000000800a08020020028000008a00000000a00800008808220000200a20820208800000200800020200200028008000200008220020028800208220820020000808008800020a00800228008200a00200200808200000a00000820200a00000820020200020008828008008020200a00820000200000000000020820008208008200a00800000820020820a08200820228a20008008828200000000020008020200200020808020020800828800000a00008200028000200000000828220000800208000220200000820008008000000a28008000000200800008000000008220800200020208008008200200800808020000020000200000208800000020028000a20008020020000220808820800200220000808800200200200028820028000200228000220820800808020020000208028828000020200200028028a00000020000028220800a00008020a00a08008020000800800a00800008000a08000020028020200020800000a00200a00000008800200a00028220000800800008020020a08208800020800800a00020228820000808020208220000828000000020000808000028800a08000808000020008200808200020000020820228200800020828000800008208820000a00208808000000800a08008000008000008800820020000008828000200220a00028008008800000020820208000200800000208220000028800208220800000020020a00200820008000200000020800220000a08200000228800000000028008000808208800228a20000020000008200800028008000020008820820028220000800000000820208208800208200200a28800000000008808820028a00200800820000a00200808020008000800220000208200808800800200200808220028020000a00820808028020a08800020208020000820800200200200a08020008200808220020200000800220000000800200208808020800000208808028000808008820200020008808808208220808220008000800200220008228200000028000000a20a08220008000800200800020028020808808820028000200000820008a00008020020000000a08000020008020000220008220800000000800008a00800208000220000a00a00000008800000028020208a00008a20008000200a00000808020200008a08000020a00a00228828020000200020808200020800200800200020008020008008020208208020000220800a00020008000000a08800220020800000808020200200a00000008820808808800008200208820000000800208220000028a00008820808200200008a08808220000000020020020a00200808020000820008800020200820200008008208220000828020020820200020828008020808208808200020800220020220200800a20000008800208000020020220208028028008000808200000000a20208000008228220000028000020a20000008800008200a00820028208800208200800008800000828820208200208a00000000800800a00028020220000200000200220000220808000000a00000808000820a08008800008820008008008200800200028000020220800800808200220808800000200020000228028020000800a20000208800a00a00800008000008020808200020200a00000020800a08000828208020800000008020200800020008220800a00008800008820800808800208220200000808000000a00020028008020008a20000228000000808000020020008228020200a00200028808208800008008000200220208808028200000808828008028200000a00000028000000020800020200a08000820008800800a08008220020808008820028000208820028000020200a00020020800a08820020008000000008808200200800208008208a00000a28028200820800208000020a20008808000200a20000200028008200208800820200220800220800020800800000808020a00200028828000000a08008020220800000020800008a00200a08028008800008800020208220800820808220220208000820028800200a00020200800008a00820200200000000820008800a08800000028020208020000020020800228800220800008228028020000800808820008000008208020228200200820008000020a00020000000800a00220808008200008a20800200200208200000220000000a20020008820008808820220000208800020008800a08220028028220208200808028220000a08000200020800020000020000a00028020028020008000000208820200828800208020000808000028200208000008020020008800808200220808208828028000000208808000800a08200020228800008028028000a00000220008020a00a00820028200020000800808000220a08028800020200000008020220000a00000820000020200820828200820208208028008020a08200800020220808a00000200800808028020200200a00820800208820200008800008200000020008008800008200028028220a08800820208200808800000020a20000208020220800200a28828000800000008020220820000008828008a00008a08000020a20800a20808208200000008800200800208200028200200000228800020020200808800208000000820828008220000808008000a00a08820800228020808228008020800200208020000000800220028228800000808000220a00008008008200820a08a00020000820808000820028000008a20800200a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a20008228000800828008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a0002800020820020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002

private def g6 : List ℕ := [1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269]

private def rough7 : ℕ := 0x8028020800800820008200000008208000020220800008000200200a00828028020020208000020200820000000800208820200208020020820800000000200020000a20008020020200228000028000200008800000800a00000800008200008820800200000a00820020000800808200820020200000a20008220820a00008008008000200028000020800000800800008220000000028208800800220008000800200000028200200008200000000800a08000020220000800800820228000000208800000200008020000200820208008028028800008000808208000808200800020000808008020028200800820800208020a08000020000020008800000208a20200000008000200200020820020200000808808000820000220800220000800828000020800808200800020a20208008828008820800828008028220000220008200020008000808220000a08020800000000a00000008028020208a00000000000200808020000a00008008000000800a00a00820020020800008808000220008000820208a00000a00020200800000008800008820208828008208800a08a20000000220a00020000208000800208000000a00000008028028000200000828000020200208800028020000000820000020200000008000a20800820028000000800208008000000008000800028800800220828000800800208000208200000828800008200008028028000a00200820020200200008200008000020a08228028208a00200000820208000000208000200220000800000200220200800008020020808200808208000800200808000220200220000008a00a00200800020800208208020200200000828808000800000020020020220008a00020020000808828008200800200020800028200000800028200000808800820200020008020008208020008820020020a00208a00020000220008000000000000a08220808000800a00008000208020208800020028a00000000020208820200800000020800a08020800008220800200800200020000228000200000200a08800200800008a00800020020000808820000200200820020008800200020000020020808208008000000808008000200000800008800208020200800020220000008800028208000800828008000020200200000000200000008808020800008200028020000800220020228820808208020020800208800820200220800200000020020a00820808220020000028808200200200020820208a00000800000028020a08000000228800208820020008a20200a08000020020000020008008000800200008000000a00200008208200800228008020000800000800020a20200020808000800800200008008200808a20028028220808020000200a00008200020008200000208028200000000208800008820200008028008220200a08008020000808a00028200000000028800020a00800008020000a00200020820200000200208020028000208000000008800808a28008008000200000000220000800a20800220800a00028008208800800a08800200820800200020000820200008000200200808808028000220008800800208020800a00800200200008020020028000000228028028020208a00000020a20008828820008000000020008008220808a00000008200008a20000000820200000800008200800028808020820208800020008200200000828000000808a28020000a00008800808020200008a00808200020200000000028000200028008228800800a00800200200008000028008000800820000000800a08020020028000008a00000000a00800008808220000200a20820208800000200800020200200028008000200008220020028800208220820020000808008800020a00800228008200a00200200808200000a00000820200a00000820020200020008828008008020200a00820000200000000000020820008208008200a00800000820020820a08200820228a20008008828200000000020008020200200020808020020800828800000a00008200028000200000000828220000800208000220200000820008008000000a28008000000200800008000000008220800200020208008008200200800808020000020000200000208800000020028000a20008020020000220808820800200220000808800200200200028820028000200228000220820800808020020000208028828000020200200028028a00000020000028220800a00008020a00a08008020000800800a00800008000a08000020028020200020800000a00200a00000008800200a00028220000800800008020020a08208800020800800a00020228820000808020208220000828000000020000808000028800a08000808000020008200808200020000020820228200800020828000800008208820000a00208808000000800a08008000008000008800820020000008828000200220a00028008008800000020820208000200800000208220000028800208220800000020020a00200820008000200000020800220000a08200000228800000000028008000808208800228a20000020000008200800028008000020008820820028220000800000000820208208800208200200a28800000000008808820028a00200800820000a00200808020008000800220000208200808800800200200808220028020000a00820808028020a08800020208020000820800200200200a08020008200808220020200000800220000000800200208808020800000208808028000808008820200020008808808208220808220008000800200220008228200000028000000a20a08220008000800200800020028020808808820028000200000820008a00008020020000000a08000020008020000220008220800000000800008a00800208000220000a00a00000008800000028020208a00008a20008000200a00000808020200008a08000020a00a00228828020000200020808200020800200800200020008020008008020208208020000220800a00020008000000a08800220020800000808020200200a00000008820808808800008200208820000000800208220000028a00008820808200200008a08808220000000020020020a00200808020000820008800020200820200008008208220000828020020820200020828008020808208808200020800220020220200800a20000008800208000020020220208028028008000808200000000a20208000008228220000028000020a20000008800008200a00820028208800208200800008800000828820208200208a00000000800800a00028020220000200000200220000220808000000a00000808000820a08008800008820008008008200800200028000020220800800808200220808800000200020000228028020000800a20000208800a00a00800008000008020808200020200a00000020800a08000828208020800000008020200800020008220800a00008800008820800808800208220200000808000000a00020028008020008a20000228000000808000020020008228020200a00200028808208800008008000200220208808028200000808828008028200000a00000028000000020800020200a08000820008800800a08008220020808008820028000208820028000020200a00020020800a08820020008000000008808200200800208008208a00000a28028200820800208000020a20008808000200a20000200028008200208800820200220800220800020800800000808020a00200028828000000a08008020220800000020800008a00200a08028008800008800020208220800820808220220208000820028800200a00020200800008a00820200200000000820008800a08800000028020208020000020020800228800220800008228028020000800808820008000008208020228200200820008000020a00020000000800a00220808008200008a20800200200208200000220000000a20020008820008808820220000208800020008800a08220028028220208200808028220000a08000200020800020000020000a00028020028020008000000208820200828800208020000808000028200208000008020020008800808200220808208828028000000208808000800a08200020228800008028028000a00000220008020a00a00820028200020000800808000220a08028800020200000008020220000a00000820000020200820828200820208208028008020a08200800020220808a00000200800808028020200200a00820800208820200008800008200000020008008800008200028028220a08800820208200808800000020a20000208020220800200a28828000800000008020220820000008828008a00008a08000020a20800a20808208200000008800200800208200028200200000228800020020200808800208000000820828008220000808008000a00a08820800228020808228008020800200208020000000800220028228800000808000220a00008008008200820a08a00020000820808000820028000008a20800200a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a20008228000800828008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a0022082020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002

private def g7 : List ℕ := [2273,2281,2287,2293,2297,2309,2311,2333,2339,2341]

private def rough8 : ℕ := 0x8028020800800820008200000008208000020220800008000200200a00828028020020208000020200820000000800208820200208020020820800000000200020000a20008020020200228000028000200008800000800a00000800008200008820800200000a00820020000800808200820020200000a20008220820a00008008008000200028000020800000800800008220000000028208800800220008000800200000028200200008200000000800a08000020220000800800820228000000208800000200008020000200820208008028028800008000808208000808200800020000808008020028200800820800208020a08000020000020008800000208a20200000008000200200020820020200000808808000820000220800220000800828000020800808200800020a20208008828008820800828008028220000220008200020008000808220000a08020800000000a00000008028020208a00000000000200808020000a00008008000000800a00a00820020020800008808000220008000820208a00000a00020200800000008800008820208828008208800a08a20000000220a00020000208000800208000000a00000008028028000200000828000020200208800028020000000820000020200000008000a20800820028000000800208008000000008000800028800800220828000800800208000208200000828800008200008028028000a00200820020200200008200008000020a08228028208a00200000820208000000208000200220000800000200220200800008020020808200808208000800200808000220200220000008a00a00200800020800208208020200200000828808000800000020020020220008a00020020000808828008200800200020800028200000800028200000808800820200020008020008208020008820020020a00208a00020000220008000000000000a08220808000800a00008000208020208800020028a00000000020208820200800000020800a08020800008220800200800200020000228000200000200a08800200800008a00800020020000808820000200200820020008800200020000020020808208008000000808008000200000800008800208020200800020220000008800028208000800828008000020200200000000200000008808020800008200028020000800220020228820808208020020800208800820200220800200000020020a00820808220020000028808200200200020820208a00000800000028020a08000000228800208820020008a20200a08000020020000020008008000800200008000000a00200008208200800228008020000800000800020a20200020808000800800200008008200808a20028028220808020000200a00008200020008200000208028200000000208800008820200008028008220200a08008020000808a00028200000000028800020a00800008020000a00200020820200000200208020028000208000000008800808a28008008000200000000220000800a20800220800a00028008208800800a08800200820800200020000820200008000200200808808028000220008800800208020800a00800200200008020020028000000228028028020208a00000020a20008828820008000000020008008220808a00000008200008a20000000820200000800008200800028808020820208800020008200200000828000000808a28020000a00008800808020200008a00808200020200000000028000200028008228800800a00800200200008000028008000800820000000800a08020020028000008a00000000a00800008808220000200a20820208800000200800020200200028008000200008220020028800208220820020000808008800020a00800228008200a00200200808200000a00000820200a00000820020200020008828008008020200a00820000200000000000020820008208008200a00800000820020820a08200820228a20008008828200000000020008020200200020808020020800828800000a00008200028000200000000828220000800208000220200000820008008000000a28008000000200800008000000008220800200020208008008200200800808020000020000200000208800000020028000a20008020020000220808820800200220000808800200200200028820028000200228000220820800808020020000208028828000020200200028028a00000020000028220800a00008020a00a08008020000800800a00800008000a08000020028020200020800000a00200a00000008800200a00028220000800800008020020a08208800020800800a00020228820000808020208220000828000000020000808000028800a08000808000020008200808200020000020820228200800020828000800008208820000a00208808000000800a08008000008000008800820020000008828000200220a00028008008800000020820208000200800000208220000028800208220800000020020a00200820008000200000020800220000a08200000228800000000028008000808208800228a20000020000008200800028008000020008820820028220000800000000820208208800208200200a28800000000008808820028a00200800820000a00200808020008000800220000208200808800800200200808220028020000a00820808028020a08800020208020000820800200200200a08020008200808220020200000800220000000800200208808020800000208808028000808008820200020008808808208220808220008000800200220008228200000028000000a20a08220008000800200800020028020808808820028000200000820008a00008020020000000a08000020008020000220008220800000000800008a00800208000220000a00a00000008800000028020208a00008a20008000200a00000808020200008a08000020a00a00228828020000200020808200020800200800200020008020008008020208208020000220800a00020008000000a08800220020800000808020200200a00000008820808808800008200208820000000800208220000028a00008820808200200008a08808220000000020020020a00200808020000820008800020200820200008008208220000828020020820200020828008020808208808200020800220020220200800a20000008800208000020020220208028028008000808200000000a20208000008228220000028000020a20000008800008200a00820028208800208200800008800000828820208200208a00000000800800a00028020220000200000200220000220808000000a00000808000820a08008800008820008008008200800200028000020220800800808200220808800000200020000228028020000800a20000208800a00a00800008000008020808200020200a00000020800a08000828208020800000008020200800020008220800a00008800008820800808800208220200000808000000a00020028008020008a20000228000000808000020020008228020200a00200028808208800008008000200220208808028200000808828008028200000a00000028000000020800020200a08000820008800800a08008220020808008820028000208820028000020200a00020020800a08820020008000000008808200200800208008208a00000a28028200820800208000020a20008808000200a20000200028008200208800820200220800220800020800800000808020a00200028828000000a08008020220800000020800008a00200a08028008800008800020208220800820808220220208000820028800200a00020200800008a00820200200000000820008800a08800000028020208020000020020800228800220800008228028020000800808820008000008208020228200200820008000020a00020000000800a00220808008200008a20800200200208200000220000000a20020008820008808820220000208800020008800a08220028028220208200808028220000a08000200020800020000020000a00028020028020008000000208820200828800208020000808000028200208000008020020008800808200220808208828028000000208808000800a08200020228800008028028000a00000220008020a00a00820028200020000800808000220a08028800020200000008020220000a00000820000020200820828200820208208028008020a08200800020220808a00000200800808028020200200a00820800208820200008800008200000020008008800008200028028220a08800820208200808800000020a20000208020220800200a28828000800000008020220820000008828008a00008a08000020a20800a20808208200000008800200800208200028200200000228800020020200808800208000000820828008220000808008000a00a08820800228020808228008020800200208020000000800220028228800000808000220a00008008008200820a08a00020000820808000820028000008a20800200a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a20008228000800828008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a2080020880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002

private def rest8 : List ℕ := []

private def rest7 : List ℕ := g7 ++ rest8

private def rest6 : List ℕ := g6 ++ rest7

private def rest5 : List ℕ := g5 ++ rest6

private def rest4 : List ℕ := g4 ++ rest5

private def rest3 : List ℕ := g3 ++ rest4

private def rest2 : List ℕ := g2 ++ rest3

private def rest1 : List ℕ := g1 ++ rest2

private def rest0 : List ℕ := g0 ++ rest1

private theorem complete_primes : MLm = rest0 := by decide +kernel

private noncomputable abbrev raw (A : ℕ) (ps : List ℕ) (rough mask : ℕ) := Joined.evaluate 31110 A 32768 (Prepared.rows 30110134441897 31110 32768 PLm NLm ps rough) mask

private def mask0_1 : ℕ := 0x2892d32104180884812122880104c100148108040a04121049120224a0410100820422584880094c00120010c001868120200044048825208800b04340025000824240848900100a6004022114c02086424c320061228005000940009104060104068008304840804a4900030d84024c04190022800434814096410920024002804100806430014186422c20510882004c024821300009941120a0430022910d209860a0034082520120010080900810006404c32816c008220a0430104c121021848848004120825108060840308004140a2192922c02010034986400500400c10100000d801048b0014812024094480082022d00014820894012024190c10912902804580086110820882024410894500c20100814182400486580010010d001200044020860104244108248840320a45900101848128a0400004800912580184c90800402580414814814c20120100480802c129804104221044301040840260040324065804108120100800a0026182130082134ca40945005020008948964205241800308065009240100261001224241900020849000804204220121108005a4480190d025800040b0814020802100090884030da04a4c929005100820a0034106830d02180082000c304264004308120204a4400080080000104020804116020082134c128028005865800008165028044a44b0082830126000004810412100130412910102024080086900c22c040140141024000a2514c021004001204a44a0104012880480c960024001061100b40108024020208129068220040304000800300061b08a40901000a2004482000c005a01a04b2100110820484802080912c060900b0004d100a2490826896010c004a44048825300801008048045008024108828060205061a48a08109008024344240065128020100240904224044808300140320001b4484880d308041048001825020a05048960068305a2080c001140029044b08900004201204000820848024221300149848204a00944a2802122804190c200160029020008841920109a6400480802c00886030480100d00400180810014d22084020036090110c801944a61125005000a0430092122d200000061864101240048928148001844140b2102402800484004800c120225a04209020320041800a68100105860240101004209a00244120844104004248921068001800a0c84104002526014020804012120500c208021124801140841901320000a0c30886100400414c02094400022124810902c12802014816100c22022004036090522180580000912912884104004100410c021b4084984022020414400880020d04120830902c02102020c10080900124410002894c20180030832092020004484420912410d82184c80104022902130092094820c220844828060120004b00b21065008201948a08145304024a0824190110c24490426980002882120410106122580120800894420082080c308108001020848a4102d225240148b40108004a60b00301148100a0520480800502c86134020012400022014c80906830802420030816000104410c02000500804100832890910526180002986002c04530000890d029801200b49000204a00004040028108a6080402900c00980404c90180932c000000060808001805904209048328004a40208824024040204049864021804200149120300265048300129021860a00020808301004040b0890120482510c04102822c200300001901101860a04840964204220100021908204201a0820114102126024816104112c044900b00049025041100269008104204a0082102d22d001908008924208a2414c040004104821040201024000a00b0430084c32006404894884d224041308101961104a0080486092120900004480984002180110890004810524004c22812100086414c22000022d021108068908201264304148808208205144a4000402880084490810502402104412992820404184012010010000434400182c029264800a48141104a00908348041000a40100801828325800b0820184000d82030c12002c000845a0010900d108060048b6004012502084096800122582420c040961100241040a2002030980180c84012520c224204061020008005200b20048000804308a00001100261848320008221825004000928328a40b4400112130106014c34814402d80034480980400482480880010410004404896180900d22010800084532122020024912020800420022982000c02110024906102420504082890020484180c00814d00082030090080500d260908828108225a41300060941320a44a4002890400806190800190520802124804084c00504424c92006502920480c120860101000040160041225041a0430980020880084006880d10886030020910402d205104849124305820840a0804902182080c02106402c001100200941104004908040940008040b00820104305001a08308820024204344809848004a20200809164020044a0830002022104580834010100420510436816810824114486890800c80000084086520082114810012420c80100000812910920410c02104130500410036000c00526420c20914832084584082112420104030c008840209824240048004009221048121040129060800b40808000004800948105324225008341940004204100209809021020a44940164205a0110c86184410124104c121129001224340000840021021040000140300a6420830082820c00410082102c309820b04909841001824248001148108064240b2002d009820a00a20025220060148a08044021040a0c101068024000100208921005000148208905208801340160068108a44a40300125120a04040b2004c30924104012810c12104100c169860104201100a01800100821908a08020221004000068920209244200b08065008a40040a6006900122090830880100086010c040069020a04004a4900532c84190034004022d82010416104c00922180c12814d028a2034890100c30c20510084084c104220908241921220844a00a4100d12c000044b4800120000500412980420082400c32802902120020414102802424100002814432404100402880820824584402110030084090820094100480514c82010c208224800a01060021040808860049129200148960940021200a0032006802c845a0426800d00804194080182502ca2414c040124004261800a00000100200a08040048308065908a6010510480530406180920404000400090002d001008309805025a20308809940301204244901005000800b4430082030906094830010512082080420812000ca01244a2010902c84124c80184502402130814192020120024882014812026494424184500d001800040009004a24004321868124240b4020990c00980114804096022820510814980c104820040a0910012022014006100932402400810880930404120004006800c80020006192022800020490016122520100880802010d245048228060120a40a0c90082100d06000036084502084080030990812ca4494086910000806090414980100d805244820060208a44a08801145109800804241820109020840808004320a4120800100802ca0130024002822184114820092000c02510400810c300a00a44b0110112980410806102400d02190022884012504480816810022c00094006080130402120ca4114020822430c960100100804000820008001264240320829324260040900841001041904300949200a4110420082d32902110420004002500000494194010106080010806d028244348020840200205840248148305064b08121060224800b0026102112184024c20804002102500c10892800486104402010412820000ca01005221260800b00104224040104360801120845840068129008801848141041000a0424c02116810802480c908100108800a0826080c101265140800848025a0410810014122884514020812122886004084990120c22410480804020402024412904102086400000186530026110096090920120180c00082110804020002112100480080c34084000c00134c92894010086580822110c029024244120845028204948a4880030104510c26112000c000a04a20005100841a0000182002c80124886184800ca05004a0902c12024020416006000504410882804900504420434116812480034402990502d00124020004502182010810192030826480c10104c020a00a4010180532002400806814c000860a08040908100804a4422092432400020420180522820400004002c001020048328068100a60944a01868025004948120149121004304101021024241840829004309040000a4104000d00100894006410ca24848a01025108824344a4002d009060048008105100201b00061061024805140a2910900406130490816400482120810810c109a2504ca00100021a40008361040028200840240045125a2120c121009100044200a40824301000948848821209220340821044201a0180492006d10806024496082020504410010814022402520024884122004190404810c22180184c04804422022010484194c209001a04800109120a00a4034184400d00404822810830426080822192010400100084102d10082004c90984100122104c92100420484520c208104009220b0084182832806400032814c020260a0020884030420004484092820086184880104520580534c021860305224a0010814112920030492184000400400832814822524480c12800022880434404810412906030c04900120480004416100c00c000000b2104c008a00004960849204225000940808104a2110800086810824084086110402980120480182002d22434002012810426420c809109029800b40320060300261908840804000221900100120308a4010086010922100020894110520882414084084420022120c00900102900410c30080530424080894004510084500020106122000590402092820d820a48208865000a21048108104105221040329164101000240100048121001800868144200240800221121300005a44868125105060b40a4014122020430c92880400c80120800102900006030cb0002922402584804880130020530834180110c844900009000024861804900144009200048048160200260840001061009824940801864221204900100040101041200169008108a40104a0892830084104480882500c004300100128000801a4ca0000c109a0494004106410c040840a60900205260a0c169009128004a0002090d205021100801944028004248001864005201a0412102010086400c26100100404184022800d00102180436810820880100024880922506080ca0006420520110082890c305224048029161108840140b4084020802480826814102400480c209140228a0030026080412c061344848020000200348921944208044004128109029004a4c300008308064840b20040004a61204161000200844a0400090c104801a0810094100922004086904c00800404432002112020420430104c029021008020849105a40108208928228005b00060025109820b0c349120020000100101068108820a44809005000a2400086006510c26004896000d001220300208948024200b40800

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def check0_0 : PLift (block 30110134441897 31110 983040 32768 PLm NLm g0 RLm (2^32768-1) = ⟨rough1, mask0_1, (-960456422 : ℤ), false⟩) := ⟨by decide +kernel⟩

private def mask0_2 : ℕ := 0x28929321040008048121220801048100100108040a04120049100224a0010100800422484880094400120010c001860120000044048825208800204340025000824200048100100a6004022014c02084424c22002122000500094000100406010406800030484080424900030980020c041900228004348140964109000040008040000060300141844228205008820044024821300009941020a0430022910d209060a0004082520120010080900810006404420812c008200a0410104c120000848848004120824108060800108004140a2192922c020100309864005004000100000009801008b0014802024094480082022d00014820894012024190c10812902004180082110820800024410804500c20100814182400486580010010c000200044020860104040108248840320a45900100848008a0400000800912480184c90800002580410804804800000100480002c12980010422104400104000026004012406080410812010080080026180110082134ca4094100502000894882400424180010806500020010026100122424100002004800080420422012110000584400190d021800000b0814020800100090884030ca04a4882900510080080034002830502180002000c104264000308120004a4400080000000104020804116020082134c128028005061800000065008040a44b0082830126000004810400100120412910102024080086900822c040140141024000a2514c021004001204a44a0104002880480c920024000061100340108004020200129068220040304000800300041b08a40901000a0004402000c004a01a04b2100100820484802080812c000900b00009100a2400826886010c004a04048825300800008040005008024100020000204021248a08109008024340040065128020100240900224044008300140320001b0084880d300041048001821000a05048940068301a0000c001140029044a08900004201204000020808024220300149840204a00104a2802122804190c20016002902000884092010104400480802c00806030400100d004001808100049200840000160901104800944a61125005000a0430090022c20000006186410120004882814800184414082002002000484004800c120205804209000320001800a68100105820040101004201a00244120844100000248921028001800a0c84104002524010020804012100500c208020124001100841900120000a0430886100000414402090400022124810900802802014016100c000200040260105201804000009129128841040040004108021b4084984022020414400880020d04020830802c02102020c10080100024410002094c20180010832092020004084420912410902084c80004020900030092094820c220044828060100004300b21064008201948a0810520402480824180110c24480426980002802120410106122500120800894000082080c30810800102084824002d225240148340108004a60b00301140100a0500480800502c82114020010400022014c80906830802400030814000104410802000500800100832880910526180002986000c045300008904028801200a49000204800004040008108a6080400900c00980404c90180822c000000060800001801904209008328004a40208000024040204049820021004200109120300264048200129021040200020808101004040b00101004805108041028224200300001901101860a04040844204220100021908200201a0820114102126024816104112c044900900041024001000249008104204a0082102d229001900008924208a04144040004104821040001024000a0090030080c12004404894084d204040308101961000a0080482082120900004400980002180110890004810024004020812100006414c22000022d021108068108201224204048800208204104a40004028800840908105024021044120928204040840020100100004344001824029224800a48141104800908248040000a40100801828325000b0820184000d82030c020028000805a0010900d108060048b6004010502084096800122580420c040961100240040a2002030980000c84002520c224204061000008005200b20048000804308a00001100201048320008221025004000928320040b4400012130106014430810000d80014480880400480480880010410004404892180800d22010800084512022020024912020000420022982000c02100024906102420504082080020484100c00814d00082030090080500d260908808108224a40300060941320a44a4002890400806090800110120802120800084c00104000492006500100480c120060101000040160041221041a0430980020880084006080d10886030020910402520410484912420580004000804102082080c020064028001100200941004004908040940008000b00020104305001800308820024204344808808004a20200801164020044a0830002022104400834000100420510436816810020114482880000c80000004082420082114810010020880100000812910920010c02104120500410036000c00126420c00914830084584082112420104030c008840208824200008004009221040120040129060800a00008000004800108101324025008340940004004100201809001020a44940164205a01104861044100241044100129001224340000840021021040000140300a24008300800208004100821024309820a00809841001820208001148000060200b2002d009000a00a20025220040148a08044021040a0c101068024000100208921001000108208805208801340120068108844a40100101120a04040b2004c30924104012010c12104100c149860104201100a00800100821908a08020221004000068920209244200b08005008a00040a6002800122010820800100086010c040069020a04004a4100512884190034004002582010414004c00922100c120145028a2034810100c10c00500084084c10420090824182122084420084100d12c000044b0800120000100412980400082400c32802100100020414102802424100002814032404100402800820824584000110030084080800094100480510c82000c200200800a0106002104000886004910920014816094002120080030000802c841a0426800d00804190080182502ca24144040124004260800a00000100200a0800004810806590826010100480530406100100404000400080002c001008309805025a20308809100301204244901005000000b4420082010106094830010402080080400812000ca0124482010902c84124480180102402130004192020120024882004802026484424184100d001800040009000a24004321068124040a4020090c00900110804094022820510814980c104820040a0110012020014004100932400400810880930404120004006000c80020004182022800000410012122520100880802010c245048228020120a40a0c90002100d04000006080502004080030190812420494084910000006010014980100d805244820060208a44a08801145109800804241820109020040808004220a0100800100802880020024000822184114020090000802510400010c300200244b0110102180410806002400d02180022884012004480816810022c00094002080130002120c24014020822030c160100000804000820000001264200320829324260040900801001041904100108200a41100200805329021104200040001000004941900101060800108069028240348020840200005840248148204064908101060224800b0026102112084024c00804002102500c00882800406104402010012820000c201005001260800b00004224040100260801020845840060129008001840141041000a0424c02116000802400c90810010080020826080c101265140800808021a0410810014122080514020800102002004084990120c22400480804020002004412900102086400000106530022110014090920120180c00002010804000002112100480080c34004000c00034c92894000086580822100c028024244120845028204940a48800301041108260100004000a04a20005100041a0000182002800024086080800ca05004a0102c02004000016006000504410082004900504400024116010480014402990502d00124020004502182010810192030822480810104c020a00a40101805320024008068148000020a08040900100804a4422010420400020420180422820400004002c001020008228068100a60944a01028025004848100049121004304100001004201840021004309040000a4104000c001008800064108a24848a0100510880434480002d009060048008005100001b00021060024805140a2910900404130480816400082100000010c109a2504ca00100001a40008361040000200840240044125021204120009100044200a0082030100094884882120922034082104420120180492006d10804004496082020504400000814022402500024880122004180404810c20080184c00800422022000480194c201000a0480010912020024034184400d00004802810830424080822112010400100080102d10002004c909841001220048921004204845204200004001200b00841828128060000220108020240a0020080030420004080092800086184880004520480534c021860305224a0010814112900030492180000400400832814822524480c10000022880434004810410906030c04800120480004416100c000000000b21040000a00004960849204225000040008104a21100000828108240840061104028801204801820029224340020128104264204809001028000b40020040300261908800804000021900000000308a4010084010102100020894110120802004080084400020120c009001009004104200805304200808940045100844000201061220001904020920205820a48208865000a21048108004105220040329124101000240100048121000800868144200240800221120300005804848025005060b40a0004122020430c82880400080120800100900006030c900029224025808008001300205308341800104844800008000020841804100144008000048048160200220840001041001824940801860221200900100040101001200061008108a4010480882030084104480882500c000300100128000801048a0000c109a0494000106410c040800a6090020526080c169001128004a0002080d00502110080184402800020800186000520180412102010084000c22100100404180022800500102100436800820880100024880922106080880006420520110080880c005204048008141108840140b4084000802400824814102400480c20900022880010026080412c061300848020000200308821944200044004120109029004a44300008108064800b00040004260204161000200044a0400090410480120810094100922000084904400800400432002110020020430000c028000008020041105a40108208928228005a00060025109820b08348120020000100101068108020a44801004000a2400080006510c26004096000d001020100208948020200a40000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def check0_1 : PLift (block 30110134441897 31110 983040 32768 PLm NLm g1 rough1 mask0_1 = ⟨rough2, mask0_2, (-972984390 : ℤ), false⟩) := ⟨by decide +kernel⟩

private def mask0_3 : ℕ := 0x20929320040000048121220801048100100008040a04120049000224a0010100800422404080094400120010c001820020000004048821208800204340025000824200048100100a6004022014c02080004c22002122000500084000100406010406000010484080420100030980020c041900208004348140864101000040008040000060300141844228205008820004024801300008841020200300229108209060a0004082520120010080900010006404420812c008200a0410104c100000848848004020824108060800108004140a2192902c020100309864005004000100000009801008b0014802004094480082022d00014020094010024190c10812900004180082110820800024410004500c20100010182400486580010010c000200040020860104000108248840120a45900100848008a0400000800112480084c90800000580410804804800000100480002c02980010422104400004000024004012406080410012000080080026180110082134ca0014100502000894882400424100010806400020010026100122424100002004800000420422012110000504400110d021800000a0810020800100090884030ca0484882900510080000034002830502180002000c104264000308120004a4400080000000104020800112020082134c128008001060800000025008040a4030082830024000004810400100120412810102024080086900822c040140141024000a2514c021000001204a4480104002080480c920024000061100340108000020200129048200040304000800300041308840901000a0004402000c004a01a04b2000000800480002080812c000900b00009100a2400826886010c004a04048825300800008040005000024100020000204021248a08009008020340040065128020100240900224044008300140220001b0004880d300041048001821000a05048940048301a00000001140028044a08800004201204000020808024220300148840200a00104a2802122804190c20016002802000084092010004400480802c00006030400100d004001008100009200840000160901104800944a6112400500080430010022420000006106410100004882814800184414082002002000484004800c120205004209000300000000868100105820040101004000a00240020844100000248921028001800a0c84104002524010020804012100500c208020124001100040900120000a0030006100000410400090000022124810900802800014016100c000200000240105201804000009129128841040040004108021b4084984022000414400880020d04020830802400102020c10080100024410000094c201800108320120200040044201124109020848800040209000300920108208220044828060100004300b0106400020194880810420402480820180110c24480026980002802120410102122400120800894000082080c30810800102004824000d224240148340108004a60b00301040100a0500480800502082104020010400022014c809068108024000300140001044008020005008001008328809105261800029060004045300008904028801200a49000204800004040000108a6080400900c00980404c90180022c000000060800000801804209008220004a40208000024040204049820021004200108120300204048200129021040200020808101004040b00101004804108041008204200300001801101860200040040204220100021908200201a0820114100126020016104112c044900100040004001000249008104204a0082100d229001900008824208804144040004104821000001024000a0090030000812004404890084d204040308101961000a0080482082120900000400980002180010890004810024004020812100002414c200000229021108068000001204204048800208004104240004028800040908105024021044120908204040800020100100004344001824029224800a48141104800908240040000a40100801828321000a0820184000d82030c020028000805a0010900d108060008b6004010502084096800022580020c040920100240040a2002010980000c84002120c224204061000008005200b20040000804108a00001000201048320008221024004000928320040b4400012110106004430810000d80014480880400480480800010410004004092080800d02010800084512022020024912000000400022882000802100024906102420500082080000484100c00814d00082010090080500d260908808108224840300020941320a04a4002890400804090800110120802120800084c00104000092006500100400c120060101000040160041221001a0410980020880084002080d108820300009104020000104849124205800040008041020820800020064028001100200941004004908040940008000b00020104305001800308820024204144808808000220200801164020044a0030002022104000824000100420510436816810020104482880000c80000004082420082114810010000880000000810110920010c02104120500410032000c00126420c00904830004584002112020100030c008840208820200008004009221040120040129060800800008000004800008100224025008240940004004000201809000000a44940164201a01104861044100241040100129001224300000840021021040000000300a24008300800208004100821024301820a00809841001820008001108000060200b2002d001000a00a20021220000148a0004402104080c101068024000100008821001000100208005208001340120060108044840100101120a0404022004c30924104012010c100041004049860104201100a00800100820108a08020221004000060120209244200b08005008a00040a6002800122010820800100086010c040069020a04004a4100510884190034004002082000414000c009221004120145028a2034810100410c00500084084810420090824082122084420084100d12c000044b0800120000100412980400082400c32802100100020410102800424100000814032404100402800820024584000110030084000800094100480510882000c200200800a01060021040008860049109200108140940021200800300008024800a0426800c00800180080182502ca24144040124004260800a00000000200a0800004800804490026010000480530406100000404000400000002c001008309805025a20308001100301204240901005000000a4420082010106094830010002080080400802000c80124482010102c84124000180102402130004090020120024882004802026484424104000d001800040009000220004321068124040a0020080c00900110804094022820510804180c10482004020110012020014004100932400400800880930404120004006000c800000041820228000004100121224201008808020108245048208020120a40a0c90002100d00000006080502004080030190812020490084910000006010014980100d005244820060208a44208801041109800804241820109020040808004220a01008001000028800200240008221841040200800000025100000104100200044a0110102100410806002400502100020884002004480816810022c00094000080030002120c24010020822030c160100000804000820000001264200320829324260040900801001041804100108200a41100200804329021104200040001000004941900101060800108069028040348020840200004800240148204064908101060004800b0022102112084024c00804002102500c00080800406104402010012820000c201005001260800b00004224040100040801020845840060109008001800141041000a0424c00116000802000890810010000020822080c101221140800808021a0410810014022080410020800102002004084990120c22400480804020002004412900102086400000106520022110014090900120180c00002010804000002102100080000c34004000c00030892894000086080022100c028024244020845028004940208800301001108260100000000a04820005100001a0000182002800024086080800ca05004a0102c02004000014006000504400082004900404400024116010480014402990502d00124020000402180010800192030822480810104c020a00a40101005200004008068148000020a08040900100804a44220104204000204201804228204000040028001020008228068100a60944801028025004848100049121004104100001004200840021004309040000a4100000c001008800064108a20848a0000510080434480002d009060048008005100001b00020040024805140a2910900404130480816400082100000010c10922404ca00100000240008361040000200800240044125021204000001100044200a0002030100014084082020922034082104420120180492006d10804004496082000504400000814022402500004880022004180404810c00080084c00800422020000480194c20100020480010112020020030184400d00004802810830424080822110010400100080102d10002004c909841001200048921004204845204200004001200a00001828128040000220108020240a0020080030420004080012800006184880004520480534c021860304220a0010814112900020490180000400400822014822520480410000002800414004800410102030c04800120480004416100c000000000b21040000a00004160049200225000040008104821100000828108240840061104008801200801820029224340020128104260204809001028000b40020040200260908800804000021900000000108a40100840001021000208841101208020040800844000000204009000009004104000805204000808940001000844000201061220001904020120205820a48208865000a2104810800410122004032902410100024010004812100080086810420024080022110030000580484802500406094020004122020430c82880400080120800100900006030480002922402580800800130020530834080010480480000800000084180410014000800004000816020022084000104100182094080186022120010010004010100120006100010884010480882030084100480882100c000300000120000801048800008109a0494000106410c04080082090020526000c169000128004a0002080d00502110080184002800020800086000520180402102010000000c22100100404180022800500102100414800820880100024800922004080080002020520110080880c005204048000141100840140b4084000802000804014102400480c20900022880010026080412c061300848020000200308801944200044004120101029004244300008008064800b00000000260204160000200044a0400090410480120810094000922000084104400800400432002110020020430000c028000008020041101a40108208828208005a00060025109820b08348120020000000101068100020a44801004000a2400080006510c24000092000d001020100208140020000a40000

namespace Micro0_2
private def primes0 : List Nat := [521,523,541,547,557,563]

private def r1 := rough2 - removedBits 6 0x119822d044608741058209

private def m1 := mask0_2 - removedBits 92 0xfc95f187d97fa8bf097d573a5471ffddcbbb1f710edb9da71a7fb4936870cea195b71f36219c3677f1ef735dbcb5cf6a32cd359a5b0b75ad2a0ad405a3e542ea78a4eb196b32a7e4c1474f8d41148226542668244fc5de303c50781ee7a5bde35b76810ce11919b02a5b3eb511675acdb5968a429442a7364dda9a4d329227d3f9a7aa8eec9da036a668fcc2097be297450c09fd93ac257e364861c0a0b13f2255c3f707880ada0e1018001cd

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit0 : PLift (block 30110134441897 31110 983040 32768 PLm NLm primes0 rough2 mask0_2 = ⟨r1, m1, (-100468287 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes1 : List Nat := [569,571,577,587,593,599]

private def r2 := r1 - removedBits 6 0x12b82510496090411d8239

private def m2 := m1 - removedBits 88 0xfff7fcd3f71fcddf6fded97a5df3bce66fc8e787f70f2da17ab43512e9ffcf9d9cd72f0e41fbfc37ea6f9b5e31badd73f6e0dd9c4aeef594aa935247a3c13e9e5dd4b9691e71c322b3448a864b0a7a109404d7d46f8d1eefbc627204df81b55b5486970c99d844afba5f4cbb716b7aaf84f4a92051f99fdf39dc7350e5f9b1735086330b0715e927a64e488fc8fa81eba3cc86aa8cf9161422d444386710c9c192820981dc

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit1 : PLift (block 30110134441897 31110 983040 32768 PLm NLm primes1 r1 m1 = ⟨r2, m2, (-92188295 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes2 : List Nat := [601,607,613,617,619,631]

private def r3 := r2 - removedBits 6 0x13b826b04d2099412f8259

private def m3 := m2 - removedBits 78 0x3f457cb3f691dd6fba974f9e5afca5b8166dc7da1dadcb557e93ccdc7973f20a6392c3537b52e69dca8b4d16336bdd57b7aeb353c2a0dd09aa0ab407a6dacc4192fb1c7a302c3ac8316ff3df8a3de37942edf9d1337ef6d68d88da27b332629ac3914eca98e4f4297b125e22ce40ea8180d8c1a1b33f05ec8aa993dd23bc42548320e361a102e6833185c70ace0fb01030095

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit2 : PLift (block 30110134441897 31110 983040 32768 PLm NLm primes2 r2 m2 = ⟨r3, m3, (-86345282 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes3 : List Nat := [641,643,647,653,659,661]

private def r4 := r3 - removedBits 6 0x14a8293051a0a1c1418281

private def m4 := m3 - removedBits 63 0x1fdc3e987ceff847ec0bbf6f78bdf99ae433f5e564c7af8ebb1d0e04eb80f6306bb056edabf551968684f899a0d28663cfc4f386b1035e03bbff87ef6faf5cc9b7e668a4cbb996c30aa5e7eb7213aca676475c8df112b215c3fa07f04e0c9b4835945a74a0513c51f023b0c6778bb814ce10bc1698033

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit3 : PLift (block 30110134441897 31110 983040 32768 PLm NLm primes3 r3 m3 = ⟨r4, m4, (-80619223 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes4 : List Nat := [673,677,683,691,701,709]

private def r5 := r4 - removedBits 6 0x16282bd05660aac15282a1

private def m5 := m4 - removedBits 67 0x1fa03f337d79f689e743c4cf5d1e88dc2d784c6e4ed7efa2b344be60bcb838d07071e0cfb12961ceb01d5cea61542526f54ddf9a391e8a2f845d1827b029a0493fa77ed6fa71c2936b968eecced76b2e235b0cb1014ca297f511e9b1935d2130411c7914c70988d2e5a5870a9d939b22183f5459b07bc0ece19e02bf008a

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit4 : PLift (block 30110134441897 31110 983040 32768 PLm NLm primes4 r4 m4 = ⟨r5, m5, (-75270116 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes5 : List Nat := [719,727,733,739,743,751]

private def r6 := r5 - removedBits 6 0x17782e705c60b7416b82cf

private def m6 := m5 - removedBits 85 0x7fcbf64dec03cacf83ff053db8bb5b743fdc2ba6f341be71fcba1953b2a462edc20f80fafca5f6abc4175bec765852afa35a76a3f54209ec9374265b4c9597ab23ca2e7c50b88030cb217942147ebaf8cde1b3bbb7698e51dbd0357e6942d00577badb05992b02954e2931525a99392e7241446e68bdd0441a0730f05ffcbef9613298851a49550fc31ed03cd861f89ae12d024b4368847907740ea80a00117

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit5 : PLift (block 30110134441897 31110 983040 32768 PLm NLm primes5 r5 m5 = ⟨r6, m6, (-69570732 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes6 : List Nat := [757,761,769,773,787,797]

private def r7 := r6 - removedBits 6 0x18e8313060a0c0417c82f5

private def m7 := m6 - removedBits 56 0xffc1fb6fe1a7689ec2fd7f3a8c72a4e09fc0977876d2cda3b8f6f17d6149c13d793edafda9cb4c761aaa25512a9d31385e56949a193011f3626f3eb8708adea9b4835af69dcce3d93631b84ba88cc1186a1893a8c51e08b90fcc1c182da4589899210c81d8803f003b

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit6 : PLift (block 30110134441897 31110 983040 32768 PLm NLm primes6 r6 m6 = ⟨r7, m7, (-65108822 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes7 : List Nat := [809,811,821,823,827,829]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit7 : PLift (block 30110134441897 31110 983040 32768 PLm NLm primes7 r7 m7 = ⟨rough3, mask0_3, (-61011111 : Int), false⟩) := ⟨by decide +kernel⟩

private theorem join7 : block 30110134441897 31110 983040 32768 PLm NLm (primes7) r7 m7 = ⟨rough3, mask0_3, (-61011111 : Int), false⟩ :=
  unit7.down

private theorem join6 : block 30110134441897 31110 983040 32768 PLm NLm (primes6 ++ primes7) r6 m6 = ⟨rough3, mask0_3, (-126119933 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit6.down join7

private theorem join5 : block 30110134441897 31110 983040 32768 PLm NLm (primes5 ++ primes6 ++ primes7) r5 m5 = ⟨rough3, mask0_3, (-195690665 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit5.down join6

private theorem join4 : block 30110134441897 31110 983040 32768 PLm NLm (primes4 ++ primes5 ++ primes6 ++ primes7) r4 m4 = ⟨rough3, mask0_3, (-270960781 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit4.down join5

private theorem join3 : block 30110134441897 31110 983040 32768 PLm NLm (primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r3 m3 = ⟨rough3, mask0_3, (-351580004 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit3.down join4

private theorem join2 : block 30110134441897 31110 983040 32768 PLm NLm (primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r2 m2 = ⟨rough3, mask0_3, (-437925286 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit2.down join3

private theorem join1 : block 30110134441897 31110 983040 32768 PLm NLm (primes1 ++ primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r1 m1 = ⟨rough3, mask0_3, (-530113581 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit1.down join2

private theorem join0 : block 30110134441897 31110 983040 32768 PLm NLm (primes0 ++ primes1 ++ primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) rough2 mask0_2 = ⟨rough3, mask0_3, (-630581868 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit0.down join1

theorem registered_group : block 30110134441897 31110 983040 32768 PLm NLm g2 rough2 mask0_2 = ⟨rough3, mask0_3, (-630581868 : Int), false⟩ := join0
end Micro0_2

private noncomputable def check0_2 : PLift (block 30110134441897 31110 983040 32768 PLm NLm g2 rough2 mask0_2 = ⟨rough3, mask0_3, (-630581868 : ℤ), false⟩) := ⟨Micro0_2.registered_group⟩

private def mask0_4 : ℕ := 0x20921320040000048121220801048100100008040a04120049000224a0010100800422404080084400120010c001800000000004008821208800204340025000804200048100100a6004022014c02000004c22002122000500084000100406010406000010484080420100030980020c041900208000348100864101000040008040000060200141800228205008020004024801300008841020200300029108201060a0004002420020010080900010006404420012c008200a0410104c000000848848004020804108060800108004140a0182902c020100301864005004000100000009800008b0014002004094480082022900014020094010020190c10012900004180082110820800024410004500c20100010182000486480010010c000200040020860104000108248840120845900100848008a0400000800112480080c90800000580410804804800000100480002c02180010422104400004000020004012406080410012000080080026180110082134c80014100502000894882000424100010806400020010026100122424100002004800000420420000110000504400110c02180000020800020000100010884020ca0480882900510080000034002830502180000000c104264000308120004a4400080000000104020800112020082134c128008001040800000024008040a4030082830024000004810400100120410010102024000086900822c040140141024000a2514c02000000000424480100002080480c920024000061100340008000020000129040200040304000800300041308840901000a0004402000c004a01a04b2000000800480002080812c000900b0000910082400826886010c004a04048825300800008000005000024100020000204020248a08009008020340040045128020100240100224044008300140200001b0004880d000041048001021000a05048940048301a00000001140008044a08800004201200000020800024220300148800200a00104a2802122800190c20016002802000084082010004400080802c000020304001009004001008100009200840000160901104800944a6112400500080030010022420000004106410100004882814800184410082002002000484004800c120205004209000300000000868100005800040001004000a00240020844100000248921028001800a0c04104002424010020804010100500c208020124001000040900120000a0030006100000410400090000022124010800802800014016100c000200000240105201804000008129108841040040004108021b4084984022000414400880020d04000030802400002000c10080100024410000094c201800108320120200040044201124109020840800040201000300920100208220044808060100004300b0106400020190880810420402080820180110c24400026180002802120410002122400120800894000082080830000800102004824000d024200148340108004a60900301040100a0500480800502082104020010400022014c809068008024000300140001044008020005008001008128809101261800029060004045300008904028801200a4100020480000404000010826080400800c00980404c90180020c000000060800000801804209008220004240208000024040204049820021004200108120300204048200129021040200020800101004000b00101004804108041008204200200001801101840200040040204220100021908200201a08201141001260200160000120044900100000000000000049008104204a0082100c209001800000824208804144040004104821000001024000a0090030000812004404890084d204040308101961000a0080482082120900000400980002180000890004810024004000812100002414c200000229021008068000001204204040800200004104240004028800040908105020021044120908004040000020100100004344001824021024800a48141104800908240040000a4010080182832100020020184000d82030c020028000805a0010100d008060008b6004000502084096800022580020c000920100240040a2002010900000c84002120c204204061000008001200b20040000804008a00000000201048320008221024004000828320040b4400012110106004030810000880014480880400080480800010410004004092080800d02010800084112022020004912000000400022882000802100024906100420500082080000404100c00814d00082010090080500d260908800108224840100020941320a04a4002090400804090800110120802100800084c00104000090006400100400c02002010100004016004122100120410980020880084000080d008820300009104020000104849124205800040000041020820800020024028001100200941004004908000940008000b00020104305001800308820024204144808808000220200801164020044a0030002022000000824000100420410436812810020100482880000c80000004082420082114010010000880000000810110920000802104120500410032000c00126400c00904830004584002112020100010c008040208820200008004009221040100040129060800800008000004800008100204025008240940004004000201809000000804940164201801104861044100241040100128001204300000840021021040000000300a24000300800208004100821024301820a00809841001820008001108000020200a2002d001000a00a20021220000108a00044021040808101068024000100000821001000100208005208000340120060108044840100101120a0404022004c30824104012010c100041000048860104201100a00800100020108a08020221004000060120209244200908001008a00040a20028001220108208000000860108040069020804004a4100510884190034004002002000414000c00822100410010502882034810100410800500084084810420090824082122084420084100d12c000044b0800120000100412900400082400c32802100100020410102000424100000814032404100402800800024584000110030084000800094100480510880000c200200000a0106002104000886004910920000814084002120080030000800480080426800c00800180080180502ca24144040024004260800200000000200a0800000800804490026010000480530406100000404000400000002c001008309805025a00308001100301204240101001000000a4420082010106094830010002080080400802000c80104482010100c80124000180102402130004090020100024882004802020484424104000d001800040009000220004321068124040a0020080400900110804094002820510804180c10482004020110012020014004100912400400800880830404120004006000c800000041820228000004100121224201008808020000245048208020120a0020c80002100900000006080502004080030190812020490084910000006010014980000d005244820060208a44208801041009800804241820008020040808004220a01008001000028800200240008221800040200800000024100000104100200040a0110102100410806002400502100020880002004480012800022c00094000080030002120c24010020822030c160100000804000820000001260200320829324260040900001001041800100108200a41100200804329021104200040000000004941900100060000100069028040348020840200004800240148204060908101040004800b0022102112080024c00804002102500c00080800406104402010012800000c001005001260800300004024040100040801020845840060109008001800141041000a0424400106000002000090810010000020822080c101221140800808021a0410810014022080410020800102000004084980100c22400480800000000004012900102086000000102520022110014090900120180c00002010800000002102100080000c34004000c00030892884000086080002100c028024244020845028004840208800301001108260100000000a04820005100001a0000182002800024086080800c205004a0102c02004000014006000404000080004900404400024116010480014402990502d001240200004021000108001920308224808101044020a00a40101005200000000068148000020a08040900100804a44220104204000204201804228204000040020001020008228068100a60844800028025004848100049121000104100001004200840021004309040000a41000004000008800064108a20040a0000510080434480002d00906004800800500000130002004002480514082910900404130480816400082100000010c10922404ca00100000240008360000000200800240044125001204000001100044200a0002030100014004082020922034082104420120180492006c10804004496080000504400000814022400500000880022004180404810c00080004c00800422020000480194c20100020480010110020000030184400d00004802810830424000822110010400100080002d10002004c909841001200048921004204845004200004001200a00001808128040000220108020240a0020080030420000080012800006184880004520480134c021860304220a0010814112900020490180000400400822010820420480410000002800414004800400102010c04800120480004406100c000000000b20040000a00004060049200225000040008104821100000828108240800061104008001200801820021204340020120104260204809001028000b40020000200260908800804000021900000000108a40000840001001000208841100208020040800844000000204001000009004104000805204000808940001000844000201061220001804020120004820a48208865000a2104810800410122004032900410100024010004810100080006810420024080022110030000580484802500406014020004122020420c82800400080020800100900006010480002122402580800800130020530834080010480480000800000084180410014000800000000806020022084000104100102094080186022120010010004010100100006100010884010480882030000100480882100c00030000012000080100880000810980094000106400c04080082090020126000c169000128004a0002080d00502110080104002800020800084000520180400102010000000c22100100404100022000500102100404800820880100024800822004080080002020520110080880c005200008000141100840140b0000000802000804014102400480c209000228000100060804120060100008020000200308801944200044004120100029004244300008008064800b00000000260204160000200044a0400090410480020810094000920000084104400800400432002110020020430000c028000008020041101240008008828208005a00060025109820b08348120000000000101068000020a44801000000a2400080006110c24000092000d001020100208140020000a00000

namespace Micro0_3
private def primes0 : List Nat := [839,853,857,859,863,877]

private def r1 := rough3 - removedBits 6 0x1b6835f06b60d641aa8347

private def m1 := mask0_3 - removedBits 64 0xfd91eae3c55f81eecfbcfeb988726bddadb87f4eee936d0b599fb0d25f2bbd057186d965879af515e4eb665438a2af39ba6b0cccd962b2b26513c6238635042a07a3dad7848e33dba6371f6acccfb57682e8c5a94ac7d29f21e33f6670dcc7a98de2cb23edc76c0dc1190828a438586d40bec132025d8203

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit0 : PLift (block 30110134441897 31110 983040 32768 PLm NLm primes0 rough3 mask0_3 = ⟨r1, m1, (-57440838 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes1 : List Nat := [881,883,887,907,911,919]

private def r2 := r1 - removedBits 6 0x1cb838f07160ddc1b98371

private def m2 := m1 - removedBits 52 0xfcb5eb3fd06796df2c9ca1f91b7074dfa3be9f4c9682ec3978656f9fde77bbab6b76bb356e8a9d9412e804cfca92471ca239145b08b550119f4a3cd5775cb74950c26e44da694591b6a14d389861dcab31410271247cc65389360f6a1a1028782ed

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit1 : PLift (block 30110134441897 31110 983040 32768 PLm NLm primes1 r1 m1 = ⟨r2, m2, (-54157821 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes2 : List Nat := [929,937,941,947,953,967]

private def r3 := r2 - removedBits 6 0x1e383b907660eb41d483a1

private def m3 := m2 - removedBits 58 0x3f3efc52f76deb13c01f4fae599c6c784ee96fcb5196132146299c3a37bb2f0d5cfcb4a7650ebc951dba21138ca645c8de8dc110e61d4c2ed85090219df2b8547078c17d8282cbe592eadd952a27c94af895c5292a16c35e86a64bea974b2df050888dd8cbc162c2c004848155

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit2 : PLift (block 30110134441897 31110 983040 32768 PLm NLm primes2 r2 m2 = ⟨r3, m3, (-50932853 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes3 : List Nat := [971,977,983,991,997,1009]

private def r4 := r3 - removedBits 6 0x1f883e507be0f5c1e883cb

private def m4 := m3 - removedBits 56 0xf62be707c6675f6de01b9836096b51d637aa5754a6599c6df827efbf57a2af395ce69e9d35a9b152fce5e4cab890e4fffde2fbc056f0ad5eda4ab462675ccb4d858303251cc939903d9fbe3a6e74a0df69aee329253d88c58da311b01fdc2f7059a09ae10b00fa00e6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit3 : PLift (block 30110134441897 31110 983040 32768 PLm NLm primes3 r3 m3 = ⟨r4, m4, (-47983018 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes4 : List Nat := [1013,1019,1021,1031,1033,1039]

private def r5 := r4 - removedBits 6 0x2078409080e0ff41fd83f5

private def m5 := m4 - removedBits 43 0x1fa27d7bfa5bee51cc67986f298de31a99f39762acc09779c2e215b4fb1595aeea52d2a19d252dedfce3bfa6fe2d1b5948b0665d28abc9505a6f73bbc50549d011b120403ab06138aaf0f0a1c7c1920012

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit4 : PLift (block 30110134441897 31110 983040 32768 PLm NLm primes4 r4 m4 = ⟨r5, m5, (-45473630 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes5 : List Nat := [1049,1051,1061,1063,1069,1087]

private def r6 := r5 - removedBits 6 0x21f842d084e109420d8419

private def m6 := m5 - removedBits 51 0x1ffbfe1f7bd4f775e18bba17449df9fbbf7566e806c6c15b86992d1e3a2893da277c4a9095051a7a18ec2717c7ef481d0bb8f96da4d7258d230ab5e98b641642295a4b3a94d521b1e503c7873acbe0911620f8415467d89bf0b4c135826280aa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit5 : PLift (block 30110134441897 31110 983040 32768 PLm NLm primes5 r5 m5 = ⟨r6, m6, (-43333832 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes6 : List Nat := [1091,1093,1097,1103,1109,1117]

private def r7 := r6 - removedBits 6 0x22e8455089e11242228443

private def m7 := m6 - removedBits 36 0xfbf3f61faabeef3d94ba213374dfb2b2455d22987d2a7898307adf7a3d9a7adcf3f9d4bb3ad63bab23941aa7e3498c8c00f559a0f2c024bf09640e091374240825b011c

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit6 : PLift (block 30110134441897 31110 983040 32768 PLm NLm primes6 r6 m6 = ⟨r7, m7, (-41357820 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes7 : List Nat := [1123,1129,1151,1153,1163,1171]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit7 : PLift (block 30110134441897 31110 983040 32768 PLm NLm primes7 r7 m7 = ⟨rough4, mask0_4, (-39201118 : Int), false⟩) := ⟨by decide +kernel⟩

private theorem join7 : block 30110134441897 31110 983040 32768 PLm NLm (primes7) r7 m7 = ⟨rough4, mask0_4, (-39201118 : Int), false⟩ :=
  unit7.down

private theorem join6 : block 30110134441897 31110 983040 32768 PLm NLm (primes6 ++ primes7) r6 m6 = ⟨rough4, mask0_4, (-80558938 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit6.down join7

private theorem join5 : block 30110134441897 31110 983040 32768 PLm NLm (primes5 ++ primes6 ++ primes7) r5 m5 = ⟨rough4, mask0_4, (-123892770 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit5.down join6

private theorem join4 : block 30110134441897 31110 983040 32768 PLm NLm (primes4 ++ primes5 ++ primes6 ++ primes7) r4 m4 = ⟨rough4, mask0_4, (-169366400 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit4.down join5

private theorem join3 : block 30110134441897 31110 983040 32768 PLm NLm (primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r3 m3 = ⟨rough4, mask0_4, (-217349418 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit3.down join4

private theorem join2 : block 30110134441897 31110 983040 32768 PLm NLm (primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r2 m2 = ⟨rough4, mask0_4, (-268282271 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit2.down join3

private theorem join1 : block 30110134441897 31110 983040 32768 PLm NLm (primes1 ++ primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r1 m1 = ⟨rough4, mask0_4, (-322440092 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit1.down join2

private theorem join0 : block 30110134441897 31110 983040 32768 PLm NLm (primes0 ++ primes1 ++ primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) rough3 mask0_3 = ⟨rough4, mask0_4, (-379880930 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit0.down join1

theorem registered_group : block 30110134441897 31110 983040 32768 PLm NLm g3 rough3 mask0_3 = ⟨rough4, mask0_4, (-379880930 : Int), false⟩ := join0
end Micro0_3

private noncomputable def check0_3 : PLift (block 30110134441897 31110 983040 32768 PLm NLm g3 rough3 mask0_3 = ⟨rough4, mask0_4, (-379880930 : ℤ), false⟩) := ⟨Micro0_3.registered_group⟩

private def mask0_5 : ℕ := 0x20921320040000048121020801048000100008040a04120049000220a0010100800422404080080400120010c001800000000004000821208800204340021000804200048100100a6004022014c02000004c22002122000500084000100406010406000010484080020100030980020c041900008000348100864101000040008040000060200141800228205008020004024801300008841020200300029108201060a0004002420020010080900010006404400012c008200a0410104400000084884800402080410806080010800414080182902c020000301864005004000100000009800008b0014002004094480082022900014020094010020190410012900004180082110820800024410004100c20100010182000486480010010c000200040020840104000108248840120845900100848008a0400000800102400080c90800000580410804804800000100480002c02180010422104400004000020004012406080400012000080080024180110082134c80014100502000894882000424100010806400020010026100122424100002004800000420400000100000404400110c02180000020800020000100000880020ca0480802000410080000034002830402180000000c104264000308120004a4400080000000104020800112020002134c120008001040800000024008040a4030002830024000004810400100120410010102024000082900822c040140141024000a2510c02000000000424480100002080480c920024000061100340008000020000129040000040304000800300041308840901000a0004400000c004201a0432000000800480002080812c000900b0000910082400826886010c004a04048825100800008000005000024100020000204020248a08009008020340040041128020100240100224044008300140200001b0004880d000041048001021000a05048900048301a00000001140008044a08800004201200000020800024220300148800200a0010422802122800190820016000802000084082010000400080802c000020300001009004001008100009200840000160900104800944a6112400500080030010022420000004106410100004882814800184410082002002000484004800c100004004209000300000000868100005800040001004000a00240020844100000248921028001800a0c04104002424010020804010100500c208020124001000040900120000a0010006100000410400090000022124010800802800014016100c000200000240001201804000008129008841040040004108021b4004984022000414400880020d04000030802400002000c10080100024410000094c201800108320120200040044000124108020840800040201000300920100208220044808060000004300b0104400020190880810420402080820180110424400026180002802120410002122000120800894000082080830000800102004804000d024200048340108004a60900301040100a0500480800502082104020010400022014c809068008024000300140001044008020001008001008128809101261800029060004045200008904028801200a4100020480000404000010826080400800c009804048901800204000000060800000801804209008220004240208000024040204049820021004200108120300204048200129000040200020800101004000b00101004804108041008204200200001801101840200040040204220100021908200201a0820114100126020016000012004490000000000000000004900810420480002100c209000800000820208804144040004104821000001024000a0090030000812004404890084d204000308101961000a00804820821209000004008800021000000900048100240040008121000024148200000229021008068000001204204000800200004104240004028800000908105020021044120908004040000020100100004344001824021024800a48141104800908240040000a4010080182832100020020184000d82030c020028000805a0010100d008060008b6004000502084096800020580020c000920100240040a2002010900000c04002120c204204061000008001200b20040000804008a00000000201048320008220024004000028320040b4400012110106004030810000880014480080400080480800010410004004092080800d02010800084112022020004912000000400022882000802100024906100420500082080000404100c00814c00082010080080500d260108800108204840100020941320a0424002090400804090800110120802100800080c00104000090006400100400c02002010000000016004122100120410980020880084000080d008020300009104020000104849124205800040000041020820800020024028001100200941004004108000940008000b00020104305001800308820024204104808808000220200001164020044a0030002022000000824000100420410436812810020100482880000c80000004080400002114010010000880000000810010920000802104120500410032000c00126400c009048300045840021120201000104008040208820200008004009201040000040129060800800008000004800008100204025008240940004004000201809000000804940164201801104861044100241000100128001204300000840021021040000000300a24000300800200004100821024201820a00009841001820008001008000020200a2002d001000a00a20021020000108a00044021040808101068024000100000821001000100208005208000340120060108044840100101120a0404022004c30804104012010c100041000048860104201100a00800100020108a08020221004000060120209244200908001008a00040a20028001220108208000000860108040061020804004a4100510884190034004002002000414000c00822100410010502882034810100010800500084084810420090824082122084020084100d12c000044b0800120000100412900400002400c32802100100020410102000424100000814032404100402800800024584000110010084000800094100480500880000c200200000a0106002104000886004900920000810084002120080030000800480080422800c00800180080180502ca20144040024004260800200000000200a0800000800804490026010000480520406100000404000400000002c001008309805025a00308001100301204240101001000000a4420082010106094830010002080080400802000c80000082010100c80124000180102402130004090020100024882004802020484404104000d001800040009000220004321020024040a0020080400900110800094002820510804180c10402004020110012020014004100912400400800880830404120004006000c800000041820228000004100121220201008808020000245048208020120a0000c80002000900000006080502004080030090812020490084910000006010010980000d005244820060208a44208801040009800804241820008020040808000220a01000001000028800200240008221800040200800000024100000104100200040a0110102100010806002400502100020880002004400012800022c00094000080010002120c24010020822030c160100000804000820000001260200320829324260040900001001041800100108200a41000200804329001104200040000000004941900100060000100069028040348020840200004000240148204040908101040004800b0022102112080024c00804002102500c00080800406104400010012800000c001005001260800300004024040100040801020845040040109008001800141041000a0424400106000002000090810010000020822080c101001040800808001a0410810014022080410020800102000004084880100c22400480800000000004012900102086000000102520022110014090900120180c00002010800000002102100080000834004000c00030892884000086080002100c028024244020845028004840208000301001108260100000000a04820005100001a0000182002800020086080800c205004a0102c02004000014006000400000080004900404400024116010480014402990502d001240200004021000108001920308224808101044000a00a40101004200000000068148000020a08040900100804a44220104204000204201804228204000040020001020008228068100a60844800028025004848100041121000104100001004200840001004109040000241000004000008800064108a20040a0000510080434480002d00106004800800500000130002004002080514082910900404130480816400080100000010c10920400ca00100000240008360000000200800240044125001200000001100044200a0002030100014004082020922034082104420120180492006c10804004496080000504000000814022400500000880022004080404810c00080004c00800422020000480194c20100020480010110020000020184400d00004802800820424000822110010400000080002d10002004c909841001200048921004204841004200000001200a0000180812804000022010802020020020080030420000080012800006184880004520480124c021860304220a0010814112900020490080000400400822010820420480410000002800414004800400102010c048001204800044061004000000000b20040000800004060049200225000040008104820100000828108240800041104008001200801820021204340020120104260004809001028000b00020000000260908800804000021900000000108a40000840001001000208841100208020040800844000000204001000009004104000801204000808940001000844000201061220001804020120004820a40208864000a0004810800410122004032900400100024010004810100080006810420024080022110030000180484802500006014000004122020420c82800400080020800100900006010480002122402180800800110020530834080010480480000800000084180410014000800000000806020022084000104100102094080186022120010010004010100100006100010804010480882020000100480882100c00030000012000000100880000810980014000106400c04080082090020126000c14900012800480002080d00502110080104002800020800084000520180400102010000000c22100100404100022000500102100404800820880100024800822004000080002020500110080880c005200008000141100840140b0000000802000804004102400480c201000228000100060804120060100008020000200308801944200044004120100029004244300008008064800b0000000022020416000020004420400090410480020810090000920000084100400800400432002110020020430000c028000008020041100240008008828208004a00060025109800b08348120000000000101068000020a44801000000a2400080006110c24000092000d000020100208040020000a00000

namespace Micro0_4
private def primes0 : List Nat := [1181,1187,1193,1201,1213,1217]

private def r1 := rough4 - removedBits 6 0x26084bd096212a4251849d

private def m1 := mask0_4 - removedBits 40 0xfe45e987d09f6cde449c86386fed5bd1a598331f0e2e4c5397906ad554fb9df72bea52f46498248f39d98930e65da8b0f532422eb3aae6d34c5a14f01edc3a5c68509c8109214ac0c28060

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit0 : PLift (block 30110134441897 31110 983040 32768 PLm NLm primes0 rough4 mask0_4 = ⟨r1, m1, (-36975415 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes1 : List Nat := [1223,1229,1231,1237,1249,1259]

private def r2 := r1 - removedBits 6 0x27584e109aa133c26684c7

private def m2 := m1 - removedBits 50 0x3f2bf607e903cc1392d6f96daf38356feaded6b5b765c2b7fd514a06731723e547878c8306420b7b95d7210df39a49348e6610bd7972f2e3b5578aa25310a0093fa8720ce051b422f685c40b1d15a724c045b469d0ced17ca251c1af8306

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit1 : PLift (block 30110134441897 31110 983040 32768 PLm NLm primes1 r1 m1 = ⟨r2, m2, (-35212526 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes2 : List Nat := [1277,1279,1283,1289,1291,1297]

private def r3 := r2 - removedBits 6 0x288850b0a12140c27f84fd

private def m3 := m2 - removedBits 45 0x7ec6f281d30398ef268de55b50f61ce90bd0d588ff05a5e10b5fd5abaa73d46ea7dd392e5eeca708b9912ee228c2a2838eeee9b3a3399654cc17564fa9934eee99550b31d7935145db0a3212111cf839a443a8038

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit2 : PLift (block 30110134441897 31110 983040 32768 PLm NLm primes2 r2 m2 = ⟨r3, m3, (-33301707 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes3 : List Nat := [1301,1303,1307,1319,1321,1327]

private def r4 := r3 - removedBits 6 0x29785290a4e146c28b8515

private def m4 := m3 - removedBits 37 0x7f88f8cbe5c7917f043dc33ad3b519681ecc2b8b7b0045975ada14e0a864cc348878e9fdc2334986496bf4168d23ea3bee7634dc495ae265e44b87000c0e0c7215801d101bc

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit3 : PLift (block 30110134441897 31110 983040 32768 PLm NLm primes3 r3 m3 = ⟨r4, m4, (-32197398 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes4 : List Nat := [1361,1367,1373,1381,1399,1409]

private def r5 := r4 - removedBits 6 0x2c085770aca15742ab8551

private def m5 := m4 - removedBits 47 0x1feb7e5f780feefdd843913f1d0e17fa2c73c6661dc1997d3ee455bf4aee95c267904c07971f26ee441c6378142fbc5d95386c6ed4cc3d81e295d50aa9d95328a580441c64b8bb0165e25c2443473209fb11fe19ac1650204

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit4 : PLift (block 30110134441897 31110 983040 32768 PLm NLm primes4 r4 m4 = ⟨r5, m5, (-30154308 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes5 : List Nat := [1423,1427,1429,1433,1439,1447]

private def r6 := r5 - removedBits 6 0x2d3859f0b3216542c9858f

private def m6 := m5 - removedBits 2 0x3f0772f0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit5 : PLift (block 30110134441897 31110 983040 32768 PLm NLm primes5 r5 m5 = ⟨r6, m6, (-28717616 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes6 : List Nat := [1451,1453,1459,1471,1481,1483]

private def r7 := r6 - removedBits 6 0x2e585c90b7e16cc2d685ab

private def m7 := m6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit6 : PLift (block 30110134441897 31110 983040 32768 PLm NLm primes6 r6 m6 = ⟨r7, m7, (-27867504 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes7 : List Nat := [1487,1489,1493,1499,1511,1523]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit7 : PLift (block 30110134441897 31110 983040 32768 PLm NLm primes7 r7 m7 = ⟨rough5, mask0_5, (-27017191 : Int), false⟩) := ⟨by decide +kernel⟩

private theorem join7 : block 30110134441897 31110 983040 32768 PLm NLm (primes7) r7 m7 = ⟨rough5, mask0_5, (-27017191 : Int), false⟩ :=
  unit7.down

private theorem join6 : block 30110134441897 31110 983040 32768 PLm NLm (primes6 ++ primes7) r6 m6 = ⟨rough5, mask0_5, (-54884695 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit6.down join7

private theorem join5 : block 30110134441897 31110 983040 32768 PLm NLm (primes5 ++ primes6 ++ primes7) r5 m5 = ⟨rough5, mask0_5, (-83602311 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit5.down join6

private theorem join4 : block 30110134441897 31110 983040 32768 PLm NLm (primes4 ++ primes5 ++ primes6 ++ primes7) r4 m4 = ⟨rough5, mask0_5, (-113756619 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit4.down join5

private theorem join3 : block 30110134441897 31110 983040 32768 PLm NLm (primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r3 m3 = ⟨rough5, mask0_5, (-145954017 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit3.down join4

private theorem join2 : block 30110134441897 31110 983040 32768 PLm NLm (primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r2 m2 = ⟨rough5, mask0_5, (-179255724 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit2.down join3

private theorem join1 : block 30110134441897 31110 983040 32768 PLm NLm (primes1 ++ primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r1 m1 = ⟨rough5, mask0_5, (-214468250 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit1.down join2

private theorem join0 : block 30110134441897 31110 983040 32768 PLm NLm (primes0 ++ primes1 ++ primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) rough4 mask0_4 = ⟨rough5, mask0_5, (-251443665 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit0.down join1

theorem registered_group : block 30110134441897 31110 983040 32768 PLm NLm g4 rough4 mask0_4 = ⟨rough5, mask0_5, (-251443665 : Int), false⟩ := join0
end Micro0_4

private noncomputable def check0_4 : PLift (block 30110134441897 31110 983040 32768 PLm NLm g4 rough4 mask0_4 = ⟨rough5, mask0_5, (-251443665 : ℤ), false⟩) := ⟨Micro0_4.registered_group⟩

private def mask0_6 : ℕ := 0x20921320040000048121020801048000100008040a04120049000220a0010100800422404080080400120010c001800000000004000821208800204340021000804200048100100a6004022014c02000004c22002122000500084000100406010406000010484080020100030980020c041900008000348100864101000040008040000060200141800228205008020004024801300008841020200300029108201060a0004002420020010080900010006404400012c008200a0410104400000084884800402080410806080010800414080182902c020000301864005004000100000009800008b0014002004094480082022900014020094010020190410012900004180082110820800024410004100c20100010182000486480010010c000200040020840104000108248840120845900100848008a0400000800102400080c90800000580410804804800000100480002c02180010422104400004000020004012406080400012000080080024180110082134c80014100502000894882000424100010806400020010026100122424100002004800000420400000100000404400110c02180000020800020000100000880020ca0480802000410080000034002830402180000000c104264000308120004a4400080000000104020800112020002134c120008001040800000024008040a4030002830024000004810400100120410010102024000082900822c040140141024000a2510c02000000000424480100002080480c920024000061100340008000020000129040000040304000800300041308840901000a0004400000c004201a0432000000800480002080812c000900b0000910082400826886010c004a04048825100800008000005000024100020000204020248a08009008020340040041128020100240100224044008300140200001b0004880d000041048001021000a05048900048301a00000001140008044a08800004201200000020800024220300148800200a0010422802122800190820016000802000084082010000400080802c000020300001009004001008100009200840000160900104800944a6112400500080030010022420000004106410100004882814800184410082002002000484004800c100004004209000300000000868100005800040001004000a00240020844100000248921028001800a0c04104002424010020804010100500c208020124001000040900120000a0010006100000410400090000022124010800802800014016100c000200000240001201804000008129008841040040004108021b4004984022000414400880020d04000030802400002000c10080100024410000094c201800108320120200040044000124108020840800040201000300920100208220044808060000004300b0104400020190880810420402080820180110424400026180002802120410002122000120800894000082080830000800102004804000d024200048340108004a60900301040100a0500480800502082104020010400022014c809068008024000300140001044008020001008001008128809101261800029060004045200008904028801200a4100020480000404000010826080400800c009804048901800204000000060800000801804209008220004240208000024040204049820021004200108120300204048200129000040200020800101004000b00101004804108041008204200200001801101840200040040204220100021908200201a0820114100126020016000012004490000000000000000004900810420480002100c209000800000820208804144040004104821000001024000a0090030000812004404890084d204000308101961000a00804820821209000004008800021000000900048100240040008121000024148200000229021008068000001204204000800200004104240004028800000908105020021044120908004040000020100100004344001824021024800a48141104800908240040000a4010080182832100020020184000d82030c020028000805a0010100d008060008b6004000502084096800020580020c000920100240040a2002010900000c04002120c204204061000008001200b20040000804008a00000000201048320008220024004000028320040b4400012110106004030810000880014480080400080480800010410004004092080800d02010800084112022020004912000000400022882000802100024906100420500082080000404100c00814c00082010080080500d260108800108204840100020941320a0424002090400804090800110120802100800080c00104000090006400100400c02002010000000016004122100120410980020880084000080d008020300009104020000104849124205800040000041020820800020024028001100200941004004108000940008000b00020104305001800308820024204104808808000220200001164020044a0030002022000000824000100420410436812810020100482880000c80000004080400002114010010000880000000810010920000802104120500410032000c00126400c009048300045840021120201000104008040208820200008004009201040000040129060800800008000004800008100204025008240940004004000201809000000804940164201801104861044100241000100128001204300000840021021040000000300a24000300800200004100821024201820a00009841001820008001008000020200a2002d001000a00a20021020000108a00044021040808101068024000100000821001000100208005208000340120060108044840100101120a0404022004c30804104012010c100041000048860104201100a00800100020108a08020221004000060120209244200908001008a00040a20028001220108208000000860108040061020804004a4100510884190034004002002000414000c00822100410010502882034810100010800500084084810420090824082122084020084100d12c000044b0800120000100412900400002400c32802100100020410102000424100000814032404100402800800024584000110010084000800094100480500880000c200200000a0106002104000886004900920000810084002120080030000800480080422800c00800180080180502ca20144040024004260800200000000200a0800000800804490026010000480520406100000404000400000002c001008309805025a00308001100301204240101001000000a4420082010106094830010002080080400802000c80000082010100c80124000180102402130004090020100024882004802020484404104000d001800040009000220004321020024040a0020080400900110800094002820510804180c10402004020110012020014004100912400400800880830404120004006000c800000041820228000004100121220201008808020000245048208020120a0000c80002000900000006080502004080030090812020490084910000006010010980000d005244820060208a44208801040009800804241820008020040808000220a01000001000028800200240008221800040200800000024100000104100200040a0110102100010806002400502100020880002004400012800022c00094000080010002120c24010020822030c160100000804000820000001260200320829324260040900001001041800100108200a41000200804329001104200040000000004941900100060000100069028040348020840200004000240148204040908101040004800b0022102112080024c00804002102500c00080800406104400010012800000c001005001260800300004024040100040801020845040040109008001800141041000a0424400106000002000090810010000020822080c101001040800808001a0410810014022080410020800102000004084880100c22400480800000000004012900102086000000102520022110014090900120180c00002010800000002102100080000834004000c00030892884000086080002100c028024244020845028004840208000301001108260100000000a04820005100001a0000182002800020086080800c205004a0102c02004000014006000400000080004900404400024116010480014402990502d001240200004021000108001920308224808101044000a00a40101004200000000068148000020a08040900100804a44220104204000204201804228204000040020001020008228068100a60844800028025004848100041121000104100001004200840001004109040000241000004000008800064108a20040a0000510080434480002d00106004800800500000130002004002080514082910900404130480816400080100000010c10920400ca00100000240008360000000200800240044125001200000001100044200a0002030100014004082020922034082104420120180492006c10804004496080000504000000814022400500000880022004080404810c00080004c00800422020000480194c20100020480010110020000020184400d00004802800820424000822110010400000080002d10002004c909841001200048921004204841004200000001200a0000180812804000022010802020020020080030420000080012800006184880004520480124c021860304220a0010814112900020490080000400400822010820420480410000002800414004800400102010c048001204800044061004000000000b20040000800004060049200225000040008104820100000828108240800041104008001200801820021204340020120104260004809001028000b00020000000260908800804000021900000000108a40000840001001000208841100208020040800844000000204001000009004104000801204000808940001000844000201061220001804020120004820a40208864000a0004810800410122004032900400100024010004810100080006810420024080022110030000180484802500006014000004122020420c82800400080020800100900006010480002122402180800800110020530834080010480480000800000084180410014000800000000806020022084000104100102094080186022120010010004010100100006100010804010480882020000100480882100c00030000012000000100880000810980014000106400c04080082090020126000c14900012800480002080d00502110080104002800020800084000520180400102010000000c22100100404100022000500102100404800820880100024800822004000080002020500110080880c005200008000141100840140b0000000802000804004102400480c201000228000100060804120060100008020000200308801944200044004120100029004244300008008064800b0000000022020416000020004420400090410480020810090000920000084100400800400432002110020020430000c028000008020041100240008008828208004a00060025109800b08348120000000000101068000020a44801000000a2400080006110c24000092000d000020100208040020000a00000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def check0_5 : PLift (block 30110134441897 31110 983040 32768 PLm NLm g5 rough5 mask0_5 = ⟨rough6, mask0_6, (-182363768 : ℤ), false⟩) := ⟨by decide +kernel⟩

private def mask0_7 : ℕ := 0x20921320040000048121020801048000100008040a04120049000220a0010100800422404080080400120010c001800000000004000821208800204340021000804200048100100a6004022014c02000004c22002122000500084000100406010406000010484080020100030980020c041900008000348100864101000040008040000060200141800228205008020004024801300008841020200300029108201060a0004002420020010080900010006404400012c008200a0410104400000084884800402080410806080010800414080182902c020000301864005004000100000009800008b0014002004094480082022900014020094010020190410012900004180082110820800024410004100c20100010182000486480010010c000200040020840104000108248840120845900100848008a0400000800102400080c90800000580410804804800000100480002c02180010422104400004000020004012406080400012000080080024180110082134c80014100502000894882000424100010806400020010026100122424100002004800000420400000100000404400110c02180000020800020000100000880020ca0480802000410080000034002830402180000000c104264000308120004a4400080000000104020800112020002134c120008001040800000024008040a4030002830024000004810400100120410010102024000082900822c040140141024000a2510c02000000000424480100002080480c920024000061100340008000020000129040000040304000800300041308840901000a0004400000c004201a0432000000800480002080812c000900b0000910082400826886010c004a04048825100800008000005000024100020000204020248a08009008020340040041128020100240100224044008300140200001b0004880d000041048001021000a05048900048301a00000001140008044a08800004201200000020800024220300148800200a0010422802122800190820016000802000084082010000400080802c000020300001009004001008100009200840000160900104800944a6112400500080030010022420000004106410100004882814800184410082002002000484004800c100004004209000300000000868100005800040001004000a00240020844100000248921028001800a0c04104002424010020804010100500c208020124001000040900120000a0010006100000410400090000022124010800802800014016100c000200000240001201804000008129008841040040004108021b4004984022000414400880020d04000030802400002000c10080100024410000094c201800108320120200040044000124108020840800040201000300920100208220044808060000004300b0104400020190880810420402080820180110424400026180002802120410002122000120800894000082080830000800102004804000d024200048340108004a60900301040100a0500480800502082104020010400022014c809068008024000300140001044008020001008001008128809101261800029060004045200008904028801200a4100020480000404000010826080400800c009804048901800204000000060800000801804209008220004240208000024040204049820021004200108120300204048200129000040200020800101004000b00101004804108041008204200200001801101840200040040204220100021908200201a0820114100126020016000012004490000000000000000004900810420480002100c209000800000820208804144040004104821000001024000a0090030000812004404890084d204000308101961000a00804820821209000004008800021000000900048100240040008121000024148200000229021008068000001204204000800200004104240004028800000908105020021044120908004040000020100100004344001824021024800a48141104800908240040000a4010080182832100020020184000d82030c020028000805a0010100d008060008b6004000502084096800020580020c000920100240040a2002010900000c04002120c204204061000008001200b20040000804008a00000000201048320008220024004000028320040b4400012110106004030810000880014480080400080480800010410004004092080800d02010800084112022020004912000000400022882000802100024906100420500082080000404100c00814c00082010080080500d260108800108204840100020941320a0424002090400804090800110120802100800080c00104000090006400100400c02002010000000016004122100120410980020880084000080d008020300009104020000104849124205800040000041020820800020024028001100200941004004108000940008000b00020104305001800308820024204104808808000220200001164020044a0030002022000000824000100420410436812810020100482880000c80000004080400002114010010000880000000810010920000802104120500410032000c00126400c009048300045840021120201000104008040208820200008004009201040000040129060800800008000004800008100204025008240940004004000201809000000804940164201801104861044100241000100128001204300000840021021040000000300a24000300800200004100821024201820a00009841001820008001008000020200a2002d001000a00a20021020000108a00044021040808101068024000100000821001000100208005208000340120060108044840100101120a0404022004c30804104012010c100041000048860104201100a00800100020108a08020221004000060120209244200908001008a00040a20028001220108208000000860108040061020804004a4100510884190034004002002000414000c00822100410010502882034810100010800500084084810420090824082122084020084100d12c000044b0800120000100412900400002400c32802100100020410102000424100000814032404100402800800024584000110010084000800094100480500880000c200200000a0106002104000886004900920000810084002120080030000800480080422800c00800180080180502ca20144040024004260800200000000200a0800000800804490026010000480520406100000404000400000002c001008309805025a00308001100301204240101001000000a4420082010106094830010002080080400802000c80000082010100c80124000180102402130004090020100024882004802020484404104000d001800040009000220004321020024040a0020080400900110800094002820510804180c10402004020110012020014004100912400400800880830404120004006000c800000041820228000004100121220201008808020000245048208020120a0000c80002000900000006080502004080030090812020490084910000006010010980000d005244820060208a44208801040009800804241820008020040808000220a01000001000028800200240008221800040200800000024100000104100200040a0110102100010806002400502100020880002004400012800022c00094000080010002120c24010020822030c160100000804000820000001260200320829324260040900001001041800100108200a41000200804329001104200040000000004941900100060000100069028040348020840200004000240148204040908101040004800b0022102112080024c00804002102500c00080800406104400010012800000c001005001260800300004024040100040801020845040040109008001800141041000a0424400106000002000090810010000020822080c101001040800808001a0410810014022080410020800102000004084880100c22400480800000000004012900102086000000102520022110014090900120180c00002010800000002102100080000834004000c00030892884000086080002100c028024244020845028004840208000301001108260100000000a04820005100001a0000182002800020086080800c205004a0102c02004000014006000400000080004900404400024116010480014402990502d001240200004021000108001920308224808101044000a00a40101004200000000068148000020a08040900100804a44220104204000204201804228204000040020001020008228068100a60844800028025004848100041121000104100001004200840001004109040000241000004000008800064108a20040a0000510080434480002d00106004800800500000130002004002080514082910900404130480816400080100000010c10920400ca00100000240008360000000200800240044125001200000001100044200a0002030100014004082020922034082104420120180492006c10804004496080000504000000814022400500000880022004080404810c00080004c00800422020000480194c20100020480010110020000020184400d00004802800820424000822110010400000080002d10002004c909841001200048921004204841004200000001200a0000180812804000022010802020020020080030420000080012800006184880004520480124c021860304220a0010814112900020490080000400400822010820420480410000002800414004800400102010c048001204800044061004000000000b20040000800004060049200225000040008104820100000828108240800041104008001200801820021204340020120104260004809001028000b00020000000260908800804000021900000000108a40000840001001000208841100208020040800844000000204001000009004104000801204000808940001000844000201061220001804020120004820a40208864000a0004810800410122004032900400100024010004810100080006810420024080022110030000180484802500006014000004122020420c82800400080020800100900006010480002122402180800800110020530834080010480480000800000084180410014000800000000806020022084000104100102094080186022120010010004010100100006100010804010480882020000100480882100c00030000012000000100880000810980014000106400c04080082090020126000c14900012800480002080d00502110080104002800020800084000520180400102010000000c22100100404100022000500102100404800820880100024800822004000080002020500110080880c005200008000141100840140b0000000802000804004102400480c201000228000100060804120060100008020000200308801944200044004120100029004244300008008064800b0000000022020416000020004420400090410480020810090000920000084100400800400432002110020020430000c028000008020041100240008008828208004a00060025109800b08348120000000000101068000020a44801000000a2400080006110c24000092000d000020100208040020000a00000

namespace Micro0_6
private def primes0 : List Nat := [1889,1901,1907,1913,1931,1933]

private def r1 := rough6 - removedBits 6 0x3c6878b0ef21dcc3b68761

private def m1 := mask0_6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit0 : PLift (block 30110134441897 31110 983040 32768 PLm NLm primes0 rough6 mask0_6 = ⟨r1, m1, (-19063504 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes1 : List Nat := [1949,1951,1973,1979,1987,1993]

private def r2 := r1 - removedBits 6 0x3e487c30f761ed43cf879d

private def m2 := m1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit1 : PLift (block 30110134441897 31110 983040 32768 PLm NLm primes1 r1 m1 = ⟨r2, m2, (-18179047 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes2 : List Nat := [1997,1999,2003,2011,2017,2027]

private def r3 := r2 - removedBits 6 0x3f587e10fb61f4c3e787cd

private def m3 := m2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit2 : PLift (block 30110134441897 31110 983040 32768 PLm NLm primes2 r2 m2 = ⟨r3, m3, (-17533351 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes3 : List Nat := [2029,2039,2053,2063,2069,2081]

private def r4 := r3 - removedBits 6 0x4108815101e20143fb87ed

private def m4 := m3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit3 : PLift (block 30110134441897 31110 983040 32768 PLm NLm primes3 r3 m3 = ⟨r4, m4, (-16888201 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes4 : List Nat := [2083,2087,2089,2099,2111,2113]

private def r5 := r4 - removedBits 6 0x420883f106620a44138823

private def m5 := m4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit4 : PLift (block 30110134441897 31110 983040 32768 PLm NLm primes4 r4 m4 = ⟨r5, m5, (-16335197 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes5 : List Nat := [2129,2131,2137,2141,2143,2153]

private def r6 := r5 - removedBits 6 0x434885f10ba21644298851

private def m6 := m5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit5 : PLift (block 30110134441897 31110 983040 32768 PLm NLm primes5 r5 m5 = ⟨r6, m6, (-15772649 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes6 : List Nat := [2161,2179,2203,2207,2213,2221]

private def r7 := r6 - removedBits 6 0x45688a5113e226c4418871

private def m7 := m6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit6 : PLift (block 30110134441897 31110 983040 32768 PLm NLm primes6 r6 m6 = ⟨r7, m7, (-15014851 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes7 : List Nat := [2237,2239,2243,2251,2267,2269]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit7 : PLift (block 30110134441897 31110 983040 32768 PLm NLm primes7 r7 m7 = ⟨rough7, mask0_7, (-14327467 : Int), false⟩) := ⟨by decide +kernel⟩

private theorem join7 : block 30110134441897 31110 983040 32768 PLm NLm (primes7) r7 m7 = ⟨rough7, mask0_7, (-14327467 : Int), false⟩ :=
  unit7.down

private theorem join6 : block 30110134441897 31110 983040 32768 PLm NLm (primes6 ++ primes7) r6 m6 = ⟨rough7, mask0_7, (-29342318 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit6.down join7

private theorem join5 : block 30110134441897 31110 983040 32768 PLm NLm (primes5 ++ primes6 ++ primes7) r5 m5 = ⟨rough7, mask0_7, (-45114967 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit5.down join6

private theorem join4 : block 30110134441897 31110 983040 32768 PLm NLm (primes4 ++ primes5 ++ primes6 ++ primes7) r4 m4 = ⟨rough7, mask0_7, (-61450164 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit4.down join5

private theorem join3 : block 30110134441897 31110 983040 32768 PLm NLm (primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r3 m3 = ⟨rough7, mask0_7, (-78338365 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit3.down join4

private theorem join2 : block 30110134441897 31110 983040 32768 PLm NLm (primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r2 m2 = ⟨rough7, mask0_7, (-95871716 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit2.down join3

private theorem join1 : block 30110134441897 31110 983040 32768 PLm NLm (primes1 ++ primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r1 m1 = ⟨rough7, mask0_7, (-114050763 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit1.down join2

private theorem join0 : block 30110134441897 31110 983040 32768 PLm NLm (primes0 ++ primes1 ++ primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) rough6 mask0_6 = ⟨rough7, mask0_7, (-133114267 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit0.down join1

theorem registered_group : block 30110134441897 31110 983040 32768 PLm NLm g6 rough6 mask0_6 = ⟨rough7, mask0_7, (-133114267 : Int), false⟩ := join0
end Micro0_6

private noncomputable def check0_6 : PLift (block 30110134441897 31110 983040 32768 PLm NLm g6 rough6 mask0_6 = ⟨rough7, mask0_7, (-133114267 : ℤ), false⟩) := ⟨Micro0_6.registered_group⟩

private def mask0_8 : ℕ := 0x20921320040000048121020801048000100008040a04120049000220a0010100800422404080080400120010c001800000000004000821208800204340021000804200048100100a6004022014c02000004c22002122000500084000100406010406000010484080020100030980020c041900008000348100864101000040008040000060200141800228205008020004024801300008841020200300029108201060a0004002420020010080900010006404400012c008200a0410104400000084884800402080410806080010800414080182902c020000301864005004000100000009800008b0014002004094480082022900014020094010020190410012900004180082110820800024410004100c20100010182000486480010010c000200040020840104000108248840120845900100848008a0400000800102400080c90800000580410804804800000100480002c02180010422104400004000020004012406080400012000080080024180110082134c80014100502000894882000424100010806400020010026100122424100002004800000420400000100000404400110c02180000020800020000100000880020ca0480802000410080000034002830402180000000c104264000308120004a4400080000000104020800112020002134c120008001040800000024008040a4030002830024000004810400100120410010102024000082900822c040140141024000a2510c02000000000424480100002080480c920024000061100340008000020000129040000040304000800300041308840901000a0004400000c004201a0432000000800480002080812c000900b0000910082400826886010c004a04048825100800008000005000024100020000204020248a08009008020340040041128020100240100224044008300140200001b0004880d000041048001021000a05048900048301a00000001140008044a08800004201200000020800024220300148800200a0010422802122800190820016000802000084082010000400080802c000020300001009004001008100009200840000160900104800944a6112400500080030010022420000004106410100004882814800184410082002002000484004800c100004004209000300000000868100005800040001004000a00240020844100000248921028001800a0c04104002424010020804010100500c208020124001000040900120000a0010006100000410400090000022124010800802800014016100c000200000240001201804000008129008841040040004108021b4004984022000414400880020d04000030802400002000c10080100024410000094c201800108320120200040044000124108020840800040201000300920100208220044808060000004300b0104400020190880810420402080820180110424400026180002802120410002122000120800894000082080830000800102004804000d024200048340108004a60900301040100a0500480800502082104020010400022014c809068008024000300140001044008020001008001008128809101261800029060004045200008904028801200a4100020480000404000010826080400800c009804048901800204000000060800000801804209008220004240208000024040204049820021004200108120300204048200129000040200020800101004000b00101004804108041008204200200001801101840200040040204220100021908200201a0820114100126020016000012004490000000000000000004900810420480002100c209000800000820208804144040004104821000001024000a0090030000812004404890084d204000308101961000a00804820821209000004008800021000000900048100240040008121000024148200000229021008068000001204204000800200004104240004028800000908105020021044120908004040000020100100004344001824021024800a48141104800908240040000a4010080182832100020020184000d82030c020028000805a0010100d008060008b6004000502084096800020580020c000920100240040a2002010900000c04002120c204204061000008001200b20040000804008a00000000201048320008220024004000028320040b4400012110106004030810000880014480080400080480800010410004004092080800d02010800084112022020004912000000400022882000802100024906100420500082080000404100c00814c00082010080080500d260108800108204840100020941320a0424002090400804090800110120802100800080c00104000090006400100400c02002010000000016004122100120410980020880084000080d008020300009104020000104849124205800040000041020820800020024028001100200941004004108000940008000b00020104305001800308820024204104808808000220200001164020044a0030002022000000824000100420410436812810020100482880000c80000004080400002114010010000880000000810010920000802104120500410032000c00126400c009048300045840021120201000104008040208820200008004009201040000040129060800800008000004800008100204025008240940004004000201809000000804940164201801104861044100241000100128001204300000840021021040000000300a24000300800200004100821024201820a00009841001820008001008000020200a2002d001000a00a20021020000108a00044021040808101068024000100000821001000100208005208000340120060108044840100101120a0404022004c30804104012010c100041000048860104201100a00800100020108a08020221004000060120209244200908001008a00040a20028001220108208000000860108040061020804004a4100510884190034004002002000414000c00822100410010502882034810100010800500084084810420090824082122084020084100d12c000044b0800120000100412900400002400c32802100100020410102000424100000814032404100402800800024584000110010084000800094100480500880000c200200000a0106002104000886004900920000810084002120080030000800480080422800c00800180080180502ca20144040024004260800200000000200a0800000800804490026010000480520406100000404000400000002c001008309805025a00308001100301204240101001000000a4420082010106094830010002080080400802000c80000082010100c80124000180102402130004090020100024882004802020484404104000d001800040009000220004321020024040a0020080400900110800094002820510804180c10402004020110012020014004100912400400800880830404120004006000c800000041820228000004100121220201008808020000245048208020120a0000c80002000900000006080502004080030090812020490084910000006010010980000d005244820060208a44208801040009800804241820008020040808000220a01000001000028800200240008221800040200800000024100000104100200040a0110102100010806002400502100020880002004400012800022c00094000080010002120c24010020822030c160100000804000820000001260200320829324260040900001001041800100108200a41000200804329001104200040000000004941900100060000100069028040348020840200004000240148204040908101040004800b0022102112080024c00804002102500c00080800406104400010012800000c001005001260800300004024040100040801020845040040109008001800141041000a0424400106000002000090810010000020822080c101001040800808001a0410810014022080410020800102000004084880100c22400480800000000004012900102086000000102520022110014090900120180c00002010800000002102100080000834004000c00030892884000086080002100c028024244020845028004840208000301001108260100000000a04820005100001a0000182002800020086080800c205004a0102c02004000014006000400000080004900404400024116010480014402990502d001240200004021000108001920308224808101044000a00a40101004200000000068148000020a08040900100804a44220104204000204201804228204000040020001020008228068100a60844800028025004848100041121000104100001004200840001004109040000241000004000008800064108a20040a0000510080434480002d00106004800800500000130002004002080514082910900404130480816400080100000010c10920400ca00100000240008360000000200800240044125001200000001100044200a0002030100014004082020922034082104420120180492006c10804004496080000504000000814022400500000880022004080404810c00080004c00800422020000480194c20100020480010110020000020184400d00004802800820424000822110010400000080002d10002004c909841001200048921004204841004200000001200a0000180812804000022010802020020020080030420000080012800006184880004520480124c021860304220a0010814112900020490080000400400822010820420480410000002800414004800400102010c048001204800044061004000000000b20040000800004060049200225000040008104820100000828108240800041104008001200801820021204340020120104260004809001028000b00020000000260908800804000021900000000108a40000840001001000208841100208020040800844000000204001000009004104000801204000808940001000844000201061220001804020120004820a40208864000a0004810800410122004032900400100024010004810100080006810420024080022110030000180484802500006014000004122020420c82800400080020800100900006010480002122402180800800110020530834080010480480000800000084180410014000800000000806020022084000104100102094080186022120010010004010100100006100010804010480882020000100480882100c00030000012000000100880000810980014000106400c04080082090020126000c14900012800480002080d00502110080104002800020800084000520180400102010000000c22100100404100022000500102100404800820880100024800822004000080002020500110080880c005200008000141100840140b0000000802000804004102400480c201000228000100060804120060100008020000200308801944200044004120100029004244300008008064800b0000000022020416000020004420400090410480020810090000920000084100400800400432002110020020430000c028000008020041100240008008828208004a00060025109800b08348120000000000101068000020a44801000000a2400080006110c24000092000d000020100208040020000a00000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def check0_7 : PLift (block 30110134441897 31110 983040 32768 PLm NLm g7 rough7 mask0_7 = ⟨rough8, mask0_8, (-22735212 : ℤ), false⟩) := ⟨by decide +kernel⟩

private theorem tail0_8 : raw 983040 rest8 rough8 mask0_8 = 0 := rfl

private theorem tail0_7 : raw 983040 rest7 rough7 mask0_7 = (-22735212 : ℤ) :=
  (continue_block 30110134441897 31110 983040 32768 PLm NLm g7 rest8
    rough7 mask0_7 rough8 mask0_8 (-22735212 : ℤ) check0_7.down).trans
      (congrArg (fun q : ℤ => (-22735212 : ℤ) + q) tail0_8)

private theorem tail0_6 : raw 983040 rest6 rough6 mask0_6 = (-155849479 : ℤ) :=
  (continue_block 30110134441897 31110 983040 32768 PLm NLm g6 rest7
    rough6 mask0_6 rough7 mask0_7 (-133114267 : ℤ) check0_6.down).trans
      (congrArg (fun q : ℤ => (-133114267 : ℤ) + q) tail0_7)

private theorem tail0_5 : raw 983040 rest5 rough5 mask0_5 = (-338213247 : ℤ) :=
  (continue_block 30110134441897 31110 983040 32768 PLm NLm g5 rest6
    rough5 mask0_5 rough6 mask0_6 (-182363768 : ℤ) check0_5.down).trans
      (congrArg (fun q : ℤ => (-182363768 : ℤ) + q) tail0_6)

private theorem tail0_4 : raw 983040 rest4 rough4 mask0_4 = (-589656912 : ℤ) :=
  (continue_block 30110134441897 31110 983040 32768 PLm NLm g4 rest5
    rough4 mask0_4 rough5 mask0_5 (-251443665 : ℤ) check0_4.down).trans
      (congrArg (fun q : ℤ => (-251443665 : ℤ) + q) tail0_5)

private theorem tail0_3 : raw 983040 rest3 rough3 mask0_3 = (-969537842 : ℤ) :=
  (continue_block 30110134441897 31110 983040 32768 PLm NLm g3 rest4
    rough3 mask0_3 rough4 mask0_4 (-379880930 : ℤ) check0_3.down).trans
      (congrArg (fun q : ℤ => (-379880930 : ℤ) + q) tail0_4)

private theorem tail0_2 : raw 983040 rest2 rough2 mask0_2 = (-1600119710 : ℤ) :=
  (continue_block 30110134441897 31110 983040 32768 PLm NLm g2 rest3
    rough2 mask0_2 rough3 mask0_3 (-630581868 : ℤ) check0_2.down).trans
      (congrArg (fun q : ℤ => (-630581868 : ℤ) + q) tail0_3)

private theorem tail0_1 : raw 983040 rest1 rough1 mask0_1 = (-2573104100 : ℤ) :=
  (continue_block 30110134441897 31110 983040 32768 PLm NLm g1 rest2
    rough1 mask0_1 rough2 mask0_2 (-972984390 : ℤ) check0_1.down).trans
      (congrArg (fun q : ℤ => (-972984390 : ℤ) + q) tail0_2)

private theorem tail0_0 : raw 983040 rest0 RLm (2^32768-1) = (-3533560522 : ℤ) :=
  (continue_block 30110134441897 31110 983040 32768 PLm NLm g0 rest1
    RLm (2^32768-1) rough1 mask0_1 (-960456422 : ℤ) check0_0.down).trans
      (congrArg (fun q : ℤ => (-960456422 : ℤ) + q) tail0_1)

theorem segment_983040 : raw 983040 MLm RLm (2^32768-1) = (-3533560522 : ℤ) := by
  rw [complete_primes]
  exact tail0_0

private def mask1_1 : ℕ := 0x486010532804090884012020da0030c061120204024a0c10900500980490002184412c001040a4810802422120c02980100400004022090510984110890802402980104c92902030522104092800510020404884004422820490830080d204021308220029024004940a2080110d800b0884004002000434412914800180184422904500104480824002c10806004004880032422490c149060220240a40a0100412082024410110100882404016180c20400124c82112402024080430006420120110892000c021001100261848024245944a0100022486084814090102120514090810830020500012816c009220b4492080122502100082014522024010800114000c80420084090130406080490980120800530894802c00d24400c109049120a60100300860024045048008809301201a0c34002912084410024012c128060944b0894120502524882880810400524010006c008a20048a4082430900010890814512484120422102910c24430406982120086104ca00161009025000040140200840a0c000128120a6080806006800c201100b20108025224a00048849104841100020104005801840001800228224248140820308a01a0c00904512802010834006932502484820800d00082080014814022024504080892c02c801004909040025820140020008101a0400c82100112084424026000830c02090026094502124490c12814110c20020086182802904130890186100420014c928900200865a0422804d10006484420102d208000800b6004802484000006094900804480484880d104801b0884084500580100c008024201004a48a2010112024430820186d10522000092880100186420822912002800034406802432000184424002520920410c90012400c061a4412110110904000416006800826410034094c20482030c209049004000b0006082102804180c80184402400520492102830006000c30110d02802014432000d301260048a4880c12402480806904022820104020810120882180094816520480400886100810402504082814d10020014ca4086000500010890884000524100c04094030024190002982c029041b0434014122880420810892c101a61000320004020a4020002104c324244840108809320a21908260800308a0434406902802000000884910020d80010016106c008a24048b01101020264b04200861201020948020901001065900241029204a45804860120021020044348145028a2100c808948108220800b2106800900480c860005308000100148100101244304068021128841040a60120304840b44900104228825144108040009001a0c00902112104090cb00000229200040a2884910580420812116830ca0000026192c10482004000994002502430804912430420580002904102802024834082120000194892800d220044008368908000800244a4110410c860148a49000005801104001104105a4124090002d128240040a40809200201948a0094010000490c10186102404590000900c00982130084812002002434012984400d805a44008060109864900340001328025848348100201a00104201901328a0424002802522c800a0810016100500120800084420c26004c229040020040a08161848125204100320101105a21a0c22094020404510006812430104080c94982100c200148921040000061a0010010c109860a0884180d000045040a0014510482510002990820c244b00849800305041904040041025a2110c068160104a05004320060021060248140064129061808808809204225008209048320000140848801104820208009924220a2504084116000d805200a2910c00106004430106422820400832080002420400c108920120040200a2890d028801144208040009a0014080182820924084c32012812182090492100830d06084884810432400130002002910ca00b0484810522000010cb4904000980020090980410826500082100100080414c120825025064008240008320200000148920300245844a4900422480010400184100080024c10996c004044240a21140109024340a2182c100244100920001101804804148861108841344061008200860a4080890100002520412880830820104c80110802824090414102000524190032814032424080404094802c80494020190120d02024020192400d204308029044300805008a21008120204348940069205025808a00840201864008160140128001240808128308800840040160204a2034080890820d04000490904c100840b0026082510922484080094d22124000402006132c244a00009801028861208b00800220a0430012986c00d06120c00800502022484484100512120494810804402104180406090910800520004082d204841340000024208a05108800804301060204028045109844004a4100900c24010096010012584400420116000c004a04200100329061848848824029201104040000209221200121000001a2424400004c32c040048140801100821b0006110922c040240201825228041900b01024000a01148828848204a04808a0804100000024424080030820014010890c121860108229148324801b00a68904001060844149820024025300861104108220a0c201064029040a40a0082110104190084800110422130434116902084530420090920484090810092100802410400980810884584c020068009a00044360805029245800000841224221b0030006020020114004182c32d000148a48940220a04000829068109020044108100101044b0010004902c04500036814d201a01a08248800124a4010426012812502014484984020820520c801160204a6484800110900022494482100d109220840360904301205a0802102102ca04344a0192102086000480016100882024c060800301245840208004100a60008b2006c02906110090014d321a2020400814100c20494086110130480024024116120d024340009064000844808220009101a0020890186810126100012884d025001b04128800028201a4404812100d040040148024209221204861848200804000928101000a24008a0180420500184880884112426490400814010ca4110024000912484030430982102180430002814400000084832806810806430c840029101225940068144300a00800048108328800200021825104061100a40925200025000869100208064200b09141120a4030c30000c104044048a40001124a40b0420192120004484426800d02180120c908004005825000141068009241200009044008a2404c92186110006594090010d20480400426982120c044004220105028001104a40045009820204840968205821a4082802800100490826082c00100514834000910024480834902012084120420990830c04100890000002c00134892182c201804044a28020001200b40b0102522500080824800c101225300168868200805344020021029860a00108864000a20244948120105041008a01044128240a40a6184010c00480006810c104a6010810194810400090000910c20500094804904402c00100802886010900104002002010086020c901828004041840148105020a2410004812902ca0090004902c104841140208940220a24040821124308245208b21140109204b4004086910d060000b0084022484120800800010c24104480080130182094cb0084120180134412802c309024008b0810d001860944221048304240100a00904020a6120404192832420180024092c20c000948a40125220204048161140001804a0c02806902184410490180812422184030800402104120c120841120204b0420182130900094c848140008801204860008304801200000121028a6024830084100402190884094112024020816814020824510006880912884100804116102122014010912000c060a4430004c008844b08a4182830102494806800012182180022100010024524400112c124021208b41021204224340020904008040044a28120001a44900b40801024020140b6810820504510c22114122004014420082910184090c14112400c00500c90800c004a61000809048028220a44160041108204100260800301a25804041060200044804a41001308800904949820024a01308000008005a2400810902402182004820004c22802014880080c205841000141060308a40004268900129061a40001144228a0020002094420522120c82002d029000a40140824128041900b68004005045000301801204a04844a2992402404110800090022120500c00000c10404104432004c02904010086000d12d005040860849020044308141168008204800a2980832502014820992020500120006986c10c82004c02016012182420820006c025005048068804001021b0434082002000100486900420d021a0424190520502004c168048308a01840a0006c10800494800100922c22484802080502520490c120808100005040a48008324021a00909845221001308148060209a64000301104121064008301004208261840a0090d204a0020816112000c845200801120100801948240064024204044020920200a4020c82102900122030c20180800120484812084520006020812882812004594004980512900184cb00104009a0124482104420004484092900d108004300060029300225040808140004000900108021124a4020422802c125821004209940005a00240901908005844a0c220141120a0034420180502c021948940008200221204129849024001204841105228860300a0110100c001244029124108200a0012012502804000c06182900824100034890920122010422894820c80000002082402184104480092022c80410814910000ca60240309105121a20a0014184820802490086004030580480c248161300044904240125205801a0ca0882500522124412904830000020802914c020864b04000044300241040b08808105820100008028020041840a6180832d040208101864028221048901900209205848a0100c12026494c84006400c000900b60045020a25000028061220005200001929204820800140801028025244941008208a64008a00120100a00100960845329240048000941104204208260060008004b0426100910c020808309944000a0430006980810520104c920020121a00244b0082502006180816004c101801a0c000820004a45840848008224021300a49945209825000808924204061a00a2014900122010002180932500014812000110084490c02880002c245340828000124001b0000916022d02400804806c201a0420890810502882410482004c129000040360108301841a0016186002880534024002d001000804a4182120502034c920844100840000208004100a40340861861101240140008809024004204100941308844340200828201060900900040205a21104821144309205a4890812800882084010080930522400086880d00026030424104122ca05804a4980902104030420882100080504882110400880584832004102906414020082d10820510822800c325a6080004194810824104082082112c021348a0112400980534404914430d00420ca00021009044000b41021000224008820800200a249042001092248000440

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def check1_0 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm g0 RLm (2^32768-1) = ⟨rough1, mask1_1, (-959076115 : ℤ), false⟩) := ⟨by decide +kernel⟩

private def mask1_2 : ℕ := 0x486010522800090884012020ca0020c061120204024a0c10100500180490002184410c001000a4810002000100c02980100400000002090400984100890002402980104c92900030520104082800500020404884004420820490830080d204021308020021024004940a2080010c800b0884004002000404412114800180084420904500104080824000c10804004004800032422490c109060220000a40a0100012082024410110100800400016180c20400104882112402024080030006420120010882000c001001100261048004245944801000024860040040801021205040908108300205000128168009220b4492080122502000082014522004010800114000c80420080080130406080490980120800530894802c00504400c109049120a40100100860024041048008808201001a04140029120044000240104128060944a00901205021048828800104005240100068008a20048a4082430900010890814412484100420102910c04430406982020086000ca0004100802500004004000084020c000128120a4080806006800c201100b20108025004a00000049104841100000104005801840001800208224248140820308a0180c00904512802010834006932102484820800c00080080014814022024404080882c024801004109040025820140000008101a0400882000112084424006000030c02090026014102124490c02814100820000006182802804030880186100420004c928900200865a0002804d100044844201025008000800360048024840000060949008044804848805104801b0804080500580100c008024001004248a2000112024430020086d00522000092880100186420820902002000034406802430000104424002420900410c90012400c021a4012110110804000416006800824410030090c20400030c209009004000b0006082002804180c80180002400520492002830006000c30110802802004432000d201220000a4880412002080804904000800104020810120882180094816520480400886100010402504082814d000200148a0006000100000890884000404100804084030004190002182c029041b00340140028804008108908101a21000220004020a4020002100c120244840100801320221808260800300a0434406102802000000884910020d80010016102c008a24048a01001020240b04200860001020948020901001065100241028204245804860120021020044348144028a2100c808948100020800b00068009004008800004000000100148100001244204068021128841040a00120300840b04900104220825144100040008001a0c00802112104090410000022920004082880910580420812116830ca0000002182c10482004000894000102030004912030420580002900102802024834082120000194812800d200040000268908000800244a01100104840148a49000005801104001004101a4124000002d128200040a40809200201148a0094010000490c10182102400590000900c00182130004812002002434012984400d805a44008040009804900340001228025848108000200a00104201901228a0424002802422c80080810016100100120800084020426004c029040020040a08161840024204100220101105a0100c22094020404510006810430104000c94182100c000108921040000020200100000109820a0884180900004500020014500482510002990820c244b00049800105041104000040024a0110806814010400500432006002102004810006412106180880880120422500820804812000014084000010482020000982422022504084006000d80520022910c00102004430100422820400832000002020400c10012002000020022090d02080114420804000180014080102820124084c32012812182090092100820506084004800012400130002002810c200b0080810520000010c34904000980020090980410806100082100100080014c120805021044008240008300200000108920300245804a4900402480010000184100080020c10996c004044240a21100109004300a2182c100240100920001101804804140061108841304040008200060a4080880100002520412800830820004c80110802004090414102000120190022814032404080004094802c804140201901009020040201924009004308029044100805008a01008020204348940069205025808a00840200860008040140108000200808108100000840040120204a0024080090820d04000490904c00004030026002510902484080094c22124000002006132c244a00001801028060208900800220a0430012986c00d06120c00800502022484484100512120094810804002104180406080910800520004082d204841340000024208205108800804101060004028041108844004a0100900424010096010012584400420116000c004804200100309061848840824029200104040000209201200121000001a2424400004c32c000040100801100821a0006100820c040200201821228041800b00024000a01048820848204a04808a0804100000024424080030820010010090c121860100209148324801300a68904001020844149800024024300061004108220a0c201064009040a40a0082100000190084800110422130034114102084030420090100480090810092100800410400980010880584800006800920004036080102124500000084120422120010006000020114004002412d000148a48100020a00000829068109020044108100101044b0010004802c04500022014d201a01a08248800124a4010426012812502014084984020820500c801140204a4080800110800002414480100d109220840360904301205808020021024204344a0112102006000480016100882024c060800301204800208004100a6000830006c02906000090014c32182020400814000c20094084110130480004004116120d024340008044000844008200009101a0020890186010124100012884d025001b04128000028201a44008120001040040048024209221204861848000804000828001000a24008a0100420500184880880112426410400814000ca0110004000912400010420982102080030000814400000084832006010806030c800028101205940028044000a00800048108328800200021805104061000a40825000025000869100208060200b09141120a4030c10000410404404824000110484030420192120004084022800d02180120c90800400502500014106800900100000804000822404c12184110004594090010d20480400426880120c044000220105028001104a40005008820200040968205821a4082802800100090826082c00100514814000910000480830102012084120420190030c00100090000002c00014882182c201804044a2802000120024030002522500080824800c101225300148868200004344020021029860800108824000a00244940120105041008a01044128240a40a6184010c004800068104104a6010800194010000090000110820500094004804402c00100802886010900104002002010086020c901828004041840148105020a2000004812902ca0080004902c100841140200840220a24040801124308040208a2114010920490000086910d060000b00800220841200000000100241040800801301800844b0084020100124412802c309024008b08109001860940220048304240100a00104020a6120004092810420180024092c204000148a40121220004048061040001804a0c02806900184410490180802422104030000402104120c120041120004b0400102130900014c848100008801004860008304800000000121028a6024830084100402190084080112020020006800020824510004880812884100804106102122010010112000c06024430000c008844b08801828301024108068000021800800221000100245244000108124001208b41021200224340000804008040004228120001a44900200801024020140b6800820504410c22114122004004420080900184090c14112400800500490800c004a40000009048028220a44160041100204100060800300a25800041060200044804a01001108800904949820024a01300000008005824008109024021820048200048020020048800804005841000141040008a40004248900109021a4000014422880020002094420522120482002d029000a40140800028000900a68004004045000300800204a0484422992402404010800090022120500c00000810404104432004c02904010006000c12d005040860849000044308141168008204000a2980802500014820892020100000004886c10482004c020160121824008000048025005048068804001021b0414082002000100486100420d020204041901205020044068048308a01840a0004800800414800000922c22484800080502120410c120008100005040848008324021200901844221001308148060209a24000101104121064000101004208261840a00905204a0020812102000c805200001020100801948200064024204044020900200a4020c82102100102030c20180800100484810084020006020812882012004514004100512900184c300104009a0124482104420004484092900c100004200020029300225040808140004000900108020124a40204020020125021004201940005200240901908005844a04220140120a00340201805024001948940008200221204129808024001204841005228820100a0110100c00124402812400020020010002102004000c02182900824100030080920120010422890820c00000002082002184104480080020c00410804910000c860240309105121a20a0014104020802490086004030180480c24816110000490420010520480180ca0082100502024412904830000000802914c020020904000044300240040908008105820100008028020041040a6180820d000208101064008021048901900208205848a0100812026094884006400c000900b60045020a25000028061220005200001929200820800100001028025244900008008a64008200020100a0010096004512924004800094110420020826006000000420426000910c020808300144000a0430006900810400104c820000121a00244b0082502006180816004c001801a0c000020004a45840800008224021300248104009025000800124204061a00a2014900102010002180932100014802000110080490c02880000820434080800012400120000906020900000804806c201a0420080810102882410482004c10900004036010010184180016186002880534024002d001000804841821205020144920044100840000200004100a40340861821101240100008809004004204100941300844340200808201060900900040201a21000821144109201a4890012800882084010080130122400086880d00026030424104102c00180424980902104030420882100080504882100400880584832004102906414020082d10820510822800c325a60800041908108241000820801128001348a0012400180414004814430d00420c800021008044000b41021000224000820800200a209040001092048000440

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def check1_1 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm g1 rough1 mask1_1 = ⟨rough2, mask1_2, (-968852745 : ℤ), false⟩) := ⟨by decide +kernel⟩

private def mask1_3 : ℕ := 0x86000522800090884012020ca0020c061120204020a0c10100500100490000184410c00100024800002000100c02980100400000002010400984100880002002180104c928000305201040828001000204048840040208204908300809204021108020020024004900a2080010c800b0884004002000404412114800180084420100500004080824000810804000004800032422480c109020220000a4080100012080020410110100800400014180c20400004880112402020080030006420120010882000c001001100061048004245904801000024860000040801021004040108108300205000128148009220b4492080122502000082014422004010800104000c80420080080120406080490980120800430884802c00404400c109049100240100100860024041008008808201001204100029020044000240104128060940a00901205021048828800104005240100068000a20048a4082400100010090814412484100420102910c04430402982020082000ca00001008005000000040000840204000128120a4080802006000c201100320108025004a00000041104041100000004005801840001800208224248140820308a0100c00904512802010824002930102484820800400080080014814022024400080882c024801004109040025820140000008001a0400882000110084024006000030c00090026014002124090c02814100020000006182802804030880186100420004c908900200865a0000804d10004484420102500800000036004802484000006094900004480484080510480190804080400580100c000024001004248a2000112024430020086d00522000092880000186420020902002000034402802420000104424002420900410c90012400c021a0012110100804000416006800824410030090c00400030c20100800400030006082002804080c80180002400520492002830002000c30110802802004032000d201220000a4880010002000804904000800104020810120882180094816520480000886100010402504082814d000200148a0000000100000890804000400100804084030004190002002c008041b00240140028804008108908101a21000220004020a4020002100812004484010000112022180026080030020414406100002000000884910020d80010016102c008224048a01001020240a04200820001020948020901001061100241020004245804860120021020044348144028221008008948100020800b00048009004008800004000000100148100001244204068021028841040200120100840b0490010422082514410004000800080800802112104090410000022920004080800910580420812112030480000002182010402004000894000002030004912030420580002900102802024834082120000184812800d200040000068908000800244a01100104840048a49000004801104001000101a4124000000d128000040a40809200201148a0094010000490c10182102400580000900c00182130000812002002424012984000d805a44008040009804900340001228025848008000200a00104201901228a0404002802422880000810016100100120800084020426004c009000020040a08141840024204100220000105a0100420094020404510006810430104000c94182000c000108921040000020200000000108820a08841809000045000200045004825100029900004244900049000105041104000040024a0010802014010400500432002002102004810006412106180880800120422500820004012000014084000010482020000982422020504084006000d80520022900c00102004430100422820400830000002020400c10012002000020022090d00080114420804000180014080102820104084c22010812180090092100000502084004800012400130002002810c200b0080810520000010c24904000900020090980410806100082100100080014c120005021044000240008300200000000820100241804a4900402080010000184100080020c10996c004004240a2110010900420082182c100240100920001101804804140040008841304040008200060a0080880100002520412800030820004c80110802000090004102000100190020014032404080004094802c804140201901009020040201824009004308009044100805008a01008000204148940068205025808a00840200860008040140108000200008108100000840040120200a0024080090820d04000410904c00004030026002510902484080094c22124000002002132c244a00001801028060000900800220a0030012886800d04120c00800502022484084100112120094810804002104180406080910800120004082d200841200000024208205108800004101060004028041108844004a0100900420010096010012584000420116000c000804200100109061848840824029200104040000209201000121000000a2424400004c02c000040100801100801a0006000820c040200201821228040800b00024000a01048020848204a04800a0004100000004424000030820000010080c121860100209140324801300a68900001020044109800024024300061000108220a0c201064009040a4020082100000110004800110022130034114102084030420010100480090010082100800010400980010880584800006800920004036080102124500000004120422120010004000020114004002412d000148848100020800000829068109020044108100101044b0010000800c00500022004c201a01a08048000124a4010426012812502004084984020820100c801140004a4080800010800002414480100d109220840360104301205808020021024204344a01121020060004800141008820244060800300004800208004100a6000030006402902000090014c32182020400814000c20014084110130400004004112120d004240008044000840008200009101a0020890182010120100002884d025001b00028000028200a44008120001040040048024209201004861848000804000820000000a24008a0100420500184880880112426410400814000c201100040009120000104209821020800300008144000000848300060108060308800028101005940028044000a00800008108320800200021805104061000a00804000024000869100208060200b09141120a4030c10000410404400004000100484030420192120004084022800d02180120890800400502400014104800900100000804000822404c12184110004590090010d20480400422880120c044000000105028001104a40004008820000040948205821a4082800800000090826082c00100514814000910000480830102012084120420190030c00100090000002c00014802182c201804044a2000000120024030002520100080804800c101224300048868200004344020021029840800108824000a00244940120104041008a01004128040240a6184010c004800068104104a6010800194000000090000110800400004004804402800100802886010900104002002010086020c901820004001040148105020a2000004810902ca0000004902c100840140200840200a24040801104308040208a21140109204900000869105060000b0080022080120000000010024104000080130180084420084020100124410802c300020008908009001820940220048304200100a00104020a6120004012010420180024082c204000148a4012120000404806104000180080c02806900184410490080802422104030000402104120c12004112000480400102130900014c848100008801000020008304800000000101008a6024830084100402190080080012020020006800020804110004880802804100804106100120010010112000c060244300008008844b08801828301020108068000021800800221000000205244000108124001208b41021200024340000804008040004228120001a4490020080102402014036800800504410c22014122004000420080900184080c14112400800500090800c004a40000009048008220a04160041100204100060000300a21800001060200044804800000100800904949820024a00300000008005824008109024021020048200048020020048800804005041000141040000a00004248900109021a0000014422880020002094420522020480002d029000a4014080002800010026800400404500030080020420404402992402404010800080002120500c00000810404104432004c02904010006000c12c004040860849000044108141168008204000a2980802500014800882000100000004886810482004c020160021824008000048021005048048804001021b0414082002000100482100020d020004041901205020044068048308a01840a0004800000014000000122c22484800080402020410c100000100005040848008324021200901844221001308000060009024000101104121064000101004008261840a0010420480020802102000c801200001020100801808200064024204044020900200a0000c02102100102030c20180800100484810084020006020812882012004514004000512100104c300004009a0120402104420004484092900c100004200020009300225040808140004000900108020124a40204020000125021004201940005200240901908005844a04220140120a00240201805004000940940000200221200129008004001204841005228820100a0110100c00124402812400020020010002102004000c00182900824100030080920120010422890820c00000002082002084100480080000800410804910000c860040309105121a00a0014104020802490086004020180480c24016110000490420010520480180ca0082100502004412900830000000802914c020020904000044200240040908008105820100008028020040040a61808209000208100020008021048901800208205848a0100812026014884002400c000800b40041020225000020061220005200001929200820800100001028025244900000008a60000200000000a0010016004512920004800094110400020026002000000420406000110c020808300144000a0430006900810000104c820000121a00244b0002502006100816004c001801a0800002000084584080000822402110024810400902500080012000406120022014900002010002180932100014802000110080480c028800008204340808000024001200009060009000008008040201a0400080810102882410482000c10100004016010010184080016106002880514024002d001000804841821205020144920040100840000200004100840340861001101240100008809004000204100941300844340200008201040900900040201821000821144109200a4890012800882084010080030022400086880d00026030404104102c00180424980902104030420880100080504882100400880580832004102906414020082910820510822800c325260800041908108241000800801128001348a0012400180414004810430d00420c800021008044000b410210002040008208002008209040001082008000400

namespace Micro1_2
private def primes0 : List Nat := [521,523,541,547,557,563]

private def r1 := rough2 - removedBits 6 0x119822d044608741058209

private def m1 := mask1_2 - removedBits 88 0xfe0bf45bdd77b8ef34be5cbc8076f5e8adce2b919f1cddce7b5bf559e95dcea99cf32d3e51fc73f8507072def8ba316c7ad54588fad235126a1d521a9bbb2d0e3c4c6dd8ad9155225dc4aa85f8ff31ddb3aa57490e209bbc35ee64cec865830af745eceb5a5627ac104fac9d212f02332424e80b100c9f473c206f48d831a98334a642cc5717f52de050bc9f191da1fc439e86e30c9718ba2efc4a487ad0c0c14e8271848d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit0 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm primes0 rough2 mask1_2 = ⟨r1, m1, (-97408899 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes1 : List Nat := [569,571,577,587,593,599]

private def r2 := r1 - removedBits 6 0x12b82510496090411d8239

private def m2 := m1 - removedBits 87 0x1f863f037d8ef7efefbbba6765ae9f7d0cb979f1e8e149c15b7d7ee0bd861a59b3d76294c4e78967075deccb76769d6cb4581eb03752369b85287a2d5449288cd0919be331ae5d34b4993cd21fa2efc39e86770c3e0e6c02f7aaee95dca738596d4cceb18e730575efabce95c62adb55a6a249447a88a4e128fa11301d4d37c46a90cd3990031e25a28a2491ec1d00378c6c30baa124e241040e06dc0d86091808f008d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit1 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm primes1 r1 m1 = ⟨r2, m2, (-89521447 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes2 : List Nat := [601,607,613,617,619,631]

private def r3 := r2 - removedBits 6 0x13b826b04d2099412f8259

private def m3 := m2 - removedBits 79 0x1fd5bd3478f3ecd7d913a017303de2bb79f5cf6b7cd00597ef2d4e439c38583df05d5f65bd3d7946e7d5bedb3d9662292250889fb739e2722c9a28e5119821fdc1657e80f701e49bb20716ae009aceb43063a2c5d183b2e1d5bfeb2795da29114e7e9a69323255d48f289d4fd39f3b3db27870e3d186c2db651c0a0b91b22262427c7200c7316fa2a0c50d09f60f1a16e40d08006

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit2 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm primes2 r2 m2 = ⟨r3, m3, (-83859377 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes3 : List Nat := [641,643,647,653,659,661]

private def r4 := r3 - removedBits 6 0x14a8293051a0a1c1418281

private def m4 := m3 - removedBits 70 0x3f91fe4bf9b1f2ebd9d7a55f14bd53fa89f37be599c19780eeed9db39b11b44d6720cc9398672e2e13bc1576412b95d71fa3d53e2a68fca8e936d2066394c5a9841f022a0303e0d7a84ee21da93aad6d08cef58c231115cfcb711500a772492689b1106219f41cc73f8d7d9ae32bf24fc873b0c7e18662f444f8894e0fc21c242240028

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit3 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm primes3 r3 m3 = ⟨r4, m4, (-78107171 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes4 : List Nat := [673,677,683,691,701,709]

private def r5 := r4 - removedBits 6 0x16282bd05660aac15282a1

private def m5 := m4 - removedBits 63 0x1fb03daa7936ed45d1eb9a9efded917a9e33a0e5d3c76f8d4707d5facb8b1630ec52d763aa6b51d69a7d22da1193dea7ba4f3396251d720513f967edaf121da637e76f14d4099fcb0a05f70aea94d827c44ef29bf51a4a09e3dc87744ea01d3533905ff8bf596cb257a459476a0d570d3a165c02a801e

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit4 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm primes4 r4 m4 = ⟨r5, m5, (-72849445 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes5 : List Nat := [719,727,733,739,743,751]

private def r6 := r5 - removedBits 6 0x17782e705c60b7416b82cf

private def m6 := m5 - removedBits 70 0x3ff67ecffba9eb97d6d7a32f213dfd3a8cf19bd959a52f313e4d4c87f8e8b05dde65bb216bb6d5058b7afad58d291c50329ea336f257c4ad98c2f144e26b43cb8072f79de353c51730eda8da3eb1b15ec8b38d609aa06506a974922623a645c68b08dda9b13338c6360c35154528703ff46050b6b14be26a4499887c0f5416441c2829e

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit5 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm primes5 r5 m5 = ⟨r6, m6, (-67470355 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes6 : List Nat := [757,761,769,773,787,797]

private def r7 := r6 - removedBits 6 0x18e8313060a0c0417c82f5

private def m7 := m6 - removedBits 78 0x3fff7d52f9f3ef73d86f72ceddfd7aba0cf3cfdfe9ab6f5666a06d3759f2f32d64bac39987270385d46b7856ca6c5ed830ab8b5272959cf35998526924a9c6c08ba7117a1dfc2de828302560343dbd7adef30dbbeb69d6974d205a0aae935ceeaedd5ccab72566ca945420a2ae44ae7ecce5e1c59338666c4b58168327a246e47530da418a82b983dd07ab0e6c131417e81fb

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit6 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm primes6 r6 m6 = ⟨r7, m7, (-63213436 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes7 : List Nat := [809,811,821,823,827,829]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit7 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm primes7 r7 m7 = ⟨rough3, mask1_3, (-58995360 : Int), false⟩) := ⟨by decide +kernel⟩

private theorem join7 : block 30110134441897 31110 1015808 32768 PLm NLm (primes7) r7 m7 = ⟨rough3, mask1_3, (-58995360 : Int), false⟩ :=
  unit7.down

private theorem join6 : block 30110134441897 31110 1015808 32768 PLm NLm (primes6 ++ primes7) r6 m6 = ⟨rough3, mask1_3, (-122208796 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit6.down join7

private theorem join5 : block 30110134441897 31110 1015808 32768 PLm NLm (primes5 ++ primes6 ++ primes7) r5 m5 = ⟨rough3, mask1_3, (-189679151 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit5.down join6

private theorem join4 : block 30110134441897 31110 1015808 32768 PLm NLm (primes4 ++ primes5 ++ primes6 ++ primes7) r4 m4 = ⟨rough3, mask1_3, (-262528596 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit4.down join5

private theorem join3 : block 30110134441897 31110 1015808 32768 PLm NLm (primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r3 m3 = ⟨rough3, mask1_3, (-340635767 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit3.down join4

private theorem join2 : block 30110134441897 31110 1015808 32768 PLm NLm (primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r2 m2 = ⟨rough3, mask1_3, (-424495144 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit2.down join3

private theorem join1 : block 30110134441897 31110 1015808 32768 PLm NLm (primes1 ++ primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r1 m1 = ⟨rough3, mask1_3, (-514016591 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit1.down join2

private theorem join0 : block 30110134441897 31110 1015808 32768 PLm NLm (primes0 ++ primes1 ++ primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) rough2 mask1_2 = ⟨rough3, mask1_3, (-611425490 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit0.down join1

theorem registered_group : block 30110134441897 31110 1015808 32768 PLm NLm g2 rough2 mask1_2 = ⟨rough3, mask1_3, (-611425490 : Int), false⟩ := join0
end Micro1_2

private noncomputable def check1_2 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm g2 rough2 mask1_2 = ⟨rough3, mask1_3, (-611425490 : ℤ), false⟩) := ⟨Micro1_2.registered_group⟩

private def mask1_4 : ℕ := 0x86000522000090884012020c20020c06112020400080c10100500100490000084400c00100024800002000100c029801004000000020104001841008800020020801008928000305201000828000000204048840040208204900300801204021108020020024004900a2080010c800b0884004002000404412114800080084420100500004080824000810000000000800032422080c10902022000084080100010080020410110100800400014180c204000048001124020200800200064201200108820004001001100041048004245904801000024060000040801020004040108108300205000128140008220b4492080122502000082014422004010800104000c80420080080120406080490180120800430804802c00404400c001049100240100100860024041008008808201001204100029020004000240104128060040800900205001048828800104005200100068000a20048a4082400100010090814412484100420102910c04430402982020080000ca00001008004000000040000840200000128120a4080802006000c201100020108025004800000041104041100000004005801840001800208224248140820308a0100c00900512802000824000110102480800800400080080014014022024400080882c024801004109000025820140000008001a0400882000110084024006000030c00090026014000124010c008141000200000061828028040308801861004200048908900200865a0000804c10004484420102500800000026004800484000006094900004480480080500480190804080400580100c000020001004248a2000112024430020086d00522000090880000186420020902002000014402802420000104424002420900410c90012400c021a0012110100804000416006800824410030090c00400030c20100800400020006082002804080c80180002400520492002830002000430110802802004032000d20122000084880010002000804904000000100020810020882180014816500480000886100010402504082814d000200148a0000000100000890804000400100804080030004190002002c008001b00240140008004008108908101a21000220004020a4020002100812004484010000112022180024080030000414406100002000000884010020d80000006102c008200048a01001020240a04200820001020948020901001061100241020004245804860120021020044308144028221008008948100020800b00048008004008800004000000100148100001240204068021028841040200100100040b0490010422080514010004000800080800802112004010410000022920004080800910180420812112030400000002182010002000000894000002030004912030400180002900102800024830082120000104812800c200040000068908000800244a01100104840048a4900000480110000100010024124000000d028000040a40809200201140a0094000000490c10182102400500000900c00102130000012002002424012984000d805a44008040009804900340001228025840008000200a00104200900228a0404002802422880000810016100100120800084020426004c00800002004080810184002420410022000010520100420094020404510006800430100000c94182000c00010892104000002020000000010882080884180900004500020004500082510002910000424490004800010504110400004002480010002014010400500432000002002000010004412106180880800120422500820004010000014084000010482020000982402020104084006000d80520022900c00102004430100422820400830000002020400c10012002000020022090d00080114420804000080014080100820104084c02010810180010092100000102084000800012400130002002810c200b0080810520000010c24900000900020090980010806100082100100080014412000502004400024000830020000000082010024180024900002080010000184100080020c109968004004240a2110010900420082182c100240100120001101004800140040008841304040008200060a0080880100002520402800030820004c80010802000090004002000000190020014032404080004094802c804140201901009020040201804009004308009044100804008a01008000204108940068205024808a00840200860000040140108000200008108000000840040120200a0024080090820d04000410104400004030026002510902484000094c22124000002000012c244a00001801020060000900800220a0030010886800d04120c00800502022084084100112120090810804002104100406080910800120004082d000841200000024208205008800004101040004028041108844004a0100900400010096010012584000420112000c000804200100109061848840824029200104040000209201000021000000a2424400004c02c000040100001100800a0006000820c040200201801228040800b00024000201048020848204a04800a00041000000044040000300200000100804021840100209140324801300a68900001000044109800024024300041000108220a0c201064001040a40200800000001100048001100021300341141020840304200101004800900100021008000104009800108805848000068009200040360801020045000000041204221200000040000201100040024125000148808100020800000821068109020044108100101044b0010000800800500022004c201a01a08008000124a4000426012812502004080904000820100c801140004a4080800010800002414480100d009220840360104300205808020021024204344a01021020060004800141008820200060800300004800208004100a0000030006402902000090014832182020400804000c20010084110130400004004112120d00424000004000084000820000910120020890182010120100002884d025001b00028000028200a44008100001040040048000209201004841848000804000820000000a24008a0100420100184800880112426410400814000c201100040009020000104009821020800300008140000000808100060108060308800028101005940008044000a00800008108320800200021805104061000a00004000024000869100208060200b09101120a4030c10000410404400004000100484030420182120004080022800902180120890800400500400014100800900100000804000802404c12184110004490010010d20480400422880120c044000000105028001104a4000400082000004094820582124082800800000090826082400100514814000910000480830102012084120420090030c00100090000002c00014802182c201004044a2000000120024030002520100080804800c101224300048868200004304000021029840800108824000a00244140120004041008a01004128040240a6184010c004800028100004a6010800194000000090000110000400000004804400000100802886010900104002000010086020c901820004001040008105000a2000004810902ca0000004902c100840140200840200a24040801104308040008021140109204800000869105060000b0080022080120000000010024104000080130180084420084020100124410802c300020008908009001820940220048304000100a00104020a6120004012010420100024082c20400014024012120000404006104000180080c02806800084410490080802422104030000402104100c12004110000080400102110900014c840100008801000020008304800000000001008a6024030084100402190080080012020020006800020804010004880800804100804106100120000010012000c060244300008008044b08001828301020108068000021800800221000000205244000008124001208b40021200024140000800008040004228120001a0490020000102400014036800000504410c22014122004000420080900184080814110400800500080800c004a00000009048008220a04160041100204100060000300a21800001060200044804800000000800904949820024a00300000008005824008108024021020040200048020020048800804001041000141040000a0000424810010902180000014422880020002094420520000480002d021000a4014080002800010026000400404500030080020420404002992402404010800080002120100c00000810400104032000c02904010006000c12c004000860849000044108140168008204000a2980802500014800800000100000004884810482004c020140021824008000048021001048048804001021a0414082002000100482100020d020004041900201020044068040308a01840a0004800000014000000122c22404800000400000410c100000100005040048008300021200901844221001308000060009024000101104101044000101004008221840a0000420480020802100000c801200001020100801808200064024204044020900200a0000c02102100102030c201808001004848100840200060208128820100045140000005121001044300000009a0120402104420004484092900c100004200020009300225040808140004000900108020124a40204020000124021004201940005200240901108005044a04220140120a00240201805004000940940000200221000129008004001004841004228820100a0110100800124402812400020020000002102000000800182900824100010080820120010402880820c00000002082002084100480080000800410000910000c860000309105121a00a0010100020800490086004020180480c24016110000490420010520480180ca0082100502004412900820000000802914c020020904000044200240040908008105820100008028020040040a61808209000208100020000021048801800008205048a0100812024014084002400c000800340041020225000020061220005200001929200820800100001028024240900000008a60000200000000800100160044129200048000941104000200260020000004204060001104020808300144000a0430006800810000104c020000021a00244b0002102006100806004c001801a08000020000844840800008224021000248104009025000800120004061200200149000020100021809321000148020001100004804028800008204340808000024001200009060009000008008040201a0400080810102882410482000c101000040160100100840800141060028805140240025001000804801821205020144920040100840000200004100840140861001101240000008809004000204100901300844140200008000040900900040201821000801144109000a4880000800882084010080030022400086800900026030404104102c00080424980902104030420880000080504882100400880580832004000906414020082910820510802800c325260800041908108241000800801128001348a0012400180414004810420d00420c800021008044000b410010002040008208002008208040001082008000400

namespace Micro1_3
private def primes0 : List Nat := [839,853,857,859,863,877]

private def r1 := rough3 - removedBits 6 0x1b6835f06b60d641aa8347

private def m1 := mask1_3 - removedBits 65 0x7fdbfeb3f063c51f5d0e829c74778f6e64d97ba7df3c562bec24d7f6aea1dc14b5fb5ebeb8ad46f9b4934125d04a9a8a9113061ccc1837afcec05d62bac271c4d09d861b0a85f06bb456a4a9e053a8a06d345a6734af07ffcf631e0a398a71b8e161aaf32e252ec9fc92c622c4307055809e809aa0a0010e80a5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit0 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm primes0 rough3 mask1_3 = ⟨r1, m1, (-55746633 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes1 : List Nat := [881,883,887,907,911,919]

private def r2 := r1 - removedBits 6 0x1cb838f07160ddc1b98371

private def m2 := m1 - removedBits 61 0x7e37fbcde96fd0e790cee17cd477f6efdbdf93a3b3456e540ca33945b0ff60e7bc076a4ebd95799ad1d508a9b14fa89abf315e4dec8c190bd19f62a7c53983b906a9e153a957404e2e5bc1b37f65a8bfd179eae664a648e8101496f627384a148c90fd81c3e31245af888b0ae014682388429

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit1 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm primes1 r1 m1 = ⟨r2, m2, (-52617451 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes2 : List Nat := [929,937,941,947,953,967]

private def r3 := r2 - removedBits 6 0x1e383b907660eb41d483a1

private def m3 := m2 - removedBits 41 0x7de2fa5fd15790b71f4e2d7aac32e8e340c49f826af47daeeb0735f568fb50df9ed92e9637dc4177f52f931ef338c26ca8d3ed7b12770498691fce9e9d012d86534c9de92fc223438d44d403ae

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit2 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm primes2 r2 m2 = ⟨r3, m3, (-49310489 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes3 : List Nat := [971,977,983,991,997,1009]

private def r4 := r3 - removedBits 6 0x1f883e507be0f5c1e883cb

private def m4 := m3 - removedBits 57 0x7b5af39fe51fbc1f74febe1d5db990edd4dac58f5b130e18fc0557fc6f5b5e90b8bf632ec13d4f4a993510a6ed4b5b92d11df22cec0087f7cf7a9e723c3777bec90d89aaab74e8a9b812a8a4a546f47cc8f471dbc36b66a74c84123c1cd632e037406c90b5a114417c0279

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit3 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm primes3 r3 m3 = ⟨r4, m4, (-46492859 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes4 : List Nat := [1013,1019,1021,1031,1033,1039]

private def r5 := r4 - removedBits 6 0x2078409080e0ff41fd83f5

private def m5 := m4 - removedBits 58 0x3efc7daafb19f45fcd0f5f3eb7bc6db8d6f0eacae988370575de4bb27685acacd890a90345fa70e4c63943f24d6317c2348463058a091c0367a34e551b17354d6a10bfe97342e4d5a7ea9cd51ba8ed479a89710951a4331925aa89381249221c39306570acb14f419fc32904f9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit4 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm primes4 r4 m4 = ⟨r5, m5, (-44123741 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes5 : List Nat := [1049,1051,1061,1063,1069,1087]

private def r6 := r5 - removedBits 6 0x21f842d084e109420d8419

private def m6 := m5 - removedBits 39 0x1fe6fdc17b19f129cd437646979ce0b9532f2e5d63ad434a72905d0a69ceb2bf652b46d887d30f91fdbad3d54dea4592d824e24316831cea19a22325454d087a8d9b10ee10e01db8114

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit5 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm primes5 r5 m5 = ⟨r6, m6, (-42057204 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes6 : List Nat := [1091,1093,1097,1103,1109,1117]

private def r7 := r6 - removedBits 6 0x22e8455089e11242228443

private def m7 := m6 - removedBits 53 0x7f51fde1ee6bb1b75e5e79dc76762ae91fd2159bff2f8e577c3397e32e045a30b1e55276961cfec9ea92fce5cec2ff8124fbd1f583d7d73cee4c5b09359e5a18ace5492a8c34de88f89050a0313f3e79a8d4a9a252e324d5896b119b15f8294049084cc

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit6 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm primes6 r6 m6 = ⟨r7, m7, (-40065433 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes7 : List Nat := [1123,1129,1151,1153,1163,1171]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit7 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm primes7 r7 m7 = ⟨rough4, mask1_4, (-37870960 : Int), false⟩) := ⟨by decide +kernel⟩

private theorem join7 : block 30110134441897 31110 1015808 32768 PLm NLm (primes7) r7 m7 = ⟨rough4, mask1_4, (-37870960 : Int), false⟩ :=
  unit7.down

private theorem join6 : block 30110134441897 31110 1015808 32768 PLm NLm (primes6 ++ primes7) r6 m6 = ⟨rough4, mask1_4, (-77936393 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit6.down join7

private theorem join5 : block 30110134441897 31110 1015808 32768 PLm NLm (primes5 ++ primes6 ++ primes7) r5 m5 = ⟨rough4, mask1_4, (-119993597 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit5.down join6

private theorem join4 : block 30110134441897 31110 1015808 32768 PLm NLm (primes4 ++ primes5 ++ primes6 ++ primes7) r4 m4 = ⟨rough4, mask1_4, (-164117338 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit4.down join5

private theorem join3 : block 30110134441897 31110 1015808 32768 PLm NLm (primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r3 m3 = ⟨rough4, mask1_4, (-210610197 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit3.down join4

private theorem join2 : block 30110134441897 31110 1015808 32768 PLm NLm (primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r2 m2 = ⟨rough4, mask1_4, (-259920686 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit2.down join3

private theorem join1 : block 30110134441897 31110 1015808 32768 PLm NLm (primes1 ++ primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r1 m1 = ⟨rough4, mask1_4, (-312538137 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit1.down join2

private theorem join0 : block 30110134441897 31110 1015808 32768 PLm NLm (primes0 ++ primes1 ++ primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) rough3 mask1_3 = ⟨rough4, mask1_4, (-368284770 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit0.down join1

theorem registered_group : block 30110134441897 31110 1015808 32768 PLm NLm g3 rough3 mask1_3 = ⟨rough4, mask1_4, (-368284770 : Int), false⟩ := join0
end Micro1_3

private noncomputable def check1_3 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm g3 rough3 mask1_3 = ⟨rough4, mask1_4, (-368284770 : ℤ), false⟩) := ⟨Micro1_3.registered_group⟩

private def mask1_5 : ℕ := 0x86000122000090884012020c20020c04112020400080c10100500100490000084400c00100024000002000100c029801004000000020104001841008800020020801008928000305201000828000000204048840040208204900300801204021108020020024004900a2080010c800b0880004002000404412114000080084420100500004080824000810000000000800032422080c10902022000084080100010080020410110000800400014180c204000048000124020200800200064201200108820004001001000041048004244904801000000060000040801020004040108108300205000128140008220b4092080122402000082014422004010800104000c80420080080120006080490180120800430004802c00404400c001049100040100100860024041008008808201001204100029020004000240100128060040800900205001048828800104005200100068000a20048a4082400100010090810412484100420102900c04430402982020080000c200001000004000000040000800200000108120a4080802004000c00110002010802500480000004110404010000000400580184000180020822424814082020880100c00900512002000824000110102480800800400080080014014022024400080880c024801000109000025820140000008001a0400882000110084024006000030c00010026014000124010c008141000200000061808028040308801861004200048908900200865a0000804c10004484420102500800000026004800404000006090800004080480080500480190804080400580100c000020001000248a2000112024420020086d00522000090800000186420020902002000014402802420000104424002400800410c90012400c020a0010110100804000416006800824410030090c00400030c20100800400020006082000804080c00180002400520492002830002000410110802802004032000d20122000080880010002000804904000000100020810020882180014816500480000886100010402504082814d000200140a0000000100000890804000000100804080030000190002002c008001b00240140008004008108108101a21000200004020a4000002100812004484010000112022180024080030000414404100002000000884010020d80000006102c008200048a01001020240a04200820001020940020901001061100241020004205804860120021020044308140028221008008948100020800b00048008004008000004000000100148000001240200068021008841040200000100000b0490010422080514010004000800080800802112004010410000022920004080800910180020812112030400000002182010002000000894000002030000912010400180000900102800024820082120000104812800c200040000068908000800244a01000104840048a4900000480110000100010024124000000d028000040a0080920020114020094000000490c10182102400500000900c00102030000012002002404012984000d805a04008040009804900340001228025840008000200a00104200900228a0404002802422880000810016100100120800084020426004c00800002004080810184002420410022000010520100420094020004510006800430100000c84102000c00010892104000002020000000010880080884180900004500000004400082510002110000424090004800010504110400004002480010002014010400500432000002002000000004412106180880800020422500820004010000010084000010482020000982402020104084006000d80520022900c00102004430100422820400830000002020400410012002000020020090d00080114420804000080014080100820104084c02010810180010092100000102080000800012000110002002810c200b0080810520000010c24900000900020090980010806100082100100080004412000502004400024000830020000000082000024180024900002000010000104100000020c10996800400424082110010900420082182c100240100020001101004800140040008841104040008200060a0080800100002520402800030820004c80010802000090004002000000190020010032404080004094802c804140201101009020040201804009004308009044100804008a01008000204108940060205024808a00800200860000040140108000200008108000000840040120200a0024080090820d04000410004000004030026002410900484000094c22124000002000012c240a00001801020060000900000220a0030000086800d04120c00800502022084084100112120090810804002004100406080910000120004082d000841000000024208205008800004101040004028041108804004a0100900400010096000012584000420112000c000804200100109061848840824029200104040000209201000021000000a2424400004c02c000040100001100800a0006000820c040000201801208040800900024000201048020800204a04800a00041000000044040000300200000100804021840100209140324801200a4880000100004410980002402430004100010822020c201064001040a40200800000001100048001100021300341141020840304200101004800900100021008000104009800108805848000068009200040360800020045000000041204221200000040000200100040024125000148808100020800000821068109020040108100101040b0010000800800500022004c200a01a08008000124a4000426010812502004080904000820100c801140004a4080800010800002414480100d009220840360004300204808020021024204344a01021020060004800141008820200060800300004000208004100a0000030004402902000090014832182020400804000c20010084110120400004004112120d00424000004000084000820000910120020890182010120100002004d025001b00028000028200a44008000001000040040000209201004841848000804000820000000a24008a0100420100184800880112426410400814000c201100040001020000104001821020000300008140000000808100060108060308800028101005940008040000a00800008108320800200021805104061000a00004000024000869100208060200b08101120a4030c10000410404400004000100484010420102120004080022800902180120890800400500400014000800900100000804000802404c12184110004490010010d20480400422880120c040000000101028001104a4000400082000004094820582124082000800000090826082400100414014000910000480830102012084120420090030c00100090000002c00010802182c201004044a2000000120024030002500100080004800c101224300048868200004304000021029840800108824000a00244140120004041000a01004128040240a4080010c004800028100004a6000800194000000090000110000400000004804400000100800886010900104002000010084000c901820004001040008005000a2000004810902ca0000004902c100840140200840200a2404080110430804000802114010920080000086910506000090080022080120000000010024104000000130180084420084020100104410802c300020008908009001820940220048304000100a00104020a6020004010010420000020082c20400014024012020000404006104000000080c02806800084410490080802422104030000402104100c120041100000804001021109000148840100008801000020008304800000000001008a6024010084100002190080080012020020006800020804010004880800804100804106100120000010002000c060244300008008044b08001828301020008068000021800800221000000205244000008124001208b40021200024140000800008040004228120001a0490020000102400014036800000504410c22014122004000420080900184080814110400800400080800c004a00000009008008220a04160041100204100060000300a21800001060200044804800000000800904909820024a00300000008005024008108024021020040200040020020048800804001041000141040000a0000424000010902180000014422880020002094420520000080002502100084014080002800010026000400004500020000020420404002892402404010800080002120100c00000810000104032000c02804010006000c12c000000860849000044108140168008204000a2980802400014800800000100000004884810482004c020140021824008000008021001048048804001021a0414082002000100482100020d020004041900201020044068040308a01840a0004800000014000000122c22404800000000000400c10000010000504004800830002120090184402100130800006000902400010110410104000010100400822180080000420080020802100000c801200001020100801808200064024204044020900200a0000402100100102030c201808001000848100840200060208128820100045140000005121001044300000009a0120400104420004484092900c100004200020009300025040808140004000900108020124a40004020000124021004201940005200240901108005044a04220140120a00240200805004000940940000200221000128008004001004841004028820100a0110100800124402812400020020000002102000000800180900820100010080820120010402880800c00000002002002084100480080000800410000910000c860000101105121a00a0010100020800490086004020180480c04016110000490420010520480180ca0082100502004412100820000000802914c02002090400004420024004090800800582010000802802004004026100820900020810002000002104880180000820500820100812020014084000400c000800340041020224000020061220005200000921200820800100001028024240800000008a60000200000000800100160044129200048000941104000200220000000004204060001104020808300144000a0430006800810000104c020000021a00244b0002102006100806004c001801a08000020000844840800008224021000248104009021000800120004060200200149000020100021009321000148020001100004804028800008204340808000024001200009060009000008008040201a0400000810102882410480000c101000040060100100840800141060028805140240025001000804001821205020144920040100840000200004100840140861001101240000008809004000204100901300844140200008000040900900040201821000801144009000a4880000800882084010080030022400086800900006030400104102c00080420980902104030420880000080504882100400880580832004000906414020082910800410802800c325260800041908108201000800801120001348a0012400180414004810420d00400c800021008044000b010010002040008208002008208040001082008000000

namespace Micro1_4
private def primes0 : List Nat := [1181,1187,1193,1201,1213,1217]

private def r1 := rough4 - removedBits 6 0x26084bd096212a4251849d

private def m1 := mask1_4 - removedBits 41 0x7f7df579d2839ef7207dbfdb52b352e11ac02b78dacb0d8aaa45943725c549a58ce3181a27a44438360f6cdc95b82e68dcc6dd7ee2eb955e8a8414671d68351057948ac8e1a1950195c1a301ba

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit0 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm primes0 rough4 mask1_4 = ⟨r1, m1, (-35677326 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes1 : List Nat := [1223,1229,1231,1237,1249,1259]

private def r2 := r1 - removedBits 6 0x27584e109aa133c26684c7

private def m2 := m1 - removedBits 38 0x3d28794ae9cdc8f780bee43d513a5db3b96679c5237f72d2d58cfab273016516405476fee56d8eaacc54fec99011ab217341887960cb117d92562480c7f58dea1a3025c822e00fd

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit1 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm primes1 r1 m1 = ⟨r2, m2, (-34027256 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes2 : List Nat := [1277,1279,1283,1289,1291,1297]

private def r3 := r2 - removedBits 6 0x288850b0a12140c27f84fd

private def m3 := m2 - removedBits 53 0x794deea7d83b9747248e1fdb4235faebeccdb78c9f0295dffb9b567dec88d8fcaf51501a96451559b7f361a62b4b0093e7180e272bfed7d48f565d753acf6e18d2499adae5c5a24af85507a81543b67fb4faf991e2f0455848a98f241ad82ea43a08187

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit2 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm primes2 r2 m2 = ⟨r3, m3, (-32324560 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes3 : List Nat := [1301,1303,1307,1319,1321,1327]

private def r4 := r3 - removedBits 6 0x29785290a4e146c28b8515

private def m4 := m3 - removedBits 47 0x1fb1fe3979b0f0fddbb7a21f369dc29b2df535e9f1cf6d90ab1e3603dbab16802aa6cf2a95f723ea44e44dc7d88f271c87b66d6caec9b98202eb15886a96136e20cb40447c90f091c8a2fde59f49f20dc51a1e2ed8384000a

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit3 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm primes3 r3 m3 = ⟨r4, m4, (-31148458 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes4 : List Nat := [1361,1367,1373,1381,1399,1409]

private def r5 := r4 - removedBits 6 0x2c085770aca15742ab8551

private def m5 := m4 - removedBits 44 0xffcdf09fbd37423e24bbe075d26b91cb6b924f1255f1ca85d4fd6838d01f9d6f2cce1203b04678ecd91845b03a5e32ab551d8223640167a58d53191531ec4e6494d1231214a384c46f8783070408d411600b2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit4 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm primes4 r4 m4 = ⟨r5, m5, (-29146677 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes5 : List Nat := [1423,1427,1429,1433,1439,1447]

private def r6 := r5 - removedBits 6 0x2d3859f0b3216542c9858f

private def m6 := m5 - removedBits 34 0x3cbc7858e773cdf770d6817c5b98acb1325d19aeb15bfa8f3d1c3a357318260c46998ca303ca0613b836b48c11555c2aa63f0c7da0cf6945c1d8e3aec49a039d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit5 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm primes5 r5 m5 = ⟨r6, m6, (-27601576 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes6 : List Nat := [1451,1453,1459,1471,1481,1483]

private def r7 := r6 - removedBits 6 0x2e585c90b7e16cc2d685ab

private def m7 := m6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit6 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm primes6 r6 m6 = ⟨r7, m7, (-26681851 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes7 : List Nat := [1487,1489,1493,1499,1511,1523]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit7 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm primes7 r7 m7 = ⟨rough5, mask1_5, (-25855177 : Int), false⟩) := ⟨by decide +kernel⟩

private theorem join7 : block 30110134441897 31110 1015808 32768 PLm NLm (primes7) r7 m7 = ⟨rough5, mask1_5, (-25855177 : Int), false⟩ :=
  unit7.down

private theorem join6 : block 30110134441897 31110 1015808 32768 PLm NLm (primes6 ++ primes7) r6 m6 = ⟨rough5, mask1_5, (-52537028 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit6.down join7

private theorem join5 : block 30110134441897 31110 1015808 32768 PLm NLm (primes5 ++ primes6 ++ primes7) r5 m5 = ⟨rough5, mask1_5, (-80138604 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit5.down join6

private theorem join4 : block 30110134441897 31110 1015808 32768 PLm NLm (primes4 ++ primes5 ++ primes6 ++ primes7) r4 m4 = ⟨rough5, mask1_5, (-109285281 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit4.down join5

private theorem join3 : block 30110134441897 31110 1015808 32768 PLm NLm (primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r3 m3 = ⟨rough5, mask1_5, (-140433739 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit3.down join4

private theorem join2 : block 30110134441897 31110 1015808 32768 PLm NLm (primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r2 m2 = ⟨rough5, mask1_5, (-172758299 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit2.down join3

private theorem join1 : block 30110134441897 31110 1015808 32768 PLm NLm (primes1 ++ primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r1 m1 = ⟨rough5, mask1_5, (-206785555 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit1.down join2

private theorem join0 : block 30110134441897 31110 1015808 32768 PLm NLm (primes0 ++ primes1 ++ primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) rough4 mask1_4 = ⟨rough5, mask1_5, (-242462881 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit0.down join1

theorem registered_group : block 30110134441897 31110 1015808 32768 PLm NLm g4 rough4 mask1_4 = ⟨rough5, mask1_5, (-242462881 : Int), false⟩ := join0
end Micro1_4

private noncomputable def check1_4 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm g4 rough4 mask1_4 = ⟨rough5, mask1_5, (-242462881 : ℤ), false⟩) := ⟨Micro1_4.registered_group⟩

private def mask1_6 : ℕ := 0x86000122000090884012020c20020c04112020400080c10100500100490000084400c00100024000002000100c029801004000000020104001841008800020020801008928000305201000828000000204048840040208204900300801204021108020020024004900a2080010c800b0880004002000404412114000080084420100500004080824000810000000000800032422080c10902022000084080100010080020410110000800400014180c204000048000124020200800200064201200108820004001001000041048004244904801000000060000040801020004040108108300205000128140008220b4092080122402000082014422004010800104000c80420080080120006080490180120800430004802c00404400c001049100040100100860024041008008808201001204100029020004000240100128060040800900205001048828800104005200100068000a20048a4082400100010090810412484100420102900c04430402982020080000c200001000004000000040000800200000108120a4080802004000c00110002010802500480000004110404010000000400580184000180020822424814082020880100c00900512002000824000110102480800800400080080014014022024400080880c024801000109000025820140000008001a0400882000110084024006000030c00010026014000124010c008141000200000061808028040308801861004200048908900200865a0000804c10004484420102500800000026004800404000006090800004080480080500480190804080400580100c000020001000248a2000112024420020086d00522000090800000186420020902002000014402802420000104424002400800410c90012400c020a0010110100804000416006800824410030090c00400030c20100800400020006082000804080c00180002400520492002830002000410110802802004032000d20122000080880010002000804904000000100020810020882180014816500480000886100010402504082814d000200140a0000000100000890804000000100804080030000190002002c008001b00240140008004008108108101a21000200004020a4000002100812004484010000112022180024080030000414404100002000000884010020d80000006102c008200048a01001020240a04200820001020940020901001061100241020004205804860120021020044308140028221008008948100020800b00048008004008000004000000100148000001240200068021008841040200000100000b0490010422080514010004000800080800802112004010410000022920004080800910180020812112030400000002182010002000000894000002030000912010400180000900102800024820082120000104812800c200040000068908000800244a01000104840048a4900000480110000100010024124000000d028000040a0080920020114020094000000490c10182102400500000900c00102030000012002002404012984000d805a04008040009804900340001228025840008000200a00104200900228a0404002802422880000810016100100120800084020426004c00800002004080810184002420410022000010520100420094020004510006800430100000c84102000c00010892104000002020000000010880080884180900004500000004400082510002110000424090004800010504110400004002480010002014010400500432000002002000000004412106180880800020422500820004010000010084000010482020000982402020104084006000d80520022900c00102004430100422820400830000002020400410012002000020020090d00080114420804000080014080100820104084c02010810180010092100000102080000800012000110002002810c200b0080810520000010c24900000900020090980010806100082100100080004412000502004400024000830020000000082000024180024900002000010000104100000020c10996800400424082110010900420082182c100240100020001101004800140040008841104040008200060a0080800100002520402800030820004c80010802000090004002000000190020010032404080004094802c804140201101009020040201804009004308009044100804008a01008000204108940060205024808a00800200860000040140108000200008108000000840040120200a0024080090820d04000410004000004030026002410900484000094c22124000002000012c240a00001801020060000900000220a0030000086800d04120c00800502022084084100112120090810804002004100406080910000120004082d000841000000024208205008800004101040004028041108804004a0100900400010096000012584000420112000c000804200100109061848840824029200104040000209201000021000000a2424400004c02c000040100001100800a0006000820c040000201801208040800900024000201048020800204a04800a00041000000044040000300200000100804021840100209140324801200a4880000100004410980002402430004100010822020c201064001040a40200800000001100048001100021300341141020840304200101004800900100021008000104009800108805848000068009200040360800020045000000041204221200000040000200100040024125000148808100020800000821068109020040108100101040b0010000800800500022004c200a01a08008000124a4000426010812502004080904000820100c801140004a4080800010800002414480100d009220840360004300204808020021024204344a01021020060004800141008820200060800300004000208004100a0000030004402902000090014832182020400804000c20010084110120400004004112120d00424000004000084000820000910120020890182010120100002004d025001b00028000028200a44008000001000040040000209201004841848000804000820000000a24008a0100420100184800880112426410400814000c201100040001020000104001821020000300008140000000808100060108060308800028101005940008040000a00800008108320800200021805104061000a00004000024000869100208060200b08101120a4030c10000410404400004000100484010420102120004080022800902180120890800400500400014000800900100000804000802404c12184110004490010010d20480400422880120c040000000101028001104a4000400082000004094820582124082000800000090826082400100414014000910000480830102012084120420090030c00100090000002c00010802182c201004044a2000000120024030002500100080004800c101224300048868200004304000021029840800108824000a00244140120004041000a01004128040240a4080010c004800028100004a6000800194000000090000110000400000004804400000100800886010900104002000010084000c901820004001040008005000a2000004810902ca0000004902c100840140200840200a2404080110430804000802114010920080000086910506000090080022080120000000010024104000000130180084420084020100104410802c300020008908009001820940220048304000100a00104020a6020004010010420000020082c20400014024012020000404006104000000080c02806800084410490080802422104030000402104100c120041100000804001021109000148840100008801000020008304800000000001008a6024010084100002190080080012020020006800020804010004880800804100804106100120000010002000c060244300008008044b08001828301020008068000021800800221000000205244000008124001208b40021200024140000800008040004228120001a0490020000102400014036800000504410c22014122004000420080900184080814110400800400080800c004a00000009008008220a04160041100204100060000300a21800001060200044804800000000800904909820024a00300000008005024008108024021020040200040020020048800804001041000141040000a0000424000010902180000014422880020002094420520000080002502100084014080002800010026000400004500020000020420404002892402404010800080002120100c00000810000104032000c02804010006000c12c000000860849000044108140168008204000a2980802400014800800000100000004884810482004c020140021824008000008021001048048804001021a0414082002000100482100020d020004041900201020044068040308a01840a0004800000014000000122c22404800000000000400c10000010000504004800830002120090184402100130800006000902400010110410104000010100400822180080000420080020802100000c801200001020100801808200064024204044020900200a0000402100100102030c201808001000848100840200060208128820100045140000005121001044300000009a0120400104420004484092900c100004200020009300025040808140004000900108020124a40004020000124021004201940005200240901108005044a04220140120a00240200805004000940940000200221000128008004001004841004028820100a0110100800124402812400020020000002102000000800180900820100010080820120010402880800c00000002002002084100480080000800410000910000c860000101105121a00a0010100020800490086004020180480c04016110000490420010520480180ca0082100502004412100820000000802914c02002090400004420024004090800800582010000802802004004026100820900020810002000002104880180000820500820100812020014084000400c000800340041020224000020061220005200000921200820800100001028024240800000008a60000200000000800100160044129200048000941104000200220000000004204060001104020808300144000a0430006800810000104c020000021a00244b0002102006100806004c001801a08000020000844840800008224021000248104009021000800120004060200200149000020100021009321000148020001100004804028800008204340808000024001200009060009000008008040201a0400000810102882410480000c101000040060100100840800141060028805140240025001000804001821205020144920040100840000200004100840140861001101240000008809004000204100901300844140200008000040900900040201821000801144009000a4880000800882084010080030022400086800900006030400104102c00080420980902104030420880000080504882100400880580832004000906414020082910800410802800c325260800041908108201000800801120001348a0012400180414004810420d00400c800021008044000b010010002040008208002008208040001082008000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def check1_5 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm g5 rough5 mask1_5 = ⟨rough6, mask1_6, (-174052864 : ℤ), false⟩) := ⟨by decide +kernel⟩

private def mask1_7 : ℕ := 0x86000122000090884012020c20020c04112020400080c10100500100490000084400c00100024000002000100c029801004000000020104001841008800020020801008928000305201000828000000204048840040208204900300801204021108020020024004900a2080010c800b0880004002000404412114000080084420100500004080824000810000000000800032422080c10902022000084080100010080020410110000800400014180c204000048000124020200800200064201200108820004001001000041048004244904801000000060000040801020004040108108300205000128140008220b4092080122402000082014422004010800104000c80420080080120006080490180120800430004802c00404400c001049100040100100860024041008008808201001204100029020004000240100128060040800900205001048828800104005200100068000a20048a4082400100010090810412484100420102900c04430402982020080000c200001000004000000040000800200000108120a4080802004000c00110002010802500480000004110404010000000400580184000180020822424814082020880100c00900512002000824000110102480800800400080080014014022024400080880c024801000109000025820140000008001a0400882000110084024006000030c00010026014000124010c008141000200000061808028040308801861004200048908900200865a0000804c10004484420102500800000026004800404000006090800004080480080500480190804080400580100c000020001000248a2000112024420020086d00522000090800000186420020902002000014402802420000104424002400800410c90012400c020a0010110100804000416006800824410030090c00400030c20100800400020006082000804080c00180002400520492002830002000410110802802004032000d20122000080880010002000804904000000100020810020882180014816500480000886100010402504082814d000200140a0000000100000890804000000100804080030000190002002c008001b00240140008004008108108101a21000200004020a4000002100812004484010000112022180024080030000414404100002000000884010020d80000006102c008200048a01001020240a04200820001020940020901001061100241020004205804860120021020044308140028221008008948100020800b00048008004008000004000000100148000001240200068021008841040200000100000b0490010422080514010004000800080800802112004010410000022920004080800910180020812112030400000002182010002000000894000002030000912010400180000900102800024820082120000104812800c200040000068908000800244a01000104840048a4900000480110000100010024124000000d028000040a0080920020114020094000000490c10182102400500000900c00102030000012002002404012984000d805a04008040009804900340001228025840008000200a00104200900228a0404002802422880000810016100100120800084020426004c00800002004080810184002420410022000010520100420094020004510006800430100000c84102000c00010892104000002020000000010880080884180900004500000004400082510002110000424090004800010504110400004002480010002014010400500432000002002000000004412106180880800020422500820004010000010084000010482020000982402020104084006000d80520022900c00102004430100422820400830000002020400410012002000020020090d00080114420804000080014080100820104084c02010810180010092100000102080000800012000110002002810c200b0080810520000010c24900000900020090980010806100082100100080004412000502004400024000830020000000082000024180024900002000010000104100000020c10996800400424082110010900420082182c100240100020001101004800140040008841104040008200060a0080800100002520402800030820004c80010802000090004002000000190020010032404080004094802c804140201101009020040201804009004308009044100804008a01008000204108940060205024808a00800200860000040140108000200008108000000840040120200a0024080090820d04000410004000004030026002410900484000094c22124000002000012c240a00001801020060000900000220a0030000086800d04120c00800502022084084100112120090810804002004100406080910000120004082d000841000000024208205008800004101040004028041108804004a0100900400010096000012584000420112000c000804200100109061848840824029200104040000209201000021000000a2424400004c02c000040100001100800a0006000820c040000201801208040800900024000201048020800204a04800a00041000000044040000300200000100804021840100209140324801200a4880000100004410980002402430004100010822020c201064001040a40200800000001100048001100021300341141020840304200101004800900100021008000104009800108805848000068009200040360800020045000000041204221200000040000200100040024125000148808100020800000821068109020040108100101040b0010000800800500022004c200a01a08008000124a4000426010812502004080904000820100c801140004a4080800010800002414480100d009220840360004300204808020021024204344a01021020060004800141008820200060800300004000208004100a0000030004402902000090014832182020400804000c20010084110120400004004112120d00424000004000084000820000910120020890182010120100002004d025001b00028000028200a44008000001000040040000209201004841848000804000820000000a24008a0100420100184800880112426410400814000c201100040001020000104001821020000300008140000000808100060108060308800028101005940008040000a00800008108320800200021805104061000a00004000024000869100208060200b08101120a4030c10000410404400004000100484010420102120004080022800902180120890800400500400014000800900100000804000802404c12184110004490010010d20480400422880120c040000000101028001104a4000400082000004094820582124082000800000090826082400100414014000910000480830102012084120420090030c00100090000002c00010802182c201004044a2000000120024030002500100080004800c101224300048868200004304000021029840800108824000a00244140120004041000a01004128040240a4080010c004800028100004a6000800194000000090000110000400000004804400000100800886010900104002000010084000c901820004001040008005000a2000004810902ca0000004902c100840140200840200a2404080110430804000802114010920080000086910506000090080022080120000000010024104000000130180084420084020100104410802c300020008908009001820940220048304000100a00104020a6020004010010420000020082c20400014024012020000404006104000000080c02806800084410490080802422104030000402104100c120041100000804001021109000148840100008801000020008304800000000001008a6024010084100002190080080012020020006800020804010004880800804100804106100120000010002000c060244300008008044b08001828301020008068000021800800221000000205244000008124001208b40021200024140000800008040004228120001a0490020000102400014036800000504410c22014122004000420080900184080814110400800400080800c004a00000009008008220a04160041100204100060000300a21800001060200044804800000000800904909820024a00300000008005024008108024021020040200040020020048800804001041000141040000a0000424000010902180000014422880020002094420520000080002502100084014080002800010026000400004500020000020420404002892402404010800080002120100c00000810000104032000c02804010006000c12c000000860849000044108140168008204000a2980802400014800800000100000004884810482004c020140021824008000008021001048048804001021a0414082002000100482100020d020004041900201020044068040308a01840a0004800000014000000122c22404800000000000400c10000010000504004800830002120090184402100130800006000902400010110410104000010100400822180080000420080020802100000c801200001020100801808200064024204044020900200a0000402100100102030c201808001000848100840200060208128820100045140000005121001044300000009a0120400104420004484092900c100004200020009300025040808140004000900108020124a40004020000124021004201940005200240901108005044a04220140120a00240200805004000940940000200221000128008004001004841004028820100a0110100800124402812400020020000002102000000800180900820100010080820120010402880800c00000002002002084100480080000800410000910000c860000101105121a00a0010100020800490086004020180480c04016110000490420010520480180ca0082100502004412100820000000802914c02002090400004420024004090800800582010000802802004004026100820900020810002000002104880180000820500820100812020014084000400c000800340041020224000020061220005200000921200820800100001028024240800000008a60000200000000800100160044129200048000941104000200220000000004204060001104020808300144000a0430006800810000104c020000021a00244b0002102006100806004c001801a08000020000844840800008224021000248104009021000800120004060200200149000020100021009321000148020001100004804028800008204340808000024001200009060009000008008040201a0400000810102882410480000c101000040060100100840800141060028805140240025001000804001821205020144920040100840000200004100840140861001101240000008809004000204100901300844140200008000040900900040201821000801144009000a4880000800882084010080030022400086800900006030400104102c00080420980902104030420880000080504882100400880580832004000906414020082910800410802800c325260800041908108201000800801120001348a0012400180414004810420d00400c800021008044000b010010002040008208002008208040001082008000000

namespace Micro1_6
private def primes0 : List Nat := [1889,1901,1907,1913,1931,1933]

private def r1 := rough6 - removedBits 6 0x3c6878b0ef21dcc3b68761

private def m1 := mask1_6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit0 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm primes0 rough6 mask1_6 = ⟨r1, m1, (-18147397 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes1 : List Nat := [1949,1951,1973,1979,1987,1993]

private def r2 := r1 - removedBits 6 0x3e487c30f761ed43cf879d

private def m2 := m1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit1 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm primes1 r1 m1 = ⟨r2, m2, (-17248069 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes2 : List Nat := [1997,1999,2003,2011,2017,2027]

private def r3 := r2 - removedBits 6 0x3f587e10fb61f4c3e787cd

private def m3 := m2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit2 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm primes2 r2 m2 = ⟨r3, m3, (-16725677 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes3 : List Nat := [2029,2039,2053,2063,2069,2081]

private def r4 := r3 - removedBits 6 0x4108815101e20143fb87ed

private def m4 := m3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit3 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm primes3 r3 m3 = ⟨r4, m4, (-16110227 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes4 : List Nat := [2083,2087,2089,2099,2111,2113]

private def r5 := r4 - removedBits 6 0x420883f106620a44138823

private def m5 := m4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit4 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm primes4 r4 m4 = ⟨r5, m5, (-15528688 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes5 : List Nat := [2129,2131,2137,2141,2143,2153]

private def r6 := r5 - removedBits 6 0x434885f10ba21644298851

private def m6 := m5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit5 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm primes5 r5 m5 = ⟨r6, m6, (-14924962 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes6 : List Nat := [2161,2179,2203,2207,2213,2221]

private def r7 := r6 - removedBits 6 0x45688a5113e226c4418871

private def m7 := m6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit6 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm primes6 r6 m6 = ⟨r7, m7, (-14201370 : Int), false⟩) := ⟨by decide +kernel⟩

private def primes7 : List Nat := [2237,2239,2243,2251,2267,2269]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def unit7 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm primes7 r7 m7 = ⟨rough7, mask1_7, (-13598157 : Int), false⟩) := ⟨by decide +kernel⟩

private theorem join7 : block 30110134441897 31110 1015808 32768 PLm NLm (primes7) r7 m7 = ⟨rough7, mask1_7, (-13598157 : Int), false⟩ :=
  unit7.down

private theorem join6 : block 30110134441897 31110 1015808 32768 PLm NLm (primes6 ++ primes7) r6 m6 = ⟨rough7, mask1_7, (-27799527 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit6.down join7

private theorem join5 : block 30110134441897 31110 1015808 32768 PLm NLm (primes5 ++ primes6 ++ primes7) r5 m5 = ⟨rough7, mask1_7, (-42724489 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit5.down join6

private theorem join4 : block 30110134441897 31110 1015808 32768 PLm NLm (primes4 ++ primes5 ++ primes6 ++ primes7) r4 m4 = ⟨rough7, mask1_7, (-58253177 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit4.down join5

private theorem join3 : block 30110134441897 31110 1015808 32768 PLm NLm (primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r3 m3 = ⟨rough7, mask1_7, (-74363404 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit3.down join4

private theorem join2 : block 30110134441897 31110 1015808 32768 PLm NLm (primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r2 m2 = ⟨rough7, mask1_7, (-91089081 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit2.down join3

private theorem join1 : block 30110134441897 31110 1015808 32768 PLm NLm (primes1 ++ primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r1 m1 = ⟨rough7, mask1_7, (-108337150 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit1.down join2

private theorem join0 : block 30110134441897 31110 1015808 32768 PLm NLm (primes0 ++ primes1 ++ primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) rough6 mask1_6 = ⟨rough7, mask1_7, (-126484547 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit0.down join1

theorem registered_group : block 30110134441897 31110 1015808 32768 PLm NLm g6 rough6 mask1_6 = ⟨rough7, mask1_7, (-126484547 : Int), false⟩ := join0
end Micro1_6

private noncomputable def check1_6 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm g6 rough6 mask1_6 = ⟨rough7, mask1_7, (-126484547 : ℤ), false⟩) := ⟨Micro1_6.registered_group⟩

private def mask1_8 : ℕ := 0x86000122000090884012020c20020c04112020400080c10100500100490000084400c00100024000002000100c029801004000000020104001841008800020020801008928000305201000828000000204048840040208204900300801204021108020020024004900a2080010c800b0880004002000404412114000080084420100500004080824000810000000000800032422080c10902022000084080100010080020410110000800400014180c204000048000124020200800200064201200108820004001001000041048004244904801000000060000040801020004040108108300205000128140008220b4092080122402000082014422004010800104000c80420080080120006080490180120800430004802c00404400c001049100040100100860024041008008808201001204100029020004000240100128060040800900205001048828800104005200100068000a20048a4082400100010090810412484100420102900c04430402982020080000c200001000004000000040000800200000108120a4080802004000c00110002010802500480000004110404010000000400580184000180020822424814082020880100c00900512002000824000110102480800800400080080014014022024400080880c024801000109000025820140000008001a0400882000110084024006000030c00010026014000124010c008141000200000061808028040308801861004200048908900200865a0000804c10004484420102500800000026004800404000006090800004080480080500480190804080400580100c000020001000248a2000112024420020086d00522000090800000186420020902002000014402802420000104424002400800410c90012400c020a0010110100804000416006800824410030090c00400030c20100800400020006082000804080c00180002400520492002830002000410110802802004032000d20122000080880010002000804904000000100020810020882180014816500480000886100010402504082814d000200140a0000000100000890804000000100804080030000190002002c008001b00240140008004008108108101a21000200004020a4000002100812004484010000112022180024080030000414404100002000000884010020d80000006102c008200048a01001020240a04200820001020940020901001061100241020004205804860120021020044308140028221008008948100020800b00048008004008000004000000100148000001240200068021008841040200000100000b0490010422080514010004000800080800802112004010410000022920004080800910180020812112030400000002182010002000000894000002030000912010400180000900102800024820082120000104812800c200040000068908000800244a01000104840048a4900000480110000100010024124000000d028000040a0080920020114020094000000490c10182102400500000900c00102030000012002002404012984000d805a04008040009804900340001228025840008000200a00104200900228a0404002802422880000810016100100120800084020426004c00800002004080810184002420410022000010520100420094020004510006800430100000c84102000c00010892104000002020000000010880080884180900004500000004400082510002110000424090004800010504110400004002480010002014010400500432000002002000000004412106180880800020422500820004010000010084000010482020000982402020104084006000d80520022900c00102004430100422820400830000002020400410012002000020020090d00080114420804000080014080100820104084c02010810180010092100000102080000800012000110002002810c200b0080810520000010c24900000900020090980010806100082100100080004412000502004400024000830020000000082000024180024900002000010000104100000020c10996800400424082110010900420082182c100240100020001101004800140040008841104040008200060a0080800100002520402800030820004c80010802000090004002000000190020010032404080004094802c804140201101009020040201804009004308009044100804008a01008000204108940060205024808a00800200860000040140108000200008108000000840040120200a0024080090820d04000410004000004030026002410900484000094c22124000002000012c240a00001801020060000900000220a0030000086800d04120c00800502022084084100112120090810804002004100406080910000120004082d000841000000024208205008800004101040004028041108804004a0100900400010096000012584000420112000c000804200100109061848840824029200104040000209201000021000000a2424400004c02c000040100001100800a0006000820c040000201801208040800900024000201048020800204a04800a00041000000044040000300200000100804021840100209140324801200a4880000100004410980002402430004100010822020c201064001040a40200800000001100048001100021300341141020840304200101004800900100021008000104009800108805848000068009200040360800020045000000041204221200000040000200100040024125000148808100020800000821068109020040108100101040b0010000800800500022004c200a01a08008000124a4000426010812502004080904000820100c801140004a4080800010800002414480100d009220840360004300204808020021024204344a01021020060004800141008820200060800300004000208004100a0000030004402902000090014832182020400804000c20010084110120400004004112120d00424000004000084000820000910120020890182010120100002004d025001b00028000028200a44008000001000040040000209201004841848000804000820000000a24008a0100420100184800880112426410400814000c201100040001020000104001821020000300008140000000808100060108060308800028101005940008040000a00800008108320800200021805104061000a00004000024000869100208060200b08101120a4030c10000410404400004000100484010420102120004080022800902180120890800400500400014000800900100000804000802404c12184110004490010010d20480400422880120c040000000101028001104a4000400082000004094820582124082000800000090826082400100414014000910000480830102012084120420090030c00100090000002c00010802182c201004044a2000000120024030002500100080004800c101224300048868200004304000021029840800108824000a00244140120004041000a01004128040240a4080010c004800028100004a6000800194000000090000110000400000004804400000100800886010900104002000010084000c901820004001040008005000a2000004810902ca0000004902c100840140200840200a2404080110430804000802114010920080000086910506000090080022080120000000010024104000000130180084420084020100104410802c300020008908009001820940220048304000100a00104020a6020004010010420000020082c20400014024012020000404006104000000080c02806800084410490080802422104030000402104100c120041100000804001021109000148840100008801000020008304800000000001008a6024010084100002190080080012020020006800020804010004880800804100804106100120000010002000c060244300008008044b08001828301020008068000021800800221000000205244000008124001208b40021200024140000800008040004228120001a0490020000102400014036800000504410c22014122004000420080900184080814110400800400080800c004a00000009008008220a04160041100204100060000300a21800001060200044804800000000800904909820024a00300000008005024008108024021020040200040020020048800804001041000141040000a0000424000010902180000014422880020002094420520000080002502100084014080002800010026000400004500020000020420404002892402404010800080002120100c00000810000104032000c02804010006000c12c000000860849000044108140168008204000a2980802400014800800000100000004884810482004c020140021824008000008021001048048804001021a0414082002000100482100020d020004041900201020044068040308a01840a0004800000014000000122c22404800000000000400c10000010000504004800830002120090184402100130800006000902400010110410104000010100400822180080000420080020802100000c801200001020100801808200064024204044020900200a0000402100100102030c201808001000848100840200060208128820100045140000005121001044300000009a0120400104420004484092900c100004200020009300025040808140004000900108020124a40004020000124021004201940005200240901108005044a04220140120a00240200805004000940940000200221000128008004001004841004028820100a0110100800124402812400020020000002102000000800180900820100010080820120010402880800c00000002002002084100480080000800410000910000c860000101105121a00a0010100020800490086004020180480c04016110000490420010520480180ca0082100502004412100820000000802914c02002090400004420024004090800800582010000802802004004026100820900020810002000002104880180000820500820100812020014084000400c000800340041020224000020061220005200000921200820800100001028024240800000008a60000200000000800100160044129200048000941104000200220000000004204060001104020808300144000a0430006800810000104c020000021a00244b0002102006100806004c001801a08000020000844840800008224021000248104009021000800120004060200200149000020100021009321000148020001100004804028800008204340808000024001200009060009000008008040201a0400000810102882410480000c101000040060100100840800141060028805140240025001000804001821205020144920040100840000200004100840140861001101240000008809004000204100901300844140200008000040900900040201821000801144009000a4880000800882084010080030022400086800900006030400104102c00080420980902104030420880000080504882100400880580832004000906414020082910800410802800c325260800041908108201000800801120001348a0012400180414004810420d00400c800021008044000b010010002040008208002008208040001082008000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def check1_7 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm g7 rough7 mask1_7 = ⟨rough8, mask1_8, (-21522137 : ℤ), false⟩) := ⟨by decide +kernel⟩

private theorem tail1_8 : raw 1015808 rest8 rough8 mask1_8 = 0 := rfl

private theorem tail1_7 : raw 1015808 rest7 rough7 mask1_7 = (-21522137 : ℤ) :=
  (continue_block 30110134441897 31110 1015808 32768 PLm NLm g7 rest8
    rough7 mask1_7 rough8 mask1_8 (-21522137 : ℤ) check1_7.down).trans
      (congrArg (fun q : ℤ => (-21522137 : ℤ) + q) tail1_8)

private theorem tail1_6 : raw 1015808 rest6 rough6 mask1_6 = (-148006684 : ℤ) :=
  (continue_block 30110134441897 31110 1015808 32768 PLm NLm g6 rest7
    rough6 mask1_6 rough7 mask1_7 (-126484547 : ℤ) check1_6.down).trans
      (congrArg (fun q : ℤ => (-126484547 : ℤ) + q) tail1_7)

private theorem tail1_5 : raw 1015808 rest5 rough5 mask1_5 = (-322059548 : ℤ) :=
  (continue_block 30110134441897 31110 1015808 32768 PLm NLm g5 rest6
    rough5 mask1_5 rough6 mask1_6 (-174052864 : ℤ) check1_5.down).trans
      (congrArg (fun q : ℤ => (-174052864 : ℤ) + q) tail1_6)

private theorem tail1_4 : raw 1015808 rest4 rough4 mask1_4 = (-564522429 : ℤ) :=
  (continue_block 30110134441897 31110 1015808 32768 PLm NLm g4 rest5
    rough4 mask1_4 rough5 mask1_5 (-242462881 : ℤ) check1_4.down).trans
      (congrArg (fun q : ℤ => (-242462881 : ℤ) + q) tail1_5)

private theorem tail1_3 : raw 1015808 rest3 rough3 mask1_3 = (-932807199 : ℤ) :=
  (continue_block 30110134441897 31110 1015808 32768 PLm NLm g3 rest4
    rough3 mask1_3 rough4 mask1_4 (-368284770 : ℤ) check1_3.down).trans
      (congrArg (fun q : ℤ => (-368284770 : ℤ) + q) tail1_4)

private theorem tail1_2 : raw 1015808 rest2 rough2 mask1_2 = (-1544232689 : ℤ) :=
  (continue_block 30110134441897 31110 1015808 32768 PLm NLm g2 rest3
    rough2 mask1_2 rough3 mask1_3 (-611425490 : ℤ) check1_2.down).trans
      (congrArg (fun q : ℤ => (-611425490 : ℤ) + q) tail1_3)

private theorem tail1_1 : raw 1015808 rest1 rough1 mask1_1 = (-2513085434 : ℤ) :=
  (continue_block 30110134441897 31110 1015808 32768 PLm NLm g1 rest2
    rough1 mask1_1 rough2 mask1_2 (-968852745 : ℤ) check1_1.down).trans
      (congrArg (fun q : ℤ => (-968852745 : ℤ) + q) tail1_2)

private theorem tail1_0 : raw 1015808 rest0 RLm (2^32768-1) = (-3472161549 : ℤ) :=
  (continue_block 30110134441897 31110 1015808 32768 PLm NLm g0 rest1
    RLm (2^32768-1) rough1 mask1_1 (-959076115 : ℤ) check1_0.down).trans
      (congrArg (fun q : ℤ => (-959076115 : ℤ) + q) tail1_1)

theorem segment_1015808 : raw 1015808 MLm RLm (2^32768-1) = (-3472161549 : ℤ) := by
  rw [complete_primes]
  exact tail1_0

theorem registered_total : Joined.run 32768 2 983040 = (-7005722071 : ℤ) := by
  change raw 983040 MLm RLm (2^32768-1) +
    (raw 1015808 MLm RLm (2^32768-1) + 0) = _
  rw [segment_983040, segment_1015808]
  decide

end W844MiddleSlice4_1.RowCertificate

section
namespace W844Interval4_1

abbrev At (a : ℕ) (v : ℤ) : Prop := W844MiddleSlice4_1.H2MiddleChain.state 30110134441897 31110 2343 175 a = W844MiddleSlice4_1.H2MiddleChain.state 30110134441897 31110 2343 175 983040 + v

theorem initialState : At 983040 0 := by simp [At]

private noncomputable def verified1048576 : PLift (W844MiddleSlice4_1.W844Large4.runL 32768 2 983040 = (-7005722071 : ℤ)) := ⟨(W844MiddleSlice4_1.Joined.run_eq 32768 2 983040).symm.trans
    W844MiddleSlice4_1.RowCertificate.registered_total⟩

theorem m1048576 : At 1048576 (-7005722071) :=
  W844MiddleSlice4_1.W844Large4.midAdvance (A := 983040) 32768 2 (-7005722071) initialState
    (he := verified1048576.down) (hadd := by omega)

end W844Interval4_1

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
  have hp (a : ℕ) : W844MiddleSlice4_1.PublicPrefix.part 30110134441897 31110 2343 a = W844MiddleSlice4_1.H2MiddleChain.state 30110134441897 31110 2343 175 a :=
    W844MiddleSlice4_1.PublicPrefix.part_eq_state 30110134441897 31110 2343 175 a
      (by decide) (by decide) (by decide) (fun m hm => by nlinarith)
  change W844MiddleSlice4_1.PublicPrefix.part 30110134441897 31110 2343 1048576 = W844MiddleSlice4_1.PublicPrefix.part 30110134441897 31110 2343 983040 + (-7005722071 : ℤ)
  rw [hp 1048576, hp 983040]
  exact W844Interval4_1.m1048576
end
