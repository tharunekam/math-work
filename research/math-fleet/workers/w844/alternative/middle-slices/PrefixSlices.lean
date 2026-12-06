import Mathlib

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
  simp only [rank, card_filter, sum_range_add, Nat.testBit_shiftRight] <;> simp [Nat.add_comm]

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

#print axioms W844.PrefixSlices.weighted_correct
