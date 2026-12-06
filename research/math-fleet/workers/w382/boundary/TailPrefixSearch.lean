import TailOrigin
import ExactPrefixDecision
import PrefixCatalogue

namespace Erdos142Interval90.Tail.PrefixSearch
open FourTermInterval FourTermInterval.Capped FourTermInterval.Extrema
open Erdos142Interval90.UnitCover

/-- Count every right-hand position still possible after the first 67 actual sites. -/
def smallRoom (word : Nat) : Bool :=
  decide (fastPopulation word +
    fastPopulation ((2^90-1) ^^^ (word ||| excluded word)) ≤ 40)

theorem smallRoom_sound {word : Nat} (ok : smallRoom word = true) :
    Upper word (excluded word) 40 := by
  apply leaf []
  have h : fastPopulation word +
      fastPopulation ((2^90-1) ^^^ (word ||| excluded word)) ≤ 40 := of_decide_eq_true ok
  simpa only [outside, unions, Nat.zero_or, caps, credit, List.map_nil,
    List.sum_nil, Nat.add_zero, fastPopulation_eq] using h

def accepted (table : ForwardCatalogue.MaskSet) (word : Nat) : Bool :=
  smallRoom word || table.contains word

/-- The finite classifier tests precisely those middle populations for which
the independently verified 23-site interval bound leaves work. -/
theorem from_classified {s : Nat → Bool} {left : Nat} {cs : List Nat}
    (free : Free s 90) (origin : mask s 0 45 = left) (known : CapsValid cs)
    (middleBound : count s 45 22 ≤ 13) (tailBound : count s 67 23 ≤ 14)
    (rules : Nat → List (ForwardCapped.Rule 67))
    (exceptions : ForwardCatalogue.MaskSet) (certified : Family exceptions.words)
    (checked : ∀ k ≤ 13, 40 < count left.testBit 0 45 + k + 14 →
      ForwardCatalogue.classify (bound cs) (accepted exceptions) rules
        22 45 left (PrefixCatalogue.bans rules left 45) left k = true) :
    count s 0 90 ≤ 40 := by
  have leftCount : count s 0 45 = count left.testBit 0 45 :=
    Erdos142Interval90.Boundary.ExactPrefix.count_from_mask origin rfl
  have first : count s 0 67 = count s 0 45 + count s 45 22 := count_append s 0 45 22
  have whole : count s 0 90 = count s 0 67 + count s 67 23 := count_append s 0 67 23
  by_cases safe : count left.testBit 0 45 + count s 45 22 + 14 ≤ 40
  · omega
  have shortFree : Free s 67 := by
    intro a d pos room x0 x1 x2 x3
    exact free a d pos (by omega) x0 x1 x2 x3
  have range : left < 2^45 := by
    rw [← origin]
    exact Erdos142Interval90.TruthColumns.mask_bounded s 0 45
  have past (i : Nat) (on : left.testBit i = true) : s i = true := by
    by_cases within : i < 45
    · have bit := mask_testBit s 0 45 i within
      rw [origin, Nat.zero_add] at bit
      exact bit.symm.trans on
    · have outside : left.testBit i = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le range (Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 45 ≤ i)))
      exact False.elim (Bool.noConfusion (on.symm.trans outside))
  have h := ForwardCatalogue.complete rules shortFree (bound_sound known shortFree)
    22 45 left (PrefixCatalogue.bans rules left 45) left (count s 45 22) (by decide)
    past (PrefixCatalogue.bans_sound rules shortFree past 45) rfl
    (checked (count s 45 22) middleBound (by omega))
  have assembled : mask s 0 67 = left + 2^45 * mask s 45 22 := by
    simpa only [origin, Nat.zero_add] using PrefixCatalogue.mask_append s 0 45 22
  rw [← assembled] at h
  rcases Bool.or_eq_true_iff.mp h with direct | listed
  · exact originalCase free rfl (smallRoom_sound direct)
  · exact certified free (exceptions.contains_mem _ listed)

/-- A finite prefix test shared by the outer first-half enumeration. -/
def middleChecks (cs : List Nat) (rules : Nat → List (ForwardCapped.Rule 67))
    (exceptions : ForwardCatalogue.MaskSet) (left : Nat) : Bool :=
  (List.range 14).all fun k =>
    decide (count left.testBit 0 45 + k + 14 ≤ 40) ||
    ForwardCatalogue.classify (bound cs) (accepted exceptions) rules 22 45 left
      (PrefixCatalogue.bans rules left 45) left k

/-- An outer check over actual 45-site selections discharges an entire population
without assuming a separate list of every first-half mask. -/
theorem population_from_enumeration {cs : List Nat} {population : Nat}
    (known : CapsValid cs) (front : Nat → List (ForwardCapped.Rule 45))
    (middle : Nat → List (ForwardCapped.Rule 67)) (exceptions : ForwardCatalogue.MaskSet)
    (certified : Family exceptions.words)
    (checked : ForwardCatalogue.classify (bound cs) (middleChecks cs middle exceptions)
      front 45 0 0 0 0 population = true)
    {s : Nat → Bool} (free : Free s 90) (size : count s 0 45 = population)
    (middleBound : count s 45 22 ≤ 13) (tailBound : count s 67 23 ≤ 14) :
    count s 0 90 ≤ 40 := by
  have ok : Free s 45 := by
    intro a d pos within h0 h1 h2 h3
    exact free a d pos (by omega) h0 h1 h2 h3
  have hit := ForwardCatalogue.complete front ok (bound_sound known ok)
    45 0 0 0 0 population (by decide) (by simp) (by simp) size.symm checked
  have checks : middleChecks cs middle exceptions (mask s 0 45) = true := by simpa using hit
  apply from_classified free rfl known middleBound tailBound middle exceptions certified
  intro k within large
  have pass := List.all_eq_true.mp checks k (List.mem_range.mpr (by omega : k < 14))
  rcases Bool.or_eq_true_iff.mp pass with low | acceptedCase
  · exact False.elim (Nat.not_le_of_gt large (of_decide_eq_true low))
  · exact acceptedCase

end Erdos142Interval90.Tail.PrefixSearch
