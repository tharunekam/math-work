import ImplicitTwelve

namespace Erdos142Interval90.MandatoryCapacity
open FourTermInterval FourTermInterval.GroupedMask
open Erdos142Interval90.PhysicalDecision Erdos142Interval90.ImplicitTwelve

/-- Drop site i from a bounded support. All other sites in its interval are preserved. -/
def clear (width word i : Nat) := word &&& ((2^width-1) ^^^ 2^i)

private theorem still {s : Nat → Bool} {width word i : Nat}
    (support : ∀ j < width, s j = true → word.testBit j = true) (off : s i = false) :
    ∀ j < width, s j = true → (clear width word i).testBit j = true := by
  intro j room on
  have different : i ≠ j := by
    intro same
    subst j
    exact Bool.noConfusion (off.symm.trans on)
  simp [clear,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
    Nat.testBit_two_pow_of_ne different,support j room on,room]

/-- At a saturated local upper bound, a site is compulsory whenever its removal lowers the bound. -/
theorem required {s : Nat → Bool} {cap : Nat → Nat} {width word i : Nat}
    (oracle : Oracle width cap) (small : word < 2^width) (free : Free s width)
    (support : ∀ j < width, s j = true → word.testBit j = true)
    (saturated : count s 0 width = cap word) (drops : cap (clear width word i) < cap word) :
    s i = true := by
  cases chosen : s i
  · have inside : clear width word i < 2^width := Nat.lt_of_le_of_lt Nat.and_le_left small
    have lower := oracle _ inside s free (still support chosen)
    omega
  · rfl

/-- The bit mask can be obtained by direct score queries or a separately checked packed table. -/
def marks (cap : Nat → Nat) (width word : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => marks cap width word i ||| (if cap (clear width word i) < cap word then 2^i else 0)

theorem marked {s : Nat → Bool} {cap : Nat → Nat} {width word : Nat}
    (oracle : Oracle width cap) (small : word < 2^width) (free : Free s width)
    (support : ∀ j < width, s j = true → word.testBit j = true) (sat : count s 0 width = cap word)
    (n j : Nat) (hit : (marks cap width word n).testBit j = true) : s j = true := by
  induction n with
  | zero => simp [marks] at hit
  | succ i ih =>
    rw [marks,Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with old | last
    · exact ih old
    · by_cases drops : cap (clear width word i) < cap word
      · simp only [if_pos drops,Nat.testBit_two_pow,decide_eq_true_eq] at last
        subst j
        exact required oracle small free support sat drops
      · simp [drops] at last

/-- This form also applies to masks obtained by crossing several physical decompositions. -/
theorem global_required {s : Nat → Bool} {goal board i : Nat}
    (free : Free s 90) (support : Supports s board) (counter : goal < count s 45 45)
    (close_without : ∀ t : Nat → Bool, Free t 90 → Supports t (clear 90 board i) →
      count t 45 45 ≤ goal) : s i = true := by
  cases chosen : s i
  · have cut := close_without s free (still support chosen)
    omega
  · rfl

theorem combine_known {s : Nat → Bool} {old forced : Nat} (a : Known s old) (b : Known s forced) :
    Known s (old ||| forced) := by
  intro i hit
  rw [Nat.testBit_or,Bool.or_eq_true] at hit
  rcases hit with h | h
  · exact a i h
  · exact b i h

theorem consistent {s : Nat → Bool} {word : Nat} (free : Free s 90) (held : Known s word) :
    word &&& forbidden word 29 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases yes : word.testBit i
  · simp [Nat.testBit_and,yes]
  · have known := held i yes
    simp [Nat.testBit_and,yes,forbidden_clear free held known.1 known.2 29]

/-- If all conditionally mandatory sites force a complete progression, the proposed excess is impossible. -/
theorem close {s : Nat → Bool} {goal old forced : Nat} (free : Free s 90) (held : Known s old)
    (needed : goal < count s 45 45 → Known s forced)
    (conflict : (old ||| forced) &&& forbidden (old ||| forced) 29 ≠ 0) : count s 45 45 ≤ goal := by
  apply Nat.le_of_not_lt
  intro counter
  exact conflict (consistent free (combine_known held (needed counter)))

end Erdos142Interval90.MandatoryCapacity
