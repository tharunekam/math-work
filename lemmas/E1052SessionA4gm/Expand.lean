import PureNumericDefault

/-!
# Exact arithmetic of the original packed H3 instructions

The original `WitegNumericInstructions.expand` is unchanged. These equations
relate one compressed binary instruction to its original base-nine digit and
remaining code, including the zero word. The original encoding and numeric
verifier retain their inherited authorship; the exact arithmetic interface is
by sess-20261214-0603-a4gm.
-/

namespace E1052SessionA4gm

/-- The next instruction in the inherited variable-width binary encoding. -/
def digit (word : Nat) : Nat :=
  if word.testBit 0 then 8 else if word.testBit 1 then 1 else 0

/-- The complete compressed suffix after the next inherited instruction. -/
def tail (word : Nat) : Nat :=
  word >>> (if word.testBit 0 then 1 else 2)

private def expandAux (fuel : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ next value =>
      if value = 0 then 0
      else if value.testBit 0 then 8 + 9 * next (value >>> 1)
      else (if value.testBit 1 then 1 else 0) + 9 * next (value >>> 2)) fuel

private theorem expandAux_zero_word (fuel : Nat) : expandAux fuel 0 = 0 := by
  cases fuel <;> rfl

private theorem expandAux_succ (fuel word : Nat) :
    expandAux (fuel + 1) word =
      if word = 0 then 0 else digit word + 9 * expandAux fuel (tail word) := by
  simp only [expandAux, digit, tail]
  cases word.testBit 0 <;> rfl

private theorem tail_lt_pow (word fuel : Nat) (h : word < 2 ^ (fuel + 1)) :
    tail word < 2 ^ fuel := by
  rw [Nat.pow_succ] at h
  unfold tail
  cases word.testBit 0 <;> simp only [Bool.false_eq_true, if_false, if_true,
    Nat.shiftRight_eq_div_pow, Nat.reducePow] <;> omega

private theorem expandAux_eq_of_bounds (fuel other word : Nat)
    (h : word < 2 ^ fuel) (h' : word < 2 ^ other) :
    expandAux fuel word = expandAux other word := by
  induction fuel generalizing other word with
  | zero =>
    have hw : word = 0 := by simpa using h
    subst word
    rw [expandAux_zero_word, expandAux_zero_word]
  | succ fuel ih =>
    cases other with
    | zero =>
      have hw : word = 0 := by simpa using h'
      subst word
      rw [expandAux_zero_word, expandAux_zero_word]
    | succ other =>
      rw [expandAux_succ, expandAux_succ]
      by_cases hw : word = 0
      · simp only [hw, if_pos]
      · simp only [if_neg hw]
        rw [ih other (tail word) (tail_lt_pow word fuel h)
          (tail_lt_pow word other h')]

private theorem expand_eq_aux (word : Nat) :
    WitegNumericInstructions.expand word = expandAux (word.log2 + 1) word := rfl

theorem expand_zero : WitegNumericInstructions.expand 0 = 0 := rfl

/-- One original base-nine step is exactly one compressed binary instruction. -/
theorem expand_step (word : Nat) :
    WitegNumericInstructions.expand word =
      digit word + 9 * WitegNumericInstructions.expand (tail word) := by
  by_cases hw : word = 0
  · subst word
    rfl
  · rw [expand_eq_aux, expandAux_succ, if_neg hw]
    have suffix : expandAux word.log2 (tail word) =
        WitegNumericInstructions.expand (tail word) := by
      rw [expand_eq_aux]
      exact expandAux_eq_of_bounds _ _ _
        (tail_lt_pow word word.log2 Nat.lt_log2_self) Nat.lt_log2_self
    rw [suffix]

theorem digit_lt_nine (word : Nat) : digit word < 9 := by
  unfold digit
  split
  · omega
  · split <;> omega

/-- The original decoder reads precisely the next packed instruction. -/
theorem expand_mod_nine (word : Nat) :
    WitegNumericInstructions.expand word % 9 = digit word := by
  rw [expand_step]
  have bound := digit_lt_nine word
  omega

/-- The original decoder retains precisely the expanded compressed suffix. -/
theorem expand_div_nine (word : Nat) :
    WitegNumericInstructions.expand word / 9 =
      WitegNumericInstructions.expand (tail word) := by
  rw [expand_step]
  have bound := digit_lt_nine word
  omega

end E1052SessionA4gm
