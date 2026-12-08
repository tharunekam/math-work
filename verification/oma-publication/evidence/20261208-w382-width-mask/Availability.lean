import Mathlib.Data.Nat.Choose.Basic

namespace W382WidthMask

def available (width banned : Nat) : Nat := (2^width-1) ^^^ (banned % 2^width)

theorem bit_of_clear {width banned i : Nat} (inside : i < width)
    (clear : banned.testBit i = false) : (available width banned).testBit i = true := by
  unfold available
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow,
    decide_eq_true inside, clear] <;> rfl

example (banned i : Nat) (inside : i < 90) (clear : banned.testBit i = false) :
    (available 90 banned).testBit i = true := bit_of_clear inside clear

#print axioms W382WidthMask.bit_of_clear
end W382WidthMask
