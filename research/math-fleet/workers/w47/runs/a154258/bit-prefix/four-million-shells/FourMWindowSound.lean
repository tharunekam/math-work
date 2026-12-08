module

public import MultiplicityMasks
public import FourMWindowBits
public import Init.Omega
public import Init.RCases
@[expose] public section
namespace A154258.Bits.Windows

abbrev fullMarks := A154258.Bits.Multiplicity.marks

theorem window_bit {P base width u i : Nat} (hi : i < width) :
    (windowBits P base width u).testBit i = (P <<< u).testBit (base+i) := by
  unfold windowBits
  split
  next h =>
    have lt : ¬ u ≤ base+i := by omega
    simp [Nat.testBit_shiftLeft, lt]
  next _ =>
    split
    next h =>
      have h' : u ≤ base+i := by omega
      simp only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and,
        Nat.testBit_shiftRight, Nat.testBit_shiftLeft, h']
      congr 1
      omega
    next h =>
      by_cases le : u-base ≤ i
      · have h' : u ≤ base+i := by omega
        have small : i-(u-base)<width := by omega
        simp only [Nat.testBit_mod_two_pow, hi, small, decide_true, Bool.true_and,
          Nat.testBit_shiftLeft, le, h']
        congr 1
        omega
      · have h' : ¬u ≤ base+i := by omega
        simp [Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,hi,le,h']

theorem window_cons (P base width u : Nat) (us : List Nat) :
    windowMarks P base width (u::us) =
      stepBits (windowBits P base width u) (windowMarks P base width us) := by
  simp [windowMarks, List.foldl_append]

theorem window_spec (P base width i : Nat) (hi : i<width) (us : List Nat) :
    (windowMarks P base width us).one.testBit i = (A154258.Bits.Multiplicity.marks P us).one.testBit (base+i) ∧
    (windowMarks P base width us).two.testBit i = (A154258.Bits.Multiplicity.marks P us).two.testBit (base+i) ∧
    (windowMarks P base width us).three.testBit i = (A154258.Bits.Multiplicity.marks P us).three.testBit (base+i) := by
  induction us with
  | nil => simp [windowMarks, Multiplicity.marks, Nat.zero_testBit]
  | cons u us ih =>
    simp only [window_cons, Multiplicity.marks, stepBits, Nat.testBit_or, Nat.testBit_and,
      window_bit hi, ih.1, ih.2.1, ih.2.2, and_self]

theorem global_of_window {P base width n : Nat} {us : List Nat}
    (good : (windowMarks P base width us).three = 2^width-1)
    (lo : base ≤ n) (hi : n<base+width) : (A154258.Bits.Multiplicity.marks P us).three.testBit n = true := by
  have inside : n-base<width := by omega
  have same := (window_spec P base width (n-base) inside us).2.2
  rw [good,Nat.testBit_two_pow_sub_one] at same
  simpa [inside,show base+(n-base)=n by omega] using same.symm

theorem global_mask {P bound start : Nat} {us : List Nat}
    (good : ∀ n, start≤n → n≤bound → (A154258.Bits.Multiplicity.marks P us).three.testBit n = true) :
    (((A154258.Bits.Multiplicity.marks P us).three ||| (2^start-1)) &&& (2^(bound+1)-1)) = 2^(bound+1)-1 := by
  apply Nat.eq_of_testBit_eq
  intro n
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow_sub_one]
  by_cases lower : n<start
  · simp [lower]
  · by_cases upper : n<bound+1
    · simp [lower,upper,good n (by omega) (by omega)]
    · simp [upper]

end A154258.Bits.Windows

#print axioms A154258.Bits.Windows.window_bit
#print axioms A154258.Bits.Windows.window_spec
#print axioms A154258.Bits.Windows.global_of_window
#print axioms A154258.Bits.Windows.global_mask
