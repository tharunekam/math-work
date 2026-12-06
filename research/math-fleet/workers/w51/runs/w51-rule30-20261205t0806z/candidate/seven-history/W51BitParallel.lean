import Init

/-! Bit planes enumerate every assignment of finitely many Boolean inputs.
The recursive construction doubles the packed truth table at each new
input. All operations use ordinary natural-number bitwise primitives. -/

namespace W51.BitParallel

def mask (width : Nat) : Nat := 2^(2^width)-1

def inputPlane : Nat → Nat → Nat
  | 0,_ => 0
  | width+1,bit => if bit=width then mask width <<< (2^width) else
      let previous := inputPlane width bit
      previous ||| (previous <<< (2^width))

theorem variable_bound (width bit : Nat) : inputPlane width bit<2^(2^width) := by
  induction width with
  | zero => change 0<2; decide
  | succ width ih =>
    apply Nat.lt_pow_two_of_testBit
    intro index outside
    have far : 2^width*2≤index := by
      simpa only [Nat.pow_succ] using outside
    rw [inputPlane]
    split
    · rw [Nat.testBit_shiftLeft,mask,Nat.testBit_two_pow_sub_one,
        decide_eq_false (show ¬index-2^width<2^width by omega),Bool.and_false]
    · have first : (inputPlane width bit).testBit index=false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
      have second : (inputPlane width bit).testBit (index-2^width)=false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
      rw [Nat.testBit_or,Nat.testBit_shiftLeft,first,second,Bool.and_false,Bool.false_or]

/-- Position index simultaneously carries the corresponding bit of
every Boolean input word below two to the given width. -/
theorem variable_value (width bit index : Nat) (inside : index<2^width) :
    (inputPlane width bit).testBit index=index.testBit bit := by
  induction width generalizing index with
  | zero =>
    have zero : index=0 := by change index<1 at inside; omega
    subst index
    simp only [inputPlane,Nat.zero_testBit]
  | succ width ih =>
    have upper : index<2^width*2 := by
      simpa only [Nat.pow_succ] using inside
    rw [inputPlane]
    split
    · rename_i equal
      subst bit
      by_cases early : index<2^width
      · rw [Nat.testBit_shiftLeft,decide_eq_false (show ¬2^width≤index by omega),
          Bool.false_and,Nat.testBit_lt_two_pow early]
      · have source : index.testBit width=true :=
          Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) inside
        rw [Nat.testBit_shiftLeft,mask,Nat.testBit_two_pow_sub_one,
          decide_eq_true (show 2^width≤index by omega),
          decide_eq_true (show index-2^width<2^width by omega),source] <;> rfl
    · rename_i different
      rw [Nat.testBit_or,Nat.testBit_shiftLeft]
      by_cases early : index<2^width
      · rw [decide_eq_false (show ¬2^width≤index by omega),Bool.false_and,
          Bool.or_false,ih index early]
      · have first : (inputPlane width bit).testBit index=false :=
          Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le (variable_bound width bit)
              (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
        rw [first,decide_eq_true (show 2^width≤index by omega),Bool.true_and,
          Bool.false_or,ih (index-2^width) (by omega)]
        by_cases low : bit<width
        · have same := Nat.testBit_two_pow_add_gt low (index-2^width)
          rw [show 2^width+(index-2^width)=index by omega] at same
          exact same.symm
        · have bound : index<2^bit :=
            Nat.lt_of_lt_of_le inside (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
          rw [Nat.testBit_lt_two_pow (show index-2^width<2^bit by omega),
            Nat.testBit_lt_two_pow bound]

def select (condition yes no : Nat) : Nat := no ^^^ (condition &&& (yes ^^^ no))

theorem select_value (condition yes no index : Nat) :
    (select condition yes no).testBit index=
      (if condition.testBit index then yes.testBit index else no.testBit index) := by
  simp only [select,Nat.testBit_xor,Nat.testBit_and]
  cases condition.testBit index <;> cases yes.testBit index <;> cases no.testBit index <;> rfl

theorem mask_value (width index : Nat) (inside : index<2^width) :
    (mask width).testBit index=true := by
  rw [mask,Nat.testBit_two_pow_sub_one,decide_eq_true inside]

#print axioms mask
#print axioms inputPlane
#print axioms variable_bound
#print axioms variable_value
#print axioms select
#print axioms select_value
#print axioms mask_value
end W51.BitParallel
