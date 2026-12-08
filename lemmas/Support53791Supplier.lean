import Init

namespace Erdos1052.Support53791

def Has (mask index : Nat) : Prop := mask.testBit index = true

def Sub (a b : Nat) : Prop := a &&& b = a

structure RuleSound (actual initial requiredBan : Nat) (need ban down : Nat → Nat) : Prop where
  initialOn : Sub initial actual
  initialOff : actual &&& requiredBan = 0
  yesNeed : ∀ i, Has actual i → Sub (need i) actual
  yesBan : ∀ i, Has actual i → actual &&& ban i = 0
  noDown : ∀ i, ¬ Has actual i → actual &&& down i = 0

theorem sub_apply {a b i : Nat} (hab : Sub a b) (ha : Has a i) : Has b i := by
  unfold Sub at hab
  unfold Has at *
  have h := congrArg (fun n : Nat => n.testBit i) hab
  simpa [Nat.testBit_and, ha] using h

theorem sub_iff {a b : Nat} : Sub a b ↔ ∀ i, Has a i → Has b i := by
  constructor
  · intro h i hi
    exact sub_apply h hi
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases ha : a.testBit i with
    | false => rfl
    | true => simpa only [Bool.true_and, Has] using h i ha

end Erdos1052.Support53791
