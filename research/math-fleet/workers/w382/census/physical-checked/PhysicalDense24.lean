import PhysicalCatalogueBridge
import PhysicalEight

namespace Erdos142Interval90.PhysicalDecision.Checked
open FourTermInterval FourTermInterval.Extrema

/-- Every site still possible in the 45-point prefix after inserting the known 23 sites. -/
def permitted45 (w : Nat) := (2^45-1) ^^^ (forbidden w 14 % 2^45)

def first24 := 31804531573431
def second24 := 32608170874599

def recognises (w : Nat) : Bool :=
  decide (w < 2^45) && (let v := permitted45 w
    decide (count v.testBit 0 45 ≤ 23) || (v == first24 || v == second24))

theorem equal_mask {s t : Nat → Bool} (a n : Nat)
    (sub : ∀ i, a ≤ i → i < a+n → s i = true → t i = true)
    (size : count t a n ≤ count s a n) : mask s a n = mask t a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have tail (i : Nat) (lo : a+1 ≤ i) (hi : i < a+1+n) := sub i (by omega) (by omega)
    have bounded := count_mono (s:=s) (t:=t) (a+1) n tail
    have head := sub a (by omega) (by omega)
    cases hs : s a <;> cases ht : t a <;> simp [count,hs,ht] at size <;>
      simp [mask,hs,ht]
    · rw [ih (a+1) tail (by omega)]
    · omega
    · have := head hs; simp [ht] at this
    · rw [ih (a+1) tail (by omega)]

theorem mask_bits {v : Nat} (small : v < 2^45) : mask v.testBit 0 45 = v := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases inside : j < 45
  · rw [mask_testBit _ _ _ _ inside,Nat.zero_add]
  · have le := Nat.pow_le_pow_right Nat.zero_lt_two (show 45 ≤ j by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
        (Erdos142Interval90.TruthColumns.mask_bounded v.testBit 0 45) le),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small le)]

theorem from_seed {s : Nat → Bool} {w : Nat} (free : Free s 90)
    (high : 24 ≤ count s 0 45) (seed : ∀ i < 45, w.testBit i = true → s i = true)
    (check : recognises w = true) : mask s 0 45 = first24 ∨ mask s 0 45 = second24 := by
  simp only [recognises,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at check
  have ext : Known s w := by
    intro i bit
    by_cases inside : i < 45
    · exact ⟨by omega,seed i inside bit⟩
    · have off := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le check.1
        (Nat.pow_le_pow_right Nat.zero_lt_two (show 45 ≤ i by omega)))
      exact False.elim (Bool.noConfusion (bit.symm.trans off))
  have sub (i : Nat) (_lo : 0 ≤ i) (room : i < 0+45) (on : s i = true) :
      (permitted45 w).testBit i = true := by
    have ok : i < 45 := by omega
    have clear := forbidden_clear free ext (by omega : i < 90) on 14
    simp only [permitted45,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_mod_two_pow,ok,decide_true,clear]
    rfl
  have bounded := count_mono (a:=0) (n:=45) sub
  rcases check.2 with short | one | two
  · omega
  · left
    rw [one] at sub
    have full : count first24.testBit 0 45 = 24 := by decide +kernel
    exact (equal_mask 0 45 sub (by omega)).trans (mask_bits (by decide))
  · right
    rw [two] at sub
    have full : count second24.testBit 0 45 = 24 := by decide +kernel
    exact (equal_mask 0 45 sub (by omega)).trans (mask_bits (by decide))

theorem from_catalogue {words : List Nat} (covered : CatalogueCovered words)
    (checked : words.all recognises = true) {s : Nat → Bool} (free : Free s 90)
    (high : 24 ≤ count s 0 45) : mask s 0 45 = first24 ∨ mask s 0 45 = second24 := by
  have half : Free s 45 := by intro a d pos within; exact free a d pos (by omega)
  obtain ⟨w,member,seed⟩ := covered s half (by omega)
  exact from_seed free high seed (List.all_eq_true.mp checked w member)

theorem dense24_right {words : List Nat} (covered : CatalogueCovered words)
    (checked : words.all recognises = true) {s : Nat → Bool} (free : Free s 90)
    (high : 24 ≤ count s 0 45) : count s 45 45 ≤ 16 := by
  rcases from_catalogue covered checked free high with h | h
  · exact PhysicalCaps.bound31804531573431 free h
  · exact PhysicalCaps.bound32608170874599 free h

#print axioms dense24_right
end Erdos142Interval90.PhysicalDecision.Checked
