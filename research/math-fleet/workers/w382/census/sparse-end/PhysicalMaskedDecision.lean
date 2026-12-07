import PhysicalDecisionJoin
import AvailabilityCatalogue
import MaskCapacity20Complete

namespace Erdos142Interval90.PhysicalMaskedDecision
open FourTermInterval FourTermInterval.Extrema FourTermInterval.GroupedMask
open FourTermInterval.AvailabilityCatalogue Erdos142Interval90.PhysicalDecision

def availableWord (w off : Nat) := available 90 (off ||| forbidden w 29)

private theorem survives {n banned i : Nat} (inside : i < n) (clear : banned.testBit i = false) :
    (available n banned).testBit i = true := by
  simp [available,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_mod_two_pow,inside,clear]

theorem available_on {s : Nat → Bool} (free : Free s 90) {w off : Nat}
    (known : Known s w) (absent : ∀ i, off.testBit i = true → s i = false)
    {i : Nat} (inside : i < 90) (on : s i = true) : (availableWord w off).testBit i = true := by
  have clear : off.testBit i = false := Bool.eq_false_iff.mpr
    (fun b => Bool.noConfusion (on.symm.trans (absent i b)))
  apply survives inside
  simp only [Nat.testBit_or,clear,forbidden_clear free known inside on 29,Bool.or_self]

def check (target w off : Nat) : Certificate → Bool
  | .leaf parts => decide (parts.sum = 45) && parts.all (fun n => decide (n ≤ 20)) &&
      decide (cost FourTermInterval.MaskCapacity.Table20.cap (availableWord w off) 45 parts ≤ target)
  | .split j no yes => decide (j < 90) && check target w (off ||| 2^j) no &&
      check target (w ||| 2^j) off yes

theorem sound {s : Nat → Bool} (free : Free s 90) (cert : Certificate) (target w off : Nat)
    (known : Known s w) (absent : ∀ i, off.testBit i = true → s i = false)
    (ok : check target w off cert = true) : count s 45 45 ≤ target := by
  induction cert generalizing w off with
  | leaf parts =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    have small (n : Nat) (mem : n ∈ parts) : n ≤ 20 :=
      of_decide_eq_true (List.all_eq_true.mp ok.1.2 n mem)
    have bound := partition_upper (word := availableWord w off)
      FourTermInterval.MaskCapacity.Table20.upper free parts 45 small (by omega)
      (fun i _ hi on => available_on free known absent (by omega) on)
    rw [ok.1.1] at bound
    exact Nat.le_trans bound ok.2
  | split j no yes ih0 ih1 =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    cases h : s j with
    | false =>
      apply ih0 w (off ||| 2^j) known _ ok.1.2
      intro i present
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at present
      rcases present with old | e
      · exact absent i old
      · subst i; exact h
    | true =>
      apply ih1 (w ||| 2^j) off _ absent ok.2
      intro i present
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at present
      rcases present with old | e
      · exact known i old
      · subst i; exact ⟨ok.1.1,h⟩

theorem split_checked {target w off j : Nat} {no yes : Certificate} (inside : j < 90)
    (left : check target w (off ||| 2^j) no = true)
    (right : check target (w ||| 2^j) off yes = true) :
    check target w off (.split j no yes) = true := by
  simp only [check,inside,decide_true,left,right,Bool.and_self]

#print axioms sound
end Erdos142Interval90.PhysicalMaskedDecision
