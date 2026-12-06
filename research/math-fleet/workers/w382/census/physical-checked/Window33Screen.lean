import Dense33Complete
import PhysicalDecisionJoin

namespace Erdos142Interval90.Window33
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.PhysicalDecision Erdos142Interval90.PhysicalDecision.Checked

/-- An implication about physical boards matching the selected and omitted sites. -/
def Screen (w off : Nat) : Prop := ∀ {s : Nat → Bool}, Free s 90 → Known s w →
  (∀ i, off.testBit i = true → s i = false) → count s 0 45 = 21 → count s 45 45 ≤ 19

theorem reject (w off : Nat)
    (short : count (fun i => !(off ||| forbidden w 14).testBit i) 0 45 < 21) : Screen w off := by
  intro s free known omitted size
  have restricted := count_mono (s:=s) (t:=fun i => !(off ||| forbidden w 14).testBit i) 0 45 (by
    intro i lo hi selected
    have clear : off.testBit i = false :=
      Bool.eq_false_iff.mpr (fun b => Bool.noConfusion (selected.symm.trans (omitted i b)))
    simp only [Nat.testBit_or,clear,forbidden_clear free known (by omega : i < 90) selected 14,
      Bool.or_self,Bool.not_false])
  omega

theorem finished {w : Nat} (off : Nat) (tree : Certificate)
    (ok : tree.check intervalCaps 19 w 0 = true) : Screen w off := by
  intro s free known _ _
  exact tree.sound free validCaps 19 w 0 known (by simp) ok

theorem branch {w off j : Nat} (fits : j < 45)
    (left : Screen w (off ||| 2^j)) (right : Screen (w ||| 2^j) off) : Screen w off := by
  intro s free known omitted size
  cases h : s j with
  | false =>
    apply left free known _ size
    intro i selected
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at selected
    rcases selected with e | e
    · exact omitted i e
    · subst i; exact h
  | true =>
    apply right free _ omitted size
    intro i selected
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at selected
    rcases selected with e | e
    · exact known i e
    · subst i; exact ⟨by omega,h⟩

def OnWindow (a v : Nat) := v <<< a
def OffWindow (a v : Nat) := ((2^33-1) ^^^ v) <<< a

theorem placed {s : Nat → Bool} {a v : Nat} (fits : a+33 ≤ 45)
    (actual : mask (fun j => s (a+j)) 0 33 = v) :
    Known s (OnWindow a v) ∧ (∀ i, (OffWindow a v).testBit i = true → s i = false) := by
  have small : v < 2^33 := actual ▸ TruthColumns.mask_bounded (fun j => s (a+j)) 0 33
  have bit (j : Nat) (within : j < 33) : v.testBit j = s (a+j) := by
    simpa only [actual,Nat.zero_add] using mask_testBit (fun j => s (a+j)) 0 33 j within
  have beyond (j : Nat) (late : ¬ j < 33) : v.testBit j = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
  constructor
  · intro i present
    simp only [OnWindow,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at present
    have within : i-a < 33 := by
      apply Classical.byContradiction
      intro late
      exact Bool.noConfusion (present.2.symm.trans (beyond _ late))
    have eq : a+(i-a)=i := by omega
    rw [bit _ within,eq] at present
    exact ⟨by omega,present.2⟩
  · intro i absent
    simp only [OffWindow,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at absent
    have within : i-a < 33 := by
      apply Classical.byContradiction
      intro late
      have bad := absent.2
      simp only [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,late,decide_false,beyond _ late,
        Bool.xor_false] at bad
      exact Bool.noConfusion bad
    have eq : a+(i-a)=i := by omega
    have h := absent.2
    simp only [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,within,decide_true,
      bit _ within,eq] at h
    cases on : s i with
    | false => rfl
    | true => simp [on] at h

def Recognised (a : Nat) := ∀ v ∈ Dense33.targets, Screen (OnWindow a v) (OffWindow a v)

theorem apply_window {s : Nat → Bool} {a : Nat} (fits : a+33 ≤ 45) (recognised : Recognised a)
    (free : Free s 90) (size : count s 0 45 = 21) (dense : 19 ≤ count s a 33) :
    count s 0 90 ≤ 40 := by
  have inner : Free (fun j => s (a+j)) 33 := free_translate free (by omega)
  have numerous : 19 ≤ count (fun j => s (a+j)) 0 33 := by
    simpa only [count_translate,Nat.add_zero] using dense
  have member := Dense33.classified inner numerous
  have prescribed := placed (s:=s) fits (rfl : mask (fun j => s (a+j)) 0 33 = _)
  have right := recognised _ member free prescribed.1 prescribed.2 size
  have whole : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
  omega

#print axioms apply_window
end Erdos142Interval90.Window33
