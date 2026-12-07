import PhysicalMaskedDecision
import PackedFree

namespace Erdos142Interval90.WholeMask
open FourTermInterval FourTermInterval.Extrema FourTermInterval.GroupedMask
open Erdos142Interval90.PhysicalDecision Erdos142Interval90.PhysicalMaskedDecision

def Claim (target on off : Nat) : Prop := ∀ s : Nat → Bool, Free s 90 →
  Known s on → (∀ i, off.testBit i = true → s i = false) → count s 0 90 ≤ target

theorem fork {target on off j : Nat} (inside : j < 90)
    (no : Claim target on (off ||| 2^j)) (yes : Claim target (on ||| 2^j) off) :
    Claim target on off := by
  intro s free held absent
  cases pick : s j with
  | false =>
    apply no s free held
    intro i h
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
    rcases h with earlier | same
    · exact absent i earlier
    · subst i
      exact pick
  | true =>
    apply yes s free _ absent
    intro i h
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
    rcases h with earlier | same
    · exact held i earlier
    · subst i
      exact ⟨inside, pick⟩

def check (target on off : Nat) : Certificate → Bool
  | .leaf parts => decide (parts.sum = 90) && parts.all (fun n => decide (n ≤ 20)) &&
      decide (cost FourTermInterval.MaskCapacity.Table20.cap (availableWord on off) 0 parts ≤ target)
  | .split j no yes => decide (j < 90) &&
      check target on (off ||| 2^j) no && check target (on ||| 2^j) off yes

theorem checked (tree : Certificate) (target on off : Nat)
    (ok : check target on off tree = true) : Claim target on off := by
  induction tree generalizing on off with
  | leaf parts =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    have small (n : Nat) (hn : n ∈ parts) : n ≤ 20 :=
      of_decide_eq_true (List.all_eq_true.mp ok.1.2 n hn)
    intro s free held absent
    have bound := partition_upper (word := availableWord on off)
      FourTermInterval.MaskCapacity.Table20.upper free parts 0 small (by omega)
      (fun i _ hi present => available_on free held absent (by omega) present)
    rw [ok.1.1] at bound
    exact Nat.le_trans bound ok.2
  | split j no yes noIH yesIH =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact fork ok.1.1 (noIH _ _ ok.1.2) (yesIH _ _ ok.2)

end Erdos142Interval90.WholeMask
