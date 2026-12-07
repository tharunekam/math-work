import InitialEven14
import PhysicalMaskedDecision

namespace Erdos142Interval90.Bilateral
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.FourteenPrefixes
open Erdos142Interval90.PhysicalDecision (Known count_mono)
open Erdos142Interval90.PhysicalMaskedDecision (availableWord available_on)

def reflect (s : Nat → Bool) (i : Nat) : Bool := s (89-i)

theorem reflected_free {s : Nat → Bool} (free : Free s 90) : Free (reflect s) 90 := by
  intro i d pos fits a b c e
  change s (89-i) = true at a
  change s (89-(i+d)) = true at b
  change s (89-(i+2*d)) = true at c
  change s (89-(i+3*d)) = true at e
  apply free (89-(i+3*d)) d pos (by omega) e
  · rwa [show 89-(i+3*d)+d=89-(i+2*d) by omega]
  · rwa [show 89-(i+3*d)+2*d=89-(i+d) by omega]
  · rwa [show 89-(i+3*d)+3*d=89-i by omega]

def Within (s : Nat → Bool) (w : Nat) : Prop :=
  ∀ i, i < 90 → s i = true → w.testBit i = true

def Result (s : Nat → Bool) (words : List Nat) : Prop :=
  count s 0 90 ≤ 37 ∨ ∃ w ∈ words, Within s w

inductive Tree
  | thin
  | enclosed (word : Nat)
  | split (i : Nat) (no yes : Tree)

def check (words : List Nat) (on off : Nat) : Tree → Bool
  | .thin => decide (count (availableWord on off).testBit 0 90 ≤ 37)
  | .enclosed w => decide (w ∈ words ∧ w &&& availableWord on off = availableWord on off)
  | .split i no yes => decide (i < 90) && check words on (off ||| 2^i) no &&
      check words (on ||| 2^i) off yes

theorem sound (t : Tree) (words : List Nat) (on off : Nat)
    (checked : check words on off t = true) {s : Nat → Bool}
    (free : Free s 90) (held : Known s on) (absent : ∀ i, off.testBit i = true → s i = false) :
    Result s words := by
  induction t generalizing on off with
  | thin =>
    apply Or.inl
    apply Nat.le_trans (count_mono (s := s) (t := (availableWord on off).testBit) 0 90 ?_) (of_decide_eq_true checked)
    intro i _ inside selected
    exact available_on free held absent (by omega) selected
  | enclosed w =>
    have both : w ∈ words ∧ w &&& availableWord on off = availableWord on off := of_decide_eq_true checked
    apply Or.inr
    refine ⟨w, both.1, ?_⟩
    intro i inside selected
    have bit := available_on free held absent inside selected
    have same := congrArg (fun v : Nat => v.testBit i) both.2
    simpa only [Nat.testBit_and, bit, Bool.and_true] using same
  | split j no yes hno hyes =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at checked
    cases pick : s j with
    | false =>
      apply hno on (off ||| 2^j) checked.1.2 held
      intro i hit
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hit
      rcases hit with h | h
      · exact absent i h
      · subst i
        exact pick
    | true =>
      apply hyes (on ||| 2^j) off checked.2 _ absent
      intro i hit
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hit
      rcases hit with h | h
      · exact held i h
      · subst i
        exact ⟨checked.1.1,pick⟩

theorem held_pair {s : Nat → Bool} {left right seed : Nat}
    (leftFront : prefix s = left) (rightFront : prefix (reflect s) = right)
    (short : seed < 2^90)
    (mapBits : ∀ j : Fin 90, seed.testBit j.val = true →
      (j.val < 45 ∧ j.val%2 = 0 ∧ left.testBit (j.val/2) = true) ∨
      (45 ≤ j.val ∧ (89-j.val)%2 = 0 ∧ right.testBit ((89-j.val)/2) = true)) :
    Known s seed := by
  intro i hit
  have inside : i < 90 := by
    apply Nat.lt_of_not_ge
    intro large
    exact Bool.noConfusion (hit.symm.trans (Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le short (Nat.pow_le_pow_right Nat.zero_lt_two large))))
  refine ⟨inside, ?_⟩
  rcases mapBits ⟨i,inside⟩ hit with ⟨lo,par,bit⟩ | ⟨hi,par,bit⟩
  · have cert := mask_testBit (evens s) 0 23 (i/2) (by omega)
    change (prefix s).testBit (i/2) = s (2*(0+i/2)) at cert
    rw [leftFront, show 2*(0+i/2) = i by omega] at cert
    exact cert.symm.trans bit
  · have cert := mask_testBit (evens (reflect s)) 0 23 ((89-i)/2) (by omega)
    change (prefix (reflect s)).testBit ((89-i)/2) = s (89-2*(0+(89-i)/2)) at cert
    rw [rightFront, show 89-2*(0+(89-i)/2) = i by omega] at cert
    exact cert.symm.trans bit

theorem eq_on_of_count {s t : Nat → Bool} (a n : Nat)
    (sub : ∀ i, a ≤ i → i < a+n → s i = true → t i = true)
    (size : count s a n = count t a n) :
    ∀ i, a ≤ i → i < a+n → s i = t i := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    have rest := fun i (lo : a+1 ≤ i) (hi : i < a+1+n) => sub i (by omega) (by omega)
    have mono := count_mono (s := s) (t := t) (a+1) n rest
    have same : s a = t a := by
      cases x : s a <;> cases y : t a
      · rfl
      · simp [count,x,y] at size
        omega
      · have := sub a (by omega) (by omega) x
        simp [y] at this
      · rfl
    have tail : count s (a+1) n = count t (a+1) n := by
      cases x : s a <;> simp [count,x,←same] at size <;> exact size
    intro i lo hi
    by_cases h : i = a
    · simpa only [h] using same
    · exact ih (a+1) rest tail i (by omega) (by omega)

end Erdos142Interval90.Bilateral
