import OuterPacking
import PackedFree

namespace FourTermInterval.OuterTwenty.Contiguous
open FourTermInterval.Extrema
open Erdos142Interval90.PhysicalDecision (Known count_mono)
open Erdos142Interval90.PhysicalMaskedDecision (availableWord available_on)

def leftEnd (s : Nat → Bool) : Nat := mask s 0 23
def rightEnd (s : Nat → Bool) : Nat := mask (fun i => s (67+i)) 0 23

theorem ends_in_catalogue {s : Nat → Bool} (free : Free s 90)
    (left : 14 ≤ count s 0 23) (right : 14 ≤ count s 67 23) :
    leftEnd s ∈ fourteen ∧ rightEnd s ∈ fourteen := by
  have lf : Free s 23 := fun i d pos room => free i d pos (by omega)
  have rf := free_translate free (by decide : 67+23 ≤ 90)
  have shift := count_translate s 67 0 23
  change count (fun i => s (67+i)) 0 23 = count s 67 23 at shift
  exact ⟨fourteen_covers lf left,fourteen_covers rf (by omega)⟩

theorem held_pair {s : Nat → Bool} {left right seed : Nat} (l : leftEnd s = left) (r : rightEnd s = right)
    (short : seed < 2^90) (mapping : ∀ j : Fin 90, seed.testBit j.val = true →
      (j.val < 23 ∧ left.testBit j.val = true) ∨
      (67 ≤ j.val ∧ right.testBit (j.val-67) = true)) : Known s seed := by
  intro i hit
  have inside : i < 90 := by
    apply Nat.lt_of_not_ge
    intro large
    exact Bool.noConfusion (hit.symm.trans (Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le short (Nat.pow_le_pow_right Nat.zero_lt_two large))))
  refine ⟨inside,?_⟩
  rcases mapping ⟨i,inside⟩ hit with ⟨lo,bit⟩ | ⟨hi,bit⟩
  · have h := mask_testBit s 0 23 i lo
    change (leftEnd s).testBit i = s (0+i) at h
    rw [l,Nat.zero_add] at h
    exact h.symm.trans bit
  · have h := mask_testBit (fun j => s (67+j)) 0 23 (i-67) (by omega)
    change (rightEnd s).testBit (i-67) = s (67+(0+(i-67))) at h
    rw [r,show 67+(0+(i-67))=i by omega] at h
    exact h.symm.trans bit

def Within (s : Nat → Bool) (w : Nat) : Prop :=
  ∀ i, i < 90 → s i = true → w.testBit i = true

def Result (s : Nat → Bool) (words : List Nat) : Prop :=
  count s 0 90 ≤ 39 ∨ ∃ w ∈ words, Within s w

inductive Tree
  | packed (rows : List Row)
  | enclosed (word : Nat)
  | split (i : Nat) (no yes : Tree)

def check (words : List Nat) (on off : Nat) : Tree → Bool
  | .packed rows => validPack on (availableWord on off).testBit rows &&
      decide (count (availableWord on off).testBit 0 90 ≤ 39 + rows.length)
  | .enclosed w => decide (w ∈ words ∧ w &&& availableWord on off = availableWord on off)
  | .split i no yes => decide (i < 90) && check words on (off ||| 2^i) no &&
      check words (on ||| 2^i) off yes

theorem sound (t : Tree) (words : List Nat) (on off : Nat)
    (checked : check words on off t = true) {s : Nat → Bool}
    (free : Free s 90) (held : Known s on) (absent : ∀ i, off.testBit i = true → s i = false) :
    Result s words := by
  induction t generalizing on off with
  | packed rows =>
    have cert := Bool.and_eq_true_iff.mp checked
    exact Or.inl (packed_bound free held absent rows cert.1 (of_decide_eq_true cert.2))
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

end FourTermInterval.OuterTwenty.Contiguous
