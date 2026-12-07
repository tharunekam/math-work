import Window33Screen
namespace Erdos142Interval90.SparsePair
open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.PhysicalDecision
open Erdos142Interval90.Window33
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def Cases (w off : Nat) : Prop := ∀ {s : Nat → Bool}, Free s 90 → Known s w →
  (∀ i, off.testBit i = true → s i = false) → count s 0 45 = 21 →
  Known s 30169697579521 ∨ Known s 32677034834176

theorem reject (w off : Nat)
    (short : count (fun i => !(off ||| forbidden w 14).testBit i) 0 45 < 21) : Cases w off := by
  intro s free known omitted size
  have restricted := count_mono (s:=s) (t:=fun i => !(off ||| forbidden w 14).testBit i) 0 45 (by
    intro i lo hi selected
    have clear : off.testBit i = false :=
      Bool.eq_false_iff.mpr (fun b => Bool.noConfusion (selected.symm.trans (omitted i b)))
    simp only [Nat.testBit_or,clear,forbidden_clear free known (by omega : i < 90) selected 14,
      Bool.or_self,Bool.not_false])
  exfalso
  omega


theorem branch {w off j : Nat} (fits : j < 45)
    (left : Cases w (off ||| 2^j)) (right : Cases (w ||| 2^j) off) : Cases w off := by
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


private theorem seed0 : Cases (OnWindow 12 7350354871) (OffWindow 12 7350354871) :=
  (SparsePair.reject 30107053551616 5077318533120 (by decide +kernel))
private theorem seed1 : Cases (OnWindow 12 7365648823) (OffWindow 12 7365648823) :=
  (SparsePair.branch (j := 0) (by decide) (SparsePair.reject 30169697579008 5014674505729 (by decide +kernel)) (SparsePair.branch (j := 9) (by decide) (SparsePair.reject 30169697579009 5014674506240 (by decide +kernel)) (fun _ h _ _ => Or.inl h)))
private theorem seed2 : Cases (OnWindow 12 7969628599) (OffWindow 12 7969628599) :=
  (SparsePair.reject 32643598741504 2540773343232 (by decide +kernel))
private theorem seed3 : Cases (OnWindow 12 7970144695) (OffWindow 12 7970144695) :=
  (SparsePair.reject 32645712670720 2538659414016 (by decide +kernel))
private theorem seed4 : Cases (OnWindow 12 7970144731) (OffWindow 12 7970144731) :=
  (SparsePair.reject 32645712818176 2538659266560 (by decide +kernel))
private theorem seed5 : Cases (OnWindow 12 7977791707) (OffWindow 12 7977791707) :=
  (SparsePair.branch (j := 8) (by decide) (SparsePair.reject 32677034831872 2507337253120 (by decide +kernel)) (SparsePair.branch (j := 11) (by decide) (SparsePair.reject 32677034832128 2507337254912 (by decide +kernel)) (fun _ h _ _ => Or.inr h)))

theorem classified {s : Nat → Bool} (free : Free s 90) (size : count s 0 45 = 21)
    (sparse : count s 0 12 ≤ 2) : Known s 30169697579521 ∨ Known s 32677034834176 := by
  let t := fun j => s (12+j)
  have inner : Free t 33 := free_translate free (by decide)
  have cut : count s 0 45 = count s 0 12 + count s 12 33 := count_append s 0 12 33
  have numerous : 19 ≤ count t 0 33 := by
    simpa only [t,count_translate,Nat.add_zero] using (show 19 ≤ count s 12 33 by omega)
  have member := Dense33.classified inner numerous
  have placed := Window33.placed (s:=s) (a:=12) (by decide) (rfl : mask t 0 33 = _)
  have cases : Cases (OnWindow 12 (mask t 0 33)) (OffWindow 12 (mask t 0 33)) := by
    simp only [Dense33.targets,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with h | h | h | h | h | h
    · rw [h]; exact seed0
    · rw [h]; exact seed1
    · rw [h]; exact seed2
    · rw [h]; exact seed3
    · rw [h]; exact seed4
    · rw [h]; exact seed5
  exact cases free placed.1 placed.2 size
#print axioms classified
end Erdos142Interval90.SparsePair
