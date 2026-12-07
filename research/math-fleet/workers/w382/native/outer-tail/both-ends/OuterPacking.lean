import OuterTail14
import PhysicalMaskedDecision

namespace FourTermInterval.OuterTwenty.Contiguous
open Erdos142Interval90.PhysicalDecision (Known)
open Erdos142Interval90.PhysicalMaskedDecision (availableWord available_on)

abbrev Row := Nat × Nat

def sites (r : Row) : List Nat := [r.1,r.1+r.2,r.1+2*r.2,r.1+3*r.2]
def without (avail : Nat → Bool) (r : Row) (i : Nat) : Bool :=
  avail i && !(sites r).contains i
def holes (s avail : Nat → Bool) (i : Nat) : Bool := avail i && !(s i)

def validPack (on : Nat) (avail : Nat → Bool) : List Row → Bool
  | [] => true
  | r::rest =>
    decide (0 < r.2 ∧ r.1+3*r.2 < 90) &&
    (sites r).all (fun i => on.testBit i || avail i) &&
    validPack on (without avail r) rest

private theorem missing {s avail : Nat → Bool} {on : Nat} {r : Row}
    (free : Free s 90) (held : Known s on) (pos : 0 < r.2) (bound : r.1+3*r.2 < 90)
    (covered : (sites r).all (fun i => on.testBit i || avail i) = true) :
    ∃ j, j < 90 ∧ avail j = true ∧ s j = false ∧ j ∈ sites r := by
  by_contra no
  have yes (j : Nat) (inside : j < 90) (mem : j ∈ sites r) : s j = true := by
    cases off : s j with
    | true => rfl
    | false =>
      obtain h | h := Bool.or_eq_true.mp (List.all_eq_true.mp covered j mem)
      · exact False.elim (Bool.noConfusion (off.symm.trans (held j h).2))
      · exact False.elim (no ⟨j,inside,h,off,mem⟩)
  exact free r.1 r.2 pos bound (yes _ (by omega) (by simp [sites]))
    (yes _ (by omega) (by simp [sites])) (yes _ (by omega) (by simp [sites]))
    (yes _ bound (by simp [sites]))

theorem packing_sound {s : Nat → Bool} {on : Nat} (free : Free s 90) (held : Known s on)
    (rows : List Row) (avail : Nat → Bool) (ok : validPack on avail rows = true) :
    rows.length ≤ count (holes s avail) 0 90 := by
  induction rows generalizing avail with
  | nil => exact Nat.zero_le _
  | cons r rows ih =>
    simp only [validPack,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨pos,room⟩,covered⟩,rest⟩ := ok
    obtain ⟨j,inside,allowed,off,mem⟩ := missing free held pos room covered
    have inductiveBound := ih (without avail r) rest
    have sub (i : Nat) (_ : 0 ≤ i) (_ : i < 0+90)
        (h : holes s (without avail r) i = true) : holes s avail i = true := by
      obtain ⟨kept,empty⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp kept).1,empty⟩
    have le := count_sub 0 90 sub
    have strict : count (holes s (without avail r)) 0 90 < count (holes s avail) 0 90 := by
      by_contra! reverse
      have eq := same_masks 0 90 sub (Nat.le_antisymm le reverse)
      have bit := congrArg (fun w : Nat => w.testBit j) eq
      have erased : (sites r).contains j = true := List.contains_iff_mem.mpr mem
      have mismatch : false = true := by
        simpa only [Extrema.mask_testBit _ 0 90 j inside,Nat.zero_add,holes,without,erased,allowed,off] using bit
      exact Bool.noConfusion mismatch
    simp only [List.length_cons]
    omega

private theorem complement_count (s avail : Nat → Bool) (a n : Nat)
    (sub : ∀ i, a ≤ i → i < a+n → s i = true → avail i = true) :
    count s a n + count (holes s avail) a n = count avail a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have rest := ih (a+1) (fun i lo hi hit => sub i (by omega) (by omega) hit)
    have first := sub a (by omega) (by omega)
    cases x : s a <;> cases y : avail a <;> simp [count,holes,x,y] at first ⊢ <;> omega

theorem packed_bound {s : Nat → Bool} {on off : Nat} (free : Free s 90) (held : Known s on)
    (absent : ∀ i, off.testBit i = true → s i = false) (rows : List Row)
    (valid : validPack on (availableWord on off).testBit rows = true)
    (small : count (availableWord on off).testBit 0 90 ≤ 39 + rows.length) : count s 0 90 ≤ 39 := by
  have omitted := packing_sound free held rows _ valid
  have total := complement_count s (availableWord on off).testBit 0 90
    (fun i _ hi hit => available_on free held absent (by omega) hit)
  omega

#print axioms packing_sound
#print axioms packed_bound
end FourTermInterval.OuterTwenty.Contiguous
