import IncrementalTwelve
import Parity
import TruthSelections
import WholeRight
import GroupedMask

namespace Erdos142Interval90.ImplicitNineteen
open FourTermInterval FourTermInterval.Extrema FourTermInterval.GroupedMask
open Erdos142Interval90.PhysicalDecision (Known)
open Erdos142Interval90.ImplicitTwelve (Supports supported permitted pivot)
open Erdos142Interval90.IncrementalTwelve (History Valid insert ahead ahead_clear valid_insert fromWord fromWord_valid)
open Erdos142Interval90.WholeRight (Bank Safe)

/-- Mask of a physical residue class inside the selected part of the right half. -/
def residue (board b start n : Nat) : Nat := mask (part board.testBit b) start n

private theorem residue_upper {cap : Nat → Nat} (oracle : Oracle 23 cap)
    {s : Nat → Bool} {board b start n : Nat} (free : Free s 90) (support : Supports s board)
    (parity : b ≤ 1) (fits : start+n ≤ 45) (small : n ≤ 23) :
    count (part s b) start n ≤ cap (residue board b start n) := by
  let w := residue board b start n
  let t := fun j => part s b (start+j)
  have parent : Free (part s b) 45 := part_free free parity
  have legal : Free t n := by
    intro a d pos room p0 p1 p2 p3
    exact parent (start+a) d pos (by omega) p0
      (by simpa only [t,Nat.add_assoc] using p1)
      (by simpa only [t,Nat.add_assoc] using p2)
      (by simpa only [t,Nat.add_assoc] using p3)
  have available (i : Nat) (_ : 0 ≤ i) (hi : i < 0+n) (on : t i = true) : w.testBit i = true := by
    have bit := mask_testBit (part board.testBit b) start n i (by omega)
    exact bit.trans (support (2*(start+i)+b) (by omega) on)
  have bound := block_upper (start := 0) (length := n) (word := w)
      oracle legal (by omega) small available
  have size : w < 2^n := TruthColumns.mask_bounded _ _ _
  have eq : block w 0 n = w := by simp [block,Nat.mod_eq_of_lt size]
  rw [eq] at bound
  simpa only [t,count_translate,Nat.add_zero] using bound

def packs (cap : Nat → Nat) (board : Nat) : Bool :=
  (decide (cost cap board 45 [22,23] ≤ 19) ||
   decide (cost cap board 45 [23,22] ≤ 19)) ||
  decide (cap (residue board 1 22 23) + cap (residue board 0 23 22) ≤ 19)

private theorem pack_sound {cap : Nat → Nat} (oracle : Oracle 23 cap) {s : Nat → Bool} {board : Nat}
    (free : Free s 90) (support : Supports s board) (ok : packs cap board = true) :
    count s 45 45 ≤ 19 := by
  have linear (parts : List Nat) (sum : parts.sum = 45) (small : ∀ k ∈ parts, k ≤ 23) :
      count s 45 45 ≤ cost cap board 45 parts := by
    have h := partition_upper (word := board) oracle free parts 45 small (by omega)
      (fun i _ hi on => support i (by omega) on)
    simpa only [sum] using h
  rcases Bool.or_eq_true.mp ok with contiguous | parity
  · rcases Bool.or_eq_true.mp contiguous with a | b
    · exact Nat.le_trans (linear [22,23] (by decide) (by simp)) (of_decide_eq_true a)
    · exact Nat.le_trans (linear [23,22] (by decide) (by simp)) (of_decide_eq_true b)
  · have a := residue_upper (b:=1) (start:=22) (n:=23) oracle free support (by decide) (by decide) (by decide)
    have b := residue_upper (b:=0) (start:=23) (n:=22) oracle free support (by decide) (by decide) (by decide)
    have split : count s 46 44 = count (part s 0) 23 22 + count (part s 1) 23 22 := count_split s 23 22
    have odd : count (part s 1) 22 23 = (if s 45 then 1 else 0) + count (part s 1) 23 22 := rfl
    have front : count s 45 45 = (if s 45 then 1 else 0) + count s 46 44 := rfl
    have low := of_decide_eq_true parity
    omega

def check (cap : Nat → Nat) : Nat → Nat → Nat → History → Bool
  | 0, _, board, _ => packs cap board
  | fuel+1, on, board, h =>
    let j := pivot on board
    let next := on ||| 2^j
    let blocked := ahead h j
    packs cap board || (decide (j < 90) && check cap fuel on (board ^^^ 2^j) h &&
      check cap fuel next (board ^^^ (board &&& blocked)) (insert h j))

theorem checked {cap : Nat → Nat} (oracle : Oracle 23 cap) {s : Nat → Bool} (free : Free s 90) (fuel on board : Nat) (h : History)
    (held : Known s on) (support : Supports s board) (hist : Valid h s)
    (ok : check cap fuel on board h = true) : count s 45 45 ≤ 19 := by
  induction fuel generalizing on board h with
  | zero => exact pack_sound oracle free support ok
  | succ n ih =>
    let j := pivot on board
    change (packs cap board || (decide (j < 90) && check cap n on (board ^^^ 2^j) h &&
      check cap n (on ||| 2^j) (board ^^^ (board &&& ahead h j)) (insert h j))) = true at ok
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases ok with leaf | ⟨⟨inside,no⟩,yes⟩
    · exact pack_sound oracle free support leaf
    · cases chosen : s j with
      | false =>
        apply ih on (board ^^^ 2^j) h held _ hist no
        intro i hi hit
        have different : j ≠ i := by
          intro same
          subst i
          exact Bool.noConfusion (hit.symm.trans chosen)
        rw [Nat.testBit_xor,Nat.testBit_two_pow_of_ne different,support i hi hit] <;> decide
      | true =>
        have extended : Known s (on ||| 2^j) := by
          intro i hit
          simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hit
          rcases hit with old | same
          · exact held i old
          · subst i
            exact ⟨inside,chosen⟩
        apply ih _ _ (insert h j) extended _ (valid_insert hist inside chosen) yes
        intro i hi hit
        simp only [Nat.testBit_xor,Nat.testBit_and,support i hi hit,ahead_clear free hist inside chosen hi hit] <;> decide

def good (cap : Nat → Nat) (word : Nat) : Bool := check cap 45 word (permitted word) (fromWord word 45)

theorem good_sound {cap : Nat → Nat} (oracle : Oracle 23 cap) {s : Nat → Bool} {word : Nat} (free : Free s 90) (held : Known s word)
    (ok : good cap word = true) : count s 45 45 ≤ 19 :=
  checked oracle free 45 word (permitted word) (fromWord word 45) held
    (ImplicitTwelve.supported free held) (fromWord_valid held 45) ok

#print axioms good_sound
theorem bank_of_all {cap : Nat → Nat} (oracle : Oracle 23 cap) (words : List Nat)
    (checked_all : words.all (good cap) = true) : Bank words :=
  fun w mem s free held => good_sound oracle free held (List.all_eq_true.mp checked_all w mem)

#print axioms bank_of_all
end Erdos142Interval90.ImplicitNineteen
