import Init.Data.Nat.Bitwise.Lemmas
import Lean.Elab.Tactic.Omega

namespace W382SuffixWindows

/-- Exactly the `width` consecutive indices starting at `start`. -/
def window (start width : Nat) : Nat := (2^width - 1) <<< start

theorem member_window {start width i : Nat} (lo : start ≤ i) (hi : i < start + width) :
    (window start width).testBit i = true := by
  simp only [window, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> omega

/-- Remove all indices beyond the last physical suffix in a partial window. -/
def clippedWindow (length start width : Nat) : Nat :=
  window start width &&& (2^length - 1)

theorem member_clipped {length start width i : Nat} (inside : i < length)
    (lo : start ≤ i) (hi : i < start + width) :
    (clippedWindow length start width).testBit i = true := by
  rw [clippedWindow, Nat.testBit_and, member_window lo hi,
    Nat.testBit_two_pow_sub_one, decide_eq_true inside] <;> rfl

/-- Each actual suffix receives a mask with an independently checked certificate.
The checker is arbitrary. No algebraic property of the original search is assumed. -/
theorem checked_mask_for_index {length width : Nat} (positive : 0 < width)
    (check : Nat → Bool)
    (blocks : ∀ page : Nat, width * page < length →
      check (clippedWindow length (width * page) width) = true)
    {i : Nat} (inside : i < length) :
    ∃ live : Nat, live.testBit i = true ∧ check live = true := by
  have split := Nat.mod_add_div i width
  have small := Nat.mod_lt i positive
  have lower : width * (i / width) ≤ i := by omega
  have upper : i < width * (i / width) + width := by omega
  refine ⟨clippedWindow length (width * (i / width)) width, member_clipped inside lower upper, ?_⟩
  exact blocks (i / width) (Nat.lt_of_le_of_lt lower inside)

/-- Lift checked clipped windows through the soundness theorem for one actual suffix. -/
theorem from_chunks {P : Prop} {length width i : Nat} (inside : i < length)
    (positive : 0 < width) (check : Nat → Bool)
    (sound : ∀ live, live.testBit i = true → check live = true → P)
    (blocks : ∀ page, width * page < length →
      check (clippedWindow length (width * page) width) = true) : P := by
  obtain ⟨live, member, checked⟩ := checked_mask_for_index positive check blocks inside
  exact sound live member checked

/-- All listed width-23 rank-fourteen representatives pass the physical four-term
progression test. Exhaustiveness is recorded separately in the finite enumeration. -/
def rankFourteenWitnesses : List Nat := [6003255, 6003259, 7033703, 7220461, 7452855, 7461431, 7562603, 7576119, 7744743, 7744749, 7744967, 7769799]

def testBoard (word : Nat) : Bool :=
  decide (word < 2^23) && ((List.range 23).filter word.testBit).length == 14 &&
    (List.range' 1 7).all (fun d =>
      (word &&& (word >>> d) &&& (word >>> (2*d)) &&& (word >>> (3*d))) == 0)

theorem witnesses_valid : rankFourteenWitnesses.all testBoard = true := by decide +kernel

#print axioms W382SuffixWindows.from_chunks
#print axioms W382SuffixWindows.witnesses_valid
end W382SuffixWindows
