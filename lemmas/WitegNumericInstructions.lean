import WitegDyadicSingle
import WitegRejectedCover

namespace WitegNumericInstructions
open WitegForest WitegRejectedCover

def expand (word : Nat) : Nat :=
  let read := Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ next value =>
      if value = 0 then 0
      else if value.testBit 0 then 8 + 9 * next (value >>> 1)
      else (if value.testBit 1 then 1 else 0) + 9 * next (value >>> 2))
  read (word.log2+1) word

def test (mode : Mode) (w cell : Nat) : Bool :=
  WitegDyadicSingle.run WitegSingleExceptions.filter w 53 mode
    (2^(cell % 128)) (expand (cell >>> 7))

theorem single (mode : Mode) (w cell : Nat) (h : test mode w cell = true) :
    (searchMode w 53 mode).unresolved = 0 :=
  WitegDyadicSingle.guarded_sound _ _ _ _ _ h

def verify (mode : Mode) : List Nat → List Nat → Bool
  | [], [] => true
  | w :: ws, c :: cs => test mode w c && verify mode ws cs
  | _, _ => false

theorem rows (m : Mode) (ws cs : List Nat) (h : verify m ws cs = true) : RowProofs m ws := by
  induction ws generalizing cs with
  | nil => trivial
  | cons w ws ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      simp only [verify,Bool.and_eq_true] at h
      exact ⟨single m w c h.1, ih cs h.2⟩

#print axioms rows
end WitegNumericInstructions
