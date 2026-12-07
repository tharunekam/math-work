import M2Core

namespace E19MatchTwo
open E19Enum

def correctedMask (i : Nat) : Nat := if i < 165 then MaskTable.get i else pairMask i

theorem correctedMask_eq (i : Nat) : correctedMask i = pairMask i := by
  unfold correctedMask
  split
  next hi => exact MaskTable.get_eq i hi
  next => rfl

def fastOccupied (s : State) := s.foldl (fun m i => m ||| correctedMask i) 0

theorem fastOccupied_eq (s : State) : fastOccupied s = occupied s := by
  simp only [fastOccupied,occupied,correctedMask_eq]

def verifySlice (used : Nat) (next : Array State) (s : State)
    (start len : Nat) (tokens : List Nat) : Bool :=
  walk (fun t => used &&& MaskTable.get t == 0) (accept next s) (List.range' start len) tokens

theorem atSlice {used : Nat} {next : Array State} {s : State} {start len : Nat} {tokens : List Nat}
    (h : verifySlice used next s start len tokens = true) (mask : fastOccupied s = used)
    (t : Nat) (lo : start ≤ t) (hi : t < start+len) (ht : t < 165)
    (ok : allowed s t = true) : ∃ w, accept next s t w = true := by
  have eqmask : occupied s = used := (fastOccupied_eq s).symm.trans mask
  have paired : used &&& MaskTable.get t == 0 := by
    simpa only [MaskTable.get_eq t ht,allowed,ht,decide_true,Bool.true_and,eqmask] using ok
  exact walk_hit _ _ _ _ h t (List.mem_range'_1.mpr ⟨lo,hi⟩) paired

end E19MatchTwo
