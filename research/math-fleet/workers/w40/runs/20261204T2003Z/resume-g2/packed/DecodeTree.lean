import PCheck
import NumeralTrees

namespace W40PackedBoard
open W40Numerals

/-- Decode a signed preorder split. A missing or truncated tree is rejected. -/
def readTree (src : Tape) : Nat → Cursor → Option (Tree × Cursor)
  | 0, _ => none
  | fuel + 1, pos => do
    let (tag, after) ← next src 0 pos
    if tag = 0 then return (.leaf, after)
    let (left, mid) ← readTree src fuel after
    let (right, last) ← readTree src fuel mid
    let k := tag/2-1
    return (if tag%2 = 0 then .split k left right else .split k right left, last)

def certificateCheck (src : Tape) (fuel : Nat) (cs : List (List Lit)) (rounds : Nat) : Bool :=
  match readTree src fuel {} with
  | none => false
  | some (t, _) => check t cs 1040 rounds

theorem certificateCheck_sound {src : Tape} {fuel rounds : Nat} {cs : List (List Lit)}
    (passed : certificateCheck src fuel cs rounds = true) (v : Nat → Bool)
    (hv : ∀ c ∈ cs, modelsClause v c) : False := by
  unfold certificateCheck at passed
  split at passed
  next => contradiction
  next t => exact check_sound _ _ _ _ passed v hv

end W40PackedBoard
