import EndpointProgram
import TargetPruning

/-! Positive neighbors enumerated from row bits, with an optional search for a path of length fifteen. -/
namespace W402.GrowthProgram

open W402.EndpointMasks

def setLabels : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, mask =>
    if mask = 0 then []
    else if mask.testBit mask.log2 = true then
      mask.log2 :: setLabels fuel (eraseTarget mask mask.log2)
    else []

theorem setLabels_sound (fuel mask vertex : Nat) (member : vertex ∈ setLabels fuel mask) :
    mask.testBit vertex = true := by
  induction fuel generalizing mask with
  | zero => simp [setLabels] at member
  | succ fuel ih =>
    by_cases empty : mask = 0
    · simp [setLabels, empty] at member
    · by_cases present : mask.testBit mask.log2 = true
      · simp only [setLabels, if_neg empty, if_pos present, List.mem_cons] at member
        rcases member with first | tail
        · simpa only [first] using present
        · exact eraseTarget_keeps mask mask.log2 vertex (ih _ tail)
      · simp [setLabels, empty, present] at member

def sparseRow (board : Board) (source : Nat) : List Nat :=
  if source < board.size then
    (setLabels board.size ((board.bits >>> (22*source)) &&& (2^board.size - 1))).reverse
  else []

theorem sparseRow_sound {board : Board} {source target : Nat}
    (member : target ∈ sparseRow board source) :
    source < board.size ∧ target < board.size ∧ adjacent board source target = true := by
  by_cases inside : source < board.size
  · have original : target ∈ setLabels board.size
        ((board.bits >>> (22*source)) &&& (2^board.size - 1)) := by
      simpa only [sparseRow, if_pos inside, List.mem_reverse] using member
    have bit := setLabels_sound _ _ _ original
    rw [Nat.testBit_and] at bit
    have pair := Bool.and_eq_true_iff.mp bit
    have bound : target < board.size := by
      simpa only [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] using pair.2
    exact ⟨inside, bound, by simpa only [adjacent, Nat.testBit_shiftRight] using pair.1⟩
  · simp [sparseRow, inside] at member

def pruneSelected (long : Bool) (neighbors : Nat → List Nat) (start targets : Nat) : Nat :=
  let used := 2^start
  let middle := prune neighbors 7 start used (prune neighbors 3 start used targets)
  if long then prune neighbors 15 start used middle else middle

theorem pruneSelected_of_full (long : Bool) (neighbors : Nat → List Nat)
    (start targets last : Nat) (kept : (pruneCycles neighbors start targets).testBit last = true) :
    (pruneSelected long neighbors start targets).testBit last = true := by
  cases long with
  | true => exact kept
  | false => exact prune_keeps neighbors 15 start (2^start) _ last kept

end W402.GrowthProgram

#print axioms W402.GrowthProgram.setLabels_sound
#print axioms W402.GrowthProgram.sparseRow_sound
#print axioms W402.GrowthProgram.pruneSelected_of_full
