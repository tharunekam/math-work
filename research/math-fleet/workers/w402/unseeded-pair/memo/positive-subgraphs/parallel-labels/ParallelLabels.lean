import PackedDegreeFlags
import ParallelDegrees

namespace W402.GrowthProgram.ParallelLabels
open W402.EndpointCapacity W402.EndpointMasks NeighborBundles

private theorem count_flags (bits offset width : Nat) :
    W402.ParallelDegrees.count bits offset width =
      flagCount (fun i => bits.testBit (offset+i)) width := by
  induction width with
  | zero => rfl
  | succ n ih => simp only [W402.ParallelDegrees.count, flagCount, ih]

def degree (board : Board) (packed v : Nat) : Nat :=
  if board.size ≤ 21 ∧ v < 21 then W402.ParallelDegrees.slot packed v
  else visibleDegree board.size (matrixRow board) v

theorem degree_eq (board : Board) (v : Nat) :
    degree board (W402.ParallelDegrees.counts board.bits board.size) v =
      visibleDegree board.size (matrixRow board) v := by
  unfold degree
  split
  next bounded =>
    rw [W402.ParallelDegrees.counts_slot _ _ bounded.1 _ bounded.2]
    simpa only [visibleDegree, matrixRow, Nat.testBit_shiftRight] using
      count_flags board.bits (22*v) board.size
  next => rfl

def labels (minimal : Bool) (board : Board) (pivot : Nat) : List Nat :=
  let packed := W402.ParallelDegrees.counts board.bits board.size
  let degrees := degree board packed
  let high := FastDegrees.flagsMask board.size (fun v =>
    decide (v < 2) || (minimal && decide (4 ≤ degrees v)))
  (List.range board.size).filter fun v =>
    decide (2 ≤ v ∧ v ≠ pivot) && !adjacent board pivot v &&
      !((decide (v < 2) && decide (2 ≤ degrees v)) ||
        (decide (3 ≤ degrees v) && decide ((matrixRow board v) &&& high ≠ 0)))

theorem labels_eq (minimal : Bool) (board : Board) (pivot : Nat) :
    labels minimal board pivot = initialLabels minimal board pivot := by
  simp only [labels, initialLabels, degree_eq, FastDegrees.intersects_flags, saturatedAt, highOrMarked]

def pruned (minimal : Bool) (board : Board) (pivot : Nat) (long : Bool) : List Nat :=
  let candidates := labels minimal board pivot
  let remaining := pruneRowCycles long (namedRowBits board) pivot
    (unionMasks (candidates.map fun target => 2^target))
  candidates.filter fun target => remaining.testBit target

theorem pruned_eq (minimal : Bool) (board : Board) (pivot : Nat) (long : Bool) :
    pruned minimal board pivot long = prunedLabels minimal board pivot long := by
  simp only [pruned, prunedLabels, initialMask, labels_eq]

def children (minimal : Bool) (board : Board) (pivot : Nat) (long : Bool) : List Board :=
  let classes := W402.RowClasses.groups board (pruned minimal board pivot long)
  let choices := bundles classes (21-board.size) (required pivot-count (adjacent board pivot) board.size)
  (choices.filter fun pair => guardNamed long board pivot [] pair.1).map fun pair =>
    addFresh (addNamed board pivot pair.1) pivot pair.2

theorem children_eq (minimal : Bool) (board : Board) (pivot : Nat) (long : Bool) :
    children minimal board pivot long = guardedChildren minimal board pivot long := by
  simp only [children, guardedChildren, pruned_eq]

end W402.GrowthProgram.ParallelLabels

#print axioms W402.GrowthProgram.ParallelLabels.degree_eq
#print axioms W402.GrowthProgram.ParallelLabels.labels_eq
#print axioms W402.GrowthProgram.ParallelLabels.pruned_eq
#print axioms W402.GrowthProgram.ParallelLabels.children_eq
