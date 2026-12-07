import PackedDegrees
import EndpointInstantiation

/-! Exact degree and saturation tests for the named rows of a marked graph. -/
namespace W402.GrowthProgram.FastDegrees
open W402.EndpointMasks W402.EndpointCapacity

private theorem tally_flags (test : Nat → Bool) (width : Nat) :
    W402.PackedDegrees.tally test width = flagCount test width := by
  induction width with
  | zero => rfl
  | succ width ih =>
    cases h : test width <;> simp [W402.PackedDegrees.tally, flagCount, ih, h]

private theorem tally_named (test : Nat → Bool) (width : Nat) :
    W402.PackedDegrees.tally test width = count test width := by
  induction width with
  | zero => rfl
  | succ width ih =>
    cases h : test width <;> simp [W402.PackedDegrees.tally, count, ih, h]

def rowDegree (width : Nat) (rows : Nat → Nat) (v : Nat) : Nat :=
  W402.PackedDegrees.countBelow (rows v) width

theorem rowDegree_eq (width : Nat) (rows : Nat → Nat) (v : Nat) :
    rowDegree width rows v = visibleDegree width rows v := by
  rw [rowDegree, W402.PackedDegrees.countBelow_correct]
  exact tally_flags _ _

def boardDegree (board : Board) (v : Nat) : Nat :=
  rowDegree board.size (matrixRow board) v

theorem boardDegree_eq (board : Board) (v : Nat) :
    boardDegree board v = count (adjacent board v) board.size := by
  have same : (matrixRow board v).testBit = adjacent board v := by
    funext i
    exact Nat.testBit_shiftRight _
  rw [boardDegree, rowDegree, W402.PackedDegrees.countBelow_correct, same]
  exact tally_named _ _

def markedOrHigh (width : Nat) (rows : Nat → Nat) (minimal : Bool) (v : Nat) : Bool :=
  decide (v < 2) || (minimal && decide (4 ≤ rowDegree width rows v))

private theorem markedOrHigh_eq (width : Nat) (rows : Nat → Nat) (minimal : Bool) (v : Nat) :
    markedOrHigh width rows minimal v = highOrMarked width rows minimal v := by
  simp only [markedOrHigh, highOrMarked, rowDegree_eq]

def flagsMask (width : Nat) (test : Nat → Bool) : Nat :=
  unionMasks (((List.range width).filter test).map fun index => 2^index)

theorem flagsMask_member (width : Nat) (test : Nat → Bool) (index : Nat) :
    (flagsMask width test).testBit index = true ↔ index < width ∧ test index = true := by
  rw [flagsMask, member_unionMasks]
  constructor
  · rintro ⟨mask, member, hit⟩
    obtain ⟨i, chosen, rfl⟩ := List.mem_map.mp member
    rw [Nat.testBit_two_pow] at hit
    have equal := of_decide_eq_true hit
    subst index
    obtain ⟨bound, property⟩ := List.mem_filter.mp chosen
    exact ⟨List.mem_range.mp bound, property⟩
  · intro selected
    refine ⟨2^index, List.mem_map.mpr ⟨index, ?_, rfl⟩, Nat.testBit_two_pow_self⟩
    exact List.mem_filter.mpr ⟨List.mem_range.mpr selected.1, selected.2⟩

private theorem same_bool (a b : Bool) (equiv : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem intersects_flags (row width : Nat) (test : Nat → Bool) :
    decide (row &&& flagsMask width test ≠ 0) =
      (List.range width).any (fun i => row.testBit i && test i) := by
  apply same_bool
  rw [decide_eq_true_eq, List.any_eq_true]
  constructor
  · intro nonzero
    let i := (row &&& flagsMask width test).log2
    have present : (row &&& flagsMask width test).testBit i = true := Nat.testBit_log2 nonzero
    rw [Nat.testBit_and] at present
    obtain ⟨edge, chosen⟩ := Bool.and_eq_true_iff.mp present
    obtain ⟨bounded, enabled⟩ := (flagsMask_member width test i).mp chosen
    exact ⟨i, List.mem_range.mpr bounded, Bool.and_eq_true_iff.mpr ⟨edge, enabled⟩⟩
  · rintro ⟨i, inside, both⟩ zero
    obtain ⟨edge, enabled⟩ := Bool.and_eq_true_iff.mp both
    have chosen := (flagsMask_member width test i).mpr ⟨List.mem_range.mp inside, enabled⟩
    have positive : (row &&& flagsMask width test).testBit i = true := by
      rw [Nat.testBit_and]
      exact Bool.and_eq_true_iff.mpr ⟨edge, chosen⟩
    simpa [zero] using positive

/-- The same high-vertex mask may serve every candidate in the current board. -/
def saturatedWith (width : Nat) (rows : Nat → Nat) (mask v : Nat) : Bool :=
  let degree := rowDegree width rows v
  (decide (v < 2) && decide (2 ≤ degree)) ||
    (decide (3 ≤ degree) && decide (rows v &&& mask ≠ 0))

theorem saturatedWith_eq (width : Nat) (rows : Nat → Nat) (minimal : Bool) (v : Nat) :
    saturatedWith width rows (flagsMask width (markedOrHigh width rows minimal)) v =
      saturatedAt width rows minimal v := by
  simp only [saturatedWith, saturatedAt, rowDegree_eq, intersects_flags, markedOrHigh_eq]

end W402.GrowthProgram.FastDegrees

#print axioms W402.GrowthProgram.FastDegrees.boardDegree_eq
#print axioms W402.GrowthProgram.FastDegrees.flagsMask_member
#print axioms W402.GrowthProgram.FastDegrees.intersects_flags
#print axioms W402.GrowthProgram.FastDegrees.saturatedWith_eq
