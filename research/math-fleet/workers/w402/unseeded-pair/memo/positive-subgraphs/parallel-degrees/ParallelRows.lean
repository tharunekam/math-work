import ParallelDegrees
import PhysicalBundle

namespace W402.GrowthProgram.ParallelRows

open W402.EndpointMasks W402.EndpointCapacity

def degreeAt (board : Board) (word vertex : Nat) : Nat :=
  if board.size ≤ 21 ∧ vertex < 21 then W402.ParallelDegrees.slot word vertex
  else count (adjacent board vertex) board.size

private theorem count_adjacent (board : Board) (vertex width : Nat) :
    W402.ParallelDegrees.count board.bits (22*vertex) width =
      count (adjacent board vertex) width := by
  induction width with
  | zero => rfl
  | succ n ih =>
    simp only [W402.ParallelDegrees.count, count, adjacent, ih]

theorem degreeAt_correct (board : Board) (vertex : Nat) :
    degreeAt board (W402.ParallelDegrees.counts board.bits board.size) vertex =
      count (adjacent board vertex) board.size := by
  unfold degreeAt
  split
  next h =>
    rw [W402.ParallelDegrees.counts_slot board.bits board.size h.1 vertex h.2]
    exact count_adjacent board vertex board.size
  next => rfl

theorem degreeAt_visible (board : Board) (vertex : Nat) :
    degreeAt board (W402.ParallelDegrees.counts board.bits board.size) vertex =
      visibleDegree board.size (matrixRow board) vertex := by
  rw [degreeAt_correct, visibleDegree]
  have flags : (fun i => (matrixRow board vertex).testBit i) = adjacent board vertex := by
    funext i
    exact Nat.testBit_shiftRight _
  rw [flags]
  exact (count_named_flags _ _).trans (flagCount_eq_card _ _).symm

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


def tag (board : Board) (word : Nat) (minimal : Bool) (u : Nat) : Bool :=
  decide (u < 2) || (minimal && decide (4 ≤ degreeAt board word u))

theorem tag_correct (board : Board) (minimal : Bool) (u : Nat) :
    tag board (W402.ParallelDegrees.counts board.bits board.size) minimal u =
      highOrMarked board.size (matrixRow board) minimal u := by
  simp only [tag, highOrMarked, degreeAt_visible]

def saturated (board : Board) (word high vertex : Nat) : Bool :=
  let degree := degreeAt board word vertex
  (decide (vertex < 2) && decide (2 ≤ degree)) ||
    (decide (3 ≤ degree) && decide (matrixRow board vertex &&& high ≠ 0))

theorem saturated_correct (board : Board) (minimal : Bool) (vertex : Nat) :
    let word := W402.ParallelDegrees.counts board.bits board.size
    saturated board word (flagsMask board.size (tag board word minimal)) vertex =
      saturatedAt board.size (matrixRow board) minimal vertex := by
  dsimp only
  simp only [saturated, saturatedAt, degreeAt_visible, intersects_flags, tag_correct]

end W402.GrowthProgram.ParallelRows

#print axioms W402.GrowthProgram.ParallelRows.degreeAt_correct
#print axioms W402.GrowthProgram.ParallelRows.saturated_correct
