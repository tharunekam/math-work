import GuardedBundles
import MemoGraph
import MemoResult
import PackedMemo

/-! Concrete decoding of the compact graph certificate. Only complete canonical
neighbor batches and independently checked completed-graph references are accepted. -/
namespace W402.ConcreteMemo

open W402.GrowthProgram W402.MemoProof W402.PackedMemo
open SimpleGraph

def Stable (board : Board) : Prop :=
  board.size ≤ 21 ∧ Symmetric board

def highPair (board : Board) : Bool :=
  let high := (List.range board.size).filter fun vertex =>
    decide (4 ≤ count (adjacent board vertex) board.size)
  high.any fun first => high.any fun second => adjacent board first second

def deficient (board : Board) : List Nat :=
  (List.range board.size).filter fun vertex =>
    decide (count (adjacent board vertex) board.size < required vertex)

def splitAt (board : Board) (pivot after : Nat) (long : Bool := true) :
    Option (Action Board (Nat → Nat) × Nat) :=
  if pivot < board.size ∧ (pivot < 2 ∨ marksReady board = true) then
    some (.split (guardedChildren true board pivot long), after)
  else none

def branch (word : Nat → Nat) (board : Board) (cursor : Cursor) (long : Bool := true) :
    Option (Action Board (Nat → Nat) × Nat) :=
  if highPair board then some (.split [], cursor.encode)
  else
    let choices := deficient board
    let ranked := pivotRank word cursor.pivotBit choices.length
    match choices[ranked.1]? with
    | none => none
    | some pivot => splitAt board pivot ({cursor with pivotBit := ranked.2}.encode) long

def decode (pivotWord referenceWord : Nat → Nat) (board : Board) (position offset : Nat) :
    Option (Action Board (Nat → Nat) × Nat) :=
  let cursor := Cursor.decode offset
  match varint referenceWord 10 (cursor.referenceByte + 2) with
  | none => none
  | some (delta, afterDelta) =>
      if position = cursor.previousReference + delta then
        (reference referenceWord position afterDelta).map fun earlier =>
          (.reuse earlier.source (image earlier.permutation),
            {cursor with referenceByte := earlier.nextByte - 2,
              previousReference := position}.encode)
      else branch pivotWord board cursor

def program (retain : Nat → Bool) (pivotWord referenceWord : Nat → Nat) :
    Program Board (Nat → Nat) :=
  ⟨18, retain, decode pivotWord referenceWord, validCopy⟩

private theorem splitAt_shape {board : Board} {pivot offset after : Nat}
    {children : List Board}
    (checked : splitAt board pivot offset = some (.split children, after)) :
    pivot < board.size ∧ (pivot < 2 ∨ marksReady board = true) ∧
      children = guardedChildren true board pivot := by
  unfold splitAt at checked
  split at checked
  next ready =>
    have equal := Action.split.inj (congrArg Prod.fst (Option.some.inj checked))
    exact ⟨ready.1, ready.2, equal.symm⟩
  next => cases checked

private theorem branch_shape {word : Nat → Nat} {board : Board} {cursor : Cursor}
    {children : List Board} {after : Nat}
    (checked : branch word board cursor = some (.split children, after)) :
    (highPair board = true ∧ children = []) ∨
      ∃ pivot, pivot < board.size ∧ (pivot < 2 ∨ marksReady board = true) ∧
        children = guardedChildren true board pivot := by
  by_cases high : highPair board = true
  · rw [branch, if_pos high] at checked
    have equal := Action.split.inj (congrArg Prod.fst (Option.some.inj checked))
    exact Or.inl ⟨high, equal.symm⟩
  · rw [branch, if_neg high] at checked
    let choices := deficient board
    let ranked := pivotRank word cursor.pivotBit choices.length
    change (match choices[ranked.1]? with
      | none => none
      | some pivot => splitAt board pivot ({cursor with pivotBit := ranked.2}.encode)) =
        some (.split children, after) at checked
    cases selected : choices[ranked.1]? with
    | none => rw [selected] at checked; cases checked
    | some pivot =>
      rw [selected] at checked
      exact Or.inr ⟨pivot, splitAt_shape checked⟩

private theorem decode_split {pivotWord referenceWord : Nat → Nat} {board : Board}
    {position offset after : Nat} {children : List Board}
    (checked : decode pivotWord referenceWord board position offset =
      some (.split children, after)) :
    branch pivotWord board (Cursor.decode offset) = some (.split children, after) := by
  let cursor := Cursor.decode offset
  cases tag : varint referenceWord 10 (cursor.referenceByte + 2) with
  | none =>
    simp only [decode, cursor, tag] at checked
  | some entry =>
    obtain ⟨delta, afterDelta⟩ := entry
    change (match varint referenceWord 10 (cursor.referenceByte + 2) with
      | none => none
      | some (delta, next) =>
          if position = cursor.previousReference + delta then
            (reference referenceWord position next).map fun earlier =>
              (.reuse earlier.source (image earlier.permutation),
                {cursor with referenceByte := earlier.nextByte - 2,
                  previousReference := position}.encode)
          else branch pivotWord board cursor) = some (.split children, after) at checked
    rw [tag] at checked
    by_cases reused : position = cursor.previousReference + delta
    · rw [if_pos reused] at checked
      cases old : reference referenceWord position afterDelta with
      | none => rw [old] at checked; cases checked
      | some previous =>
        rw [old] at checked
        have impossible := congrArg Prod.fst (Option.some.inj checked)
        cases impossible
    · rw [if_neg reused] at checked
      exact checked

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}

theorem highPair_impossible (world : World G a b true) {board : Board}
    (closed : highPair board = true) : ¬ Nonempty (Placement G.Adj a b board) := by
  let high := (List.range board.size).filter fun vertex =>
    decide (4 ≤ count (adjacent board vertex) board.size)
  change high.any (fun first => high.any fun second => adjacent board first second) = true at closed
  obtain ⟨first, firstMember, rest⟩ := List.any_eq_true.mp closed
  obtain ⟨second, secondMember, edge⟩ := List.any_eq_true.mp rest
  obtain ⟨firstRange, firstHigh⟩ := List.mem_filter.mp firstMember
  obtain ⟨secondRange, secondHigh⟩ := List.mem_filter.mp secondMember
  intro actual
  exact (world_rules world).high board first second actual rfl
    (List.mem_range.mp firstRange) (List.mem_range.mp secondRange) edge
    (of_decide_eq_true firstHigh) (of_decide_eq_true secondHigh)

theorem decode_preserved (pivotWord referenceWord : Nat → Nat)
    (board : Board) (position offset : Nat) (children : List Board) (after : Nat)
    (stable : Stable board)
    (checked : decode pivotWord referenceWord board position offset =
      some (.split children, after)) :
    ∀ child ∈ children, Stable child := by
  rcases branch_shape (decode_split checked) with ⟨_, rfl⟩ |
    ⟨pivot, inside, _, rfl⟩
  · intro child absent
    exact (List.not_mem_nil absent).elim
  · intro child member
    have preserved := guardedChildren_preserve stable.2 stable.1 inside member
    exact ⟨preserved.1, preserved.2.1⟩

theorem decode_covered (world : World G a b true) (apart : ¬ G.Adj a b)
    (pivotWord referenceWord : Nat → Nat)
    (board : Board) (position offset : Nat) (children : List Board) (after : Nat)
    (stable : Stable board)
    (checked : decode pivotWord referenceWord board position offset =
      some (.split children, after))
    (actual : Nonempty (Placement G.Adj a b board)) :
    ∃ child ∈ children, Nonempty (Placement G.Adj a b child) := by
  rcases branch_shape (decode_split checked) with ⟨closed, _⟩ |
    ⟨pivot, inside, ready, rfl⟩
  · exact (highPair_impossible world closed actual).elim
  · obtain ⟨placement⟩ := actual
    exact placement.guarded_children world apart stable.2 pivot inside ready

theorem check_impossible (world : World G a b true) (apart : ¬ G.Adj a b)
    (retain : Nat → Bool) (pivotWord referenceWord : Nat → Nat)
    (fuel : Nat) (root : Board) (nodes finalOffset : Nat) (stable : Stable root)
    (checked : (program retain pivotWord referenceWord).check fuel root nodes finalOffset = true) :
    ¬ Nonempty (Placement G.Adj a b root) := by
  have copied (old next : Board) (image : Nat → Nat)
      (accepted : validCopy old next image = true)
      (actual : Nonempty (Placement G.Adj a b next)) : Nonempty (Placement G.Adj a b old) := by
    obtain ⟨placement⟩ := actual
    exact ⟨placement.ofCopy image accepted⟩
  exact (program retain pivotWord referenceWord).check_sound_on
    (fun board => Nonempty (Placement G.Adj a b board)) Stable
    (decode_preserved pivotWord referenceWord)
    (decode_covered world apart pivotWord referenceWord) copied
    fuel root nodes finalOffset stable checked

end W402.ConcreteMemo

#print axioms W402.ConcreteMemo.highPair_impossible
#print axioms W402.ConcreteMemo.decode_preserved
#print axioms W402.ConcreteMemo.decode_covered
#print axioms W402.ConcreteMemo.check_impossible
