import WitnessBundles
import ConcreteMemo

/-! Sound preorder tree checking with a separately validated positive cycle witness for each excluded edge. -/
namespace W402.WitnessTree
open SimpleGraph W402.GrowthProgram W402.MemoProof W402.PackedMemo
open W402.ConcreteMemo (Stable highPair deficient highPair_impossible)

abbrev Guides := Nat → Nat → WitnessGuide

def splitGuide (guide : WitnessGuide) (board : Board) (pivot after : Nat) :
    Option (Action Board Unit × Nat) :=
  if pivot < board.size ∧ (pivot < 2 ∨ marksReady board = true) then
    some (.split (witnessChildren guide true board pivot), after)
  else none

def decode (guides : Guides) (word : Nat → Nat) (board : Board) (position offset : Nat) :
    Option (Action Board Unit × Nat) :=
  if highPair board then some (.split [], offset)
  else
    let choices := deficient board
    let ranked := pivotRank word offset choices.length
    match choices[ranked.1]? with
    | none => none
    | some pivot => splitGuide (guides position pivot) board pivot ranked.2

def program (guides : Guides) (word : Nat → Nat) : Program Board Unit :=
  ⟨0, fun _ => false, decode guides word, fun _ _ _ => false⟩

private theorem splitGuide_shape {guide : WitnessGuide} {board : Board} {pivot offset after : Nat}
    {children : List Board}
    (checked : splitGuide guide board pivot offset = some (.split children, after)) :
    pivot < board.size ∧ (pivot < 2 ∨ marksReady board = true) ∧
      children = witnessChildren guide true board pivot := by
  unfold splitGuide at checked
  split at checked
  next ready =>
    have equal := Action.split.inj (congrArg Prod.fst (Option.some.inj checked))
    exact ⟨ready.1, ready.2, equal.symm⟩
  next => cases checked

private theorem decode_shape {guides : Guides} {word : Nat → Nat} {board : Board} {position offset : Nat}
    {children : List Board} {after : Nat}
    (checked : decode guides word board position offset = some (.split children, after)) :
    (highPair board = true ∧ children = []) ∨
      ∃ pivot, pivot < board.size ∧ (pivot < 2 ∨ marksReady board = true) ∧
        children = witnessChildren (guides position pivot) true board pivot := by
  by_cases high : highPair board = true
  · rw [decode, if_pos high] at checked
    have equal := Action.split.inj (congrArg Prod.fst (Option.some.inj checked))
    exact Or.inl ⟨high, equal.symm⟩
  · rw [decode, if_neg high] at checked
    let choices := deficient board
    let ranked := pivotRank word offset choices.length
    change (match choices[ranked.1]? with
      | none => none
      | some pivot => splitGuide (guides position pivot) board pivot ranked.2) =
        some (.split children, after) at checked
    cases selected : choices[ranked.1]? with
    | none => rw [selected] at checked; cases checked
    | some pivot =>
      rw [selected] at checked
      exact Or.inr ⟨pivot, splitGuide_shape checked⟩

theorem check_impossible {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : V} (world : World G a b true) (apart : ¬ G.Adj a b)
    (guides : Guides) (word : Nat → Nat) (fuel : Nat) (root : Board)
    (nodes finalOffset : Nat) (stable : Stable root)
    (checked : (program guides word).check fuel root nodes finalOffset = true) :
    ¬ Nonempty (Placement G.Adj a b root) := by
  apply (program guides word).check_sound_on
    (fun board => Nonempty (Placement G.Adj a b board)) Stable _ _ _ fuel root nodes finalOffset stable checked
  · intro board position offset children after current decoded child member
    rcases decode_shape decoded with ⟨_, rfl⟩ | ⟨pivot, inside, _, rfl⟩
    · exact (List.not_mem_nil member).elim
    · have valid := witnessChildren_preserve (guides position pivot) current.2 current.1 inside member
      exact ⟨valid.1, valid.2.1⟩
  · intro board position offset children after current decoded actual
    rcases decode_shape decoded with ⟨closed, _⟩ | ⟨pivot, inside, ready, rfl⟩
    · exact (highPair_impossible world closed actual).elim
    · obtain ⟨p⟩ := actual
      exact p.witness_children world apart (guides position pivot) current.2 pivot inside ready
  · intro _ _ _ impossible
    cases impossible

end W402.WitnessTree

#print axioms W402.WitnessTree.check_impossible
