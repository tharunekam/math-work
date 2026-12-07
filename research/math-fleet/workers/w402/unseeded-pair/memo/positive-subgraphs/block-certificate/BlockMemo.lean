import OrientedMemo

namespace W402.BlockMemo
open W402.GrowthProgram W402.MemoProof
open W402.ConcreteMemo (Stable highPair)

inductive Advice where
  | expand (pivot : Nat) (long : Bool)
  | high
  | identical (prior : Nat)
  | exterior (prior : Nat) (image : Nat → Nat)
  | localCopy (source : Nat) (image : Nat → Nat)

def action (root : Nat → Board) (index : Nat) (board : Board) :
    Advice → Option (Action Board (Nat → Nat))
  | .expand pivot long =>
    if pivot < board.size ∧ (pivot < 2 ∨ marksReady board = true) then
      some (.split (guardedChildren true board pivot long))
    else none
  | .high => if highPair board then some (.split []) else none
  | .identical prior =>
    if prior < index ∧ board.size = (root prior).size ∧ board.bits = (root prior).bits then
      some (.split [])
    else none
  | .exterior prior image =>
    if prior < index ∧ sparseEither (root prior) board image = true then some (.split []) else none
  | .localCopy source image => some (.reuse source image)

abbrev Reader := Nat → Nat → Nat → Nat → Option (Advice × Nat)

def program (root : Nat → Board) (read : Reader) (retain : Nat → Nat → Bool) (index : Nat) :
    Program Board (Nat → Nat) where
  depth := 12
  retain := retain index
  decode board position offset := do
    let (instruction, after) ← read index position offset board.size
    let step ← action root index board instruction
    return (step, after)
  embeds := sparseEither

private theorem instruction_of_split (root : Nat → Board) (read : Reader) (retain : Nat → Nat → Bool)
    (index : Nat) (board : Board) (position offset : Nat) (children : List Board) (next : Nat)
    (checked : (program root read retain index).decode board position offset = some (.split children, next)) :
    ∃ instruction, action root index board instruction = some (.split children) := by
  cases input : read index position offset board.size with
  | none => simp [program, input] at checked
  | some pair =>
    obtain ⟨instruction, after⟩ := pair
    cases found : action root index board instruction with
    | none => simp [program, input, found] at checked
    | some step =>
      have eq : (step, after) = (.split children, next) := Option.some.inj (by
        simpa [program, input, found] using checked)
      exact ⟨instruction, found.trans (congrArg some (congrArg Prod.fst eq))⟩

private theorem board_eq {x y : Board} (size : x.size = y.size) (bits : x.bits = y.bits) : x = y := by
  cases x
  cases y
  cases size
  cases bits
  rfl

private theorem impossible_empty (real : Board → Prop) (board : Board) (closed : ¬ real board) :
    (∀ child ∈ ([] : List Board), Stable child) ∧
    (real board → ∃ child ∈ ([] : List Board), real child) :=
  ⟨fun _ member => (List.not_mem_nil member).elim, fun live => (closed live).elim⟩

private theorem action_sound (real : Board → Prop) (root : Nat → Board) (index : Nat)
    (earlier : ∀ j < index, ¬ real (root j))
    (covered : ∀ board pivot long, Stable board → pivot < board.size →
      (pivot < 2 ∨ marksReady board = true) → real board →
      ∃ child ∈ guardedChildren true board pivot long, real child)
    (highClosed : ∀ board, highPair board = true → ¬ real board)
    (copied : ∀ small large image, sparseEither small large image = true → real large → real small)
    (board : Board) (stable : Stable board) (children : List Board) (instruction : Advice)
    (checked : action root index board instruction = some (.split children)) :
    (∀ child ∈ children, Stable child) ∧ (real board → ∃ child ∈ children, real child) := by
  cases instruction with
  | expand pivot long =>
    simp only [action] at checked
    split at checked
    next ok =>
      have eq := Action.split.inj (Option.some.inj checked)
      subst children
      refine ⟨?_, covered board pivot long stable ok.1 ok.2⟩
      intro child member
      have h := guardedChildren_preserve stable.2 stable.1 ok.1 member
      exact ⟨h.1, h.2.1⟩
    next => cases checked
  | high =>
    simp only [action] at checked
    split at checked
    next ok =>
      have eq := Action.split.inj (Option.some.inj checked)
      subst children
      exact impossible_empty real board (highClosed board ok)
    next => cases checked
  | identical prior =>
    simp only [action] at checked
    split at checked
    next ok =>
      have eq := Action.split.inj (Option.some.inj checked)
      subst children
      have same := board_eq ok.2.1 ok.2.2
      exact impossible_empty real board (fun live => earlier prior ok.1 (same ▸ live))
    next => cases checked
  | exterior prior image =>
    simp only [action] at checked
    split at checked
    next ok =>
      have eq := Action.split.inj (Option.some.inj checked)
      subst children
      exact impossible_empty real board (fun live => earlier prior ok.1 (copied _ _ _ ok.2 live))
    next => cases checked
  | localCopy source image => cases checked

theorem verified_units (real : Board → Prop) (root : Nat → Board) (read : Reader) (retain : Nat → Nat → Bool)
    (count : Nat) (nodes length : Nat → Nat) (fuel : Nat)
    (stable : ∀ i < count, Stable (root i))
    (covered : ∀ board pivot long, Stable board → pivot < board.size →
      (pivot < 2 ∨ marksReady board = true) → real board →
      ∃ child ∈ guardedChildren true board pivot long, real child)
    (highClosed : ∀ board, highPair board = true → ¬ real board)
    (copied : ∀ small large image, sparseEither small large image = true → real large → real small)
    (checked : ∀ i < count, (program root read retain i).check fuel (root i) (nodes i) (length i) = true) :
    ∀ i < count, ¬ real (root i) := by
  intro index
  induction index using Nat.strong_induction_on with
  | h index ih =>
    intro within
    have earlier (j : Nat) (lt : j < index) : ¬ real (root j) := ih j lt (Nat.lt_trans lt within)
    have splitSound (board : Board) (position offset : Nat) (children : List Board) (next : Nat)
        (valid : Stable board)
        (accepted : (program root read retain index).decode board position offset = some (.split children, next)) :
        (∀ child ∈ children, Stable child) ∧ (real board → ∃ child ∈ children, real child) := by
      obtain ⟨instruction, step⟩ := instruction_of_split root read retain index board position offset children next accepted
      exact action_sound real root index earlier covered highClosed copied board valid children instruction step
    exact (program root read retain index).check_sound_on real Stable
      (fun b p o cs n valid cert => (splitSound b p o cs n valid cert).1)
      (fun b p o cs n valid cert => (splitSound b p o cs n valid cert).2)
      copied fuel (root index) (nodes index) (length index) (stable index within) (checked index within)

end W402.BlockMemo
