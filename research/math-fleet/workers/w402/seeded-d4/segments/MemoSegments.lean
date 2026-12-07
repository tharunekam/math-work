import EndpointProgram
import MemoResult

/-! Compose independently checked visits to consecutive subtrees of a graph certificate. -/
namespace W402.MemoSegments
open W402.GrowthProgram W402.MemoProof

def boardKey (board : Board) : Nat × Nat := (board.size, board.bits)

private theorem boardKey_injective {x y : Board} (same : boardKey x = boardKey y) : x = y := by
  rcases x with ⟨nx, bx⟩
  rcases y with ⟨ny, bys⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  rfl

private theorem keys_injective {xs ys : List Board}
    (same : xs.map boardKey = ys.map boardKey) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => cases same
  | cons x xs ih =>
    cases ys with
    | nil => cases same
    | cons y ys =>
      have headTail := List.cons.inj same
      have head := boardKey_injective headTail.1
      have tail := ih headTail.2
      rw [head, tail]

def splitMatches (action : Option (Action Board witness × Nat)) (children : List Board)
    (after : Nat) : Bool :=
  match action with
  | some (.split actual, next) => decide (actual.map boardKey = children.map boardKey ∧ next = after)
  | _ => false

theorem splitMatches_sound (action : Option (Action Board witness × Nat)) (children : List Board)
    (after : Nat) (checked : splitMatches action children after = true) :
    action = some (.split children, after) := by
  cases action with
  | none => cases checked
  | some entry =>
    rcases entry with ⟨instruction, next⟩
    cases instruction with
    | reuse source image => cases checked
    | split actual =>
      have valid : decide (actual.map boardKey = children.map boardKey ∧ next = after) = true := checked
      obtain ⟨same, rfl⟩ := of_decide_eq_true valid
      rw [keys_injective same]

def endsAt (result : Option (State α)) (position offset : Nat) : Bool :=
  match result with
  | some ⟨i, b, .empty⟩ => decide (i = position ∧ b = offset)
  | _ => false

theorem endsAt_sound (result : Option (State α)) (position offset : Nat)
    (checked : endsAt result position offset = true) :
    result = some ⟨position, offset, .empty⟩ := by
  cases result with
  | none => cases checked
  | some s =>
    rcases s with ⟨i, b, cache⟩
    cases cache with
    | empty =>
      have valid : decide (i = position ∧ b = offset) = true := checked
      obtain ⟨rfl, rfl⟩ := of_decide_eq_true valid
      rfl
    | value v => cases checked
    | branch left right => cases checked

theorem forest_cons {walk : α → State α → Option (State α)} {board : α}
    {rest : List α} {s t u : State α}
    (first : walk board s = some t) (remaining : forest walk rest t = some u) :
    forest walk (board :: rest) s = some u := by
  rw [forest, first]
  exact remaining

theorem visit_split (p : Program α witness) (fuel : Nat) (board : α)
    (position offset after : Nat) (children : List α) (result : State α)
    (instruction : p.decode board position offset = some (.split children, after))
    (skip : p.retain position = false)
    (done : forest (p.visit fuel) children ⟨position+1, after, .empty⟩ = some result) :
    p.visit (fuel+1) board ⟨position, offset, .empty⟩ = some result := by
  rw [Program.visit, instruction]
  change Option.map (p.seal position board)
    (forest (p.visit fuel) children ⟨position+1, after, .empty⟩) = some result
  rw [done]
  change some (p.seal position board result) = some result
  simp only [Program.seal, skip, Bool.false_eq_true, if_false]

end W402.MemoSegments

#print axioms W402.MemoSegments.splitMatches_sound
#print axioms W402.MemoSegments.endsAt_sound
#print axioms W402.MemoSegments.forest_cons
#print axioms W402.MemoSegments.visit_split
