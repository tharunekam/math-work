import Init

/-! A sequential certificate reads its next instruction at a bit offset. Its
mathematical rule determines the entire list of children. No child address or
branch count is taken from the certificate. -/

namespace W402.PreorderGraph

def children (visit : α → Nat → Option Nat) : List α → Nat → Option Nat
  | [], cursor => some cursor
  | node :: rest, cursor =>
      match visit node cursor with
      | none => none
      | some next => children visit rest next

theorem member_checked (visit : α → Nat → Option Nat) (nodes : List α) (start finish : Nat)
    (complete : children visit nodes start = some finish) :
    ∀ node ∈ nodes, ∃ before after, visit node before = some after := by
  induction nodes generalizing start with
  | nil => simp
  | cons first rest ih =>
    cases visitFirst : visit first start with
    | none => simp [children, visitFirst] at complete
    | some next =>
      have remaining : children visit rest next = some finish := by
        simpa only [children, visitFirst] using complete
      intro node membership
      rcases List.mem_cons.mp membership with same | inRest
      · subst node
        exact ⟨start, next, visitFirst⟩
      · exact ih next remaining node inRest

def check (step : α → Nat → Option (List α × Nat)) : Nat → α → Nat → Option Nat
  | 0, _, _ => none
  | fuel+1, node, cursor =>
      match step node cursor with
      | none => none
      | some (next, offset) => children (check step fuel) next offset

theorem check_sound (step : α → Nat → Option (List α × Nat)) (real : α → Prop)
    (cover : ∀ node cursor next offset, step node cursor = some (next, offset) →
      real node → ∃ child ∈ next, real child)
    (fuel : Nat) (node : α) (start finish : Nat)
    (ok : check step fuel node start = some finish) : ¬ real node := by
  induction fuel generalizing node start finish with
  | zero => contradiction
  | succ fuel ih =>
    cases selected : step node start with
    | none => simp [check, selected] at ok
    | some pair =>
      obtain ⟨next, offset⟩ := pair
      have allChildren : children (check step fuel) next offset = some finish := by
        simpa only [check, selected] using ok
      intro present
      obtain ⟨child, member, actual⟩ := cover node start next offset selected present
      obtain ⟨before, after, verified⟩ :=
        member_checked (check step fuel) next offset finish allChildren child member
      exact ih child before after verified actual

def readPivot (byte : Nat → Nat) (eligible : List Nat) (offset : Nat) : Option (Nat × Nat) :=
  let width := if eligible.length ≤ 1 then 0 else (eligible.length-1).log2 + 1
  let word := byte (offset/8) + 256 * byte (offset/8+1)
  let ordinal := (word >>> (offset%8)) % 2^width
  eligible[ordinal]?.map fun pivot => (pivot, offset + width)

theorem readPivot_member (byte : Nat → Nat) (eligible : List Nat) (offset pivot following : Nat)
    (read : readPivot byte eligible offset = some (pivot, following)) : pivot ∈ eligible := by
  let width := if eligible.length ≤ 1 then 0 else (eligible.length-1).log2 + 1
  let word := byte (offset/8) + 256 * byte (offset/8+1)
  let ordinal := (word >>> (offset%8)) % 2^width
  change eligible[ordinal]?.map (fun x => (x,offset+width)) = some (pivot,following) at read
  obtain ⟨item, membership, equal⟩ := Option.map_eq_some_iff.mp read
  have value : item = pivot := congrArg Prod.fst equal
  rw [← value]
  exact List.mem_of_getElem? membership

end W402.PreorderGraph

#print axioms W402.PreorderGraph.member_checked
#print axioms W402.PreorderGraph.check_sound
#print axioms W402.PreorderGraph.readPivot_member
