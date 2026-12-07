import GuidedPruning

namespace W402.EndpointMasks

def chooseVertex : Nat → List Nat → Option Nat
  | _, [] => none
  | 0, x :: _ => some x
  | i+1, _ :: xs => chooseVertex i xs

theorem chooseVertex_mem (i : Nat) (xs : List Nat) (v : Nat)
    (selected : chooseVertex i xs = some v) : v ∈ xs := by
  induction xs generalizing i with
  | nil => cases i <;> cases selected
  | cons x xs ih =>
    cases i with
    | zero =>
      have equal : x = v := Option.some.inj selected
      exact List.mem_cons.mpr (Or.inl equal.symm)
    | succ i => exact List.mem_cons_of_mem x (ih i selected)

def rankState (rows : Nat → Nat) : Nat → GuidedState → Nat → Option GuidedState
  | 0, p, _ => some p
  | depth+1, p, word =>
    let choices := rowVertices 22 (withoutBits (rows p.vertex) p.used)
    match chooseVertex (word % choices.length) choices with
    | none => none
    | some w => rankState rows depth ⟨w, p.used ||| 2^w⟩ (word / choices.length)

theorem rankState_member (rows : Nat → Nat) (depth : Nat) (p q : GuidedState) (word : Nat)
    (accepted : rankState rows depth p word = some q) : q ∈ guidedStates rows depth p := by
  induction depth generalizing p word with
  | zero =>
    have equal : p = q := Option.some.inj accepted
    exact List.mem_singleton.mpr equal.symm
  | succ depth ih =>
    let choices := rowVertices 22 (withoutBits (rows p.vertex) p.used)
    change (match chooseVertex (word % choices.length) choices with
      | none => none
      | some w => rankState rows depth ⟨w, p.used ||| 2^w⟩ (word / choices.length)) = some q at accepted
    cases choice : chooseVertex (word % choices.length) choices with
    | none =>
      rw [choice] at accepted
      cases accepted
    | some w =>
      rw [choice] at accepted
      apply List.mem_flatMap.mpr
      exact ⟨w, chooseVertex_mem _ _ _ choice, ih _ _ accepted⟩

def pruneRanks (rows : Nat → Nat) (depth tail : Nat) (p : GuidedState) : List Nat → Nat → Nat
  | [], targets => targets
  | word :: rest, targets =>
    let next := match rankState rows depth p word with
      | none => targets
      | some q => pruneRows rows tail q.vertex q.used targets
    pruneRanks rows depth tail p rest next

theorem pruneRanks_removed (rows : Nat → Nat) (neighbors : Nat → List Nat)
    (edge : ∀ u v, (rows u).testBit v = true → v ∈ neighbors u)
    (depth tail last : Nat) (p : GuidedState) (words : List Nat) (targets : Nat)
    (present : targets.testBit last = true)
    (removed : (pruneRanks rows depth tail p words targets).testBit last = false) :
    (endpoints neighbors (depth+tail) p.vertex p.used).testBit last = true := by
  induction words generalizing targets with
  | nil =>
    change targets.testBit last = false at removed
    rw [present] at removed
    cases removed
  | cons word rest ih =>
    let next := match rankState rows depth p word with
      | none => targets
      | some q => pruneRows rows tail q.vertex q.used targets
    change (pruneRanks rows depth tail p rest next).testBit last = false at removed
    cases after : next.testBit last with
    | true => exact ih _ after removed
    | false =>
      cases picked : rankState rows depth p word with
      | none =>
        have drop : targets.testBit last = false := by simpa only [next, picked] using after
        rw [present] at drop
        cases drop
      | some q =>
        have drop : (pruneRows rows tail q.vertex q.used targets).testBit last = false := by
          simpa only [next, picked] using after
        exact guidedStates_lift rows neighbors edge depth tail last p q
          (rankState_member rows depth p q word picked)
          (pruneRows_removed rows neighbors edge _ _ _ _ _ present drop)

end W402.EndpointMasks

#print axioms W402.EndpointMasks.chooseVertex_mem
#print axioms W402.EndpointMasks.rankState_member
#print axioms W402.EndpointMasks.pruneRanks_removed
