import GuidedBase

namespace W402.EndpointMasks

structure GuidedState where
  vertex : Nat
  used : Nat

def rowVertices : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, row =>
    if row = 0 then [] else row.log2 :: rowVertices fuel (eraseTarget row row.log2)

theorem rowVertices_hit (fuel row v : Nat) (mem : v ∈ rowVertices fuel row) :
    row.testBit v = true := by
  induction fuel generalizing row with
  | zero => simp [rowVertices] at mem
  | succ fuel ih =>
    by_cases empty : row = 0
    · simp only [rowVertices, if_pos empty, List.not_mem_nil] at mem
    · rw [rowVertices, if_neg empty, List.mem_cons] at mem
      rcases mem with same | tail
      · subst v
        exact Nat.testBit_log2 empty
      · exact eraseTarget_keeps row row.log2 v (ih _ tail)

def guidedStates (rows : Nat → Nat) : Nat → GuidedState → List GuidedState
  | 0, p => [p]
  | depth+1, p =>
    (rowVertices 22 (withoutBits (rows p.vertex) p.used)).flatMap fun next =>
      guidedStates rows depth ⟨next, p.used ||| 2^next⟩

theorem guidedStates_lift (rows : Nat → Nat) (neighbors : Nat → List Nat)
    (edge : ∀ u v, (rows u).testBit v = true → v ∈ neighbors u)
    (depth tail last : Nat) (p q : GuidedState) (inside : q ∈ guidedStates rows depth p)
    (found : (endpoints neighbors tail q.vertex q.used).testBit last = true) :
    (endpoints neighbors (depth+tail) p.vertex p.used).testBit last = true := by
  induction depth generalizing p with
  | zero =>
    have same : q = p := List.mem_singleton.mp inside
    subst p
    simpa only [Nat.zero_add] using found
  | succ depth ih =>
    obtain ⟨next, named, remaining⟩ := List.mem_flatMap.mp inside
    have hit := rowVertices_hit _ _ _ named
    rw [withoutBits_bit] at hit
    have pair := Bool.and_eq_true_iff.mp hit
    have free : p.used.testBit next = false := by
      cases value : p.used.testBit next with
      | false => rfl
      | true =>
        have no := pair.2
        rw [value] at no
        cases no
    rw [Nat.succ_add]
    apply (member_unionMasks _ last).mpr
    refine ⟨_, List.mem_map.mpr ⟨next, edge _ _ pair.1, rfl⟩, ?_⟩
    have lifted := ih ⟨next, p.used ||| 2^next⟩ remaining
    simpa only [free, Bool.false_eq_true, if_false] using lifted

def pruneChosen (rows : Nat → Nat) (tail : Nat) : List GuidedState → Nat → Nat → Nat
  | [], _, targets => targets
  | p::ps, mask, targets =>
    let next := if mask % 2 = 1 then pruneRows rows tail p.vertex p.used targets else targets
    pruneChosen rows tail ps (mask / 2) next

theorem pruneChosen_removed (rows : Nat → Nat) (neighbors : Nat → List Nat)
    (edge : ∀ u v, (rows u).testBit v = true → v ∈ neighbors u)
    (tail last : Nat) (ps : List GuidedState) (mask targets : Nat)
    (present : targets.testBit last = true)
    (removed : (pruneChosen rows tail ps mask targets).testBit last = false) :
    ∃ p ∈ ps, (endpoints neighbors tail p.vertex p.used).testBit last = true := by
  induction ps generalizing mask targets with
  | nil =>
    change targets.testBit last = false at removed
    rw [present] at removed
    cases removed
  | cons p ps ih =>
    let next := if mask % 2 = 1 then pruneRows rows tail p.vertex p.used targets else targets
    change (pruneChosen rows tail ps (mask / 2) next).testBit last = false at removed
    cases after : next.testBit last with
    | false =>
      by_cases chosen : mask % 2 = 1
      · have drop : (pruneRows rows tail p.vertex p.used targets).testBit last = false := by
          simpa only [next, if_pos chosen] using after
        exact ⟨p, List.mem_cons_self, pruneRows_removed rows neighbors edge _ _ _ _ _ present drop⟩
      · have drop : targets.testBit last = false := by
          simpa only [next, if_neg chosen] using after
        rw [present] at drop
        cases drop
    | true =>
      obtain ⟨q, inTail, found⟩ := ih _ _ after removed
      exact ⟨q, List.mem_cons_of_mem p inTail, found⟩

def pruneFifteen (guide : Nat) (rows : Nat → Nat) (start used targets : Nat) : Nat :=
  if guide = 0 then pruneRows rows 15 start used targets else if guide = 1 then targets else
    pruneChosen rows 11 (guidedStates rows 4 ⟨start, used⟩) (guide-1) targets

theorem pruneFifteen_removed (guide : Nat) (rows : Nat → Nat) (neighbors : Nat → List Nat)
    (edge : ∀ u v, (rows u).testBit v = true → v ∈ neighbors u)
    (start used targets last : Nat) (present : targets.testBit last = true)
    (removed : (pruneFifteen guide rows start used targets).testBit last = false) :
    (endpoints neighbors 15 start used).testBit last = true := by
  by_cases missing : guide = 0
  · rw [pruneFifteen, if_pos missing] at removed
    exact pruneRows_removed rows neighbors edge _ _ _ _ _ present removed
  · by_cases skipped : guide = 1
    · rw [pruneFifteen, if_neg missing, if_pos skipped, present] at removed
      cases removed
    · rw [pruneFifteen, if_neg missing, if_neg skipped] at removed
      obtain ⟨q, inside, found⟩ := pruneChosen_removed rows neighbors edge _ _ _ _ _ present removed
      exact guidedStates_lift rows neighbors edge 4 11 last ⟨start, used⟩ q inside found

end W402.EndpointMasks

#print axioms W402.EndpointMasks.rowVertices_hit
#print axioms W402.EndpointMasks.guidedStates_lift
#print axioms W402.EndpointMasks.pruneChosen_removed
#print axioms W402.EndpointMasks.pruneFifteen_removed
