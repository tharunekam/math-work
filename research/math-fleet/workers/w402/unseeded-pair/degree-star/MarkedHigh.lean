import SubcubicPhysical

/-! A vertex of observed degree at least four cannot neighbor either marked vertex. -/

namespace W402.DegreeStar

open SimpleGraph W402.GrowthProgram W402.EndpointCapacity

def markedHigh (board : Board) : Bool :=
  (List.range board.size).any fun v =>
    (adjacent board 0 v || adjacent board 1 v) &&
      decide (4 ≤ flagCount (adjacent board v) board.size)

theorem no_marked_high {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} {minimal : Bool} (world : World G a b minimal) {board : Board}
    (present : markedHigh board = true) : ¬ Nonempty (Placement G.Adj a b board) := by
  rintro ⟨placement⟩
  obtain ⟨v, member, checked⟩ := List.any_eq_true.mp present
  have inside := List.mem_range.mp member
  have small := placement.small
  obtain ⟨edge, four⟩ := Bool.and_eq_true_iff.mp checked
  have high := (of_decide_eq_true four).trans (named_degree_le placement v inside)
  have marked : G.Adj a (placement.name v) ∨ G.Adj b (placement.name v) := by
    rcases Bool.or_eq_true_iff.mp edge with first | second
    · exact Or.inl (by simpa only [placement.first] using
        (placement.holds 0 v (by decide) (by omega) first).2.2)
    · exact Or.inr (by simpa only [placement.second] using
        (placement.holds 1 v (by decide) (by omega) second).2.2)
  have low := world.near (placement.name v) marked
  omega

end W402.DegreeStar

#print axioms W402.DegreeStar.no_marked_high
