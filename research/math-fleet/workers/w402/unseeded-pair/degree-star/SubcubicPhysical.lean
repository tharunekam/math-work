import OrientedMemo
import FilterChildren

/-! A subcubic graph of order at most twenty realizes only the retained boards. -/

namespace W402.DegreeStar

open SimpleGraph W402.EndpointCapacity W402.GrowthProgram W402.MemoProof W402.OrientedMemo

def fits (board : Board) : Bool :=
  decide (board.size ≤ 20) &&
    (List.range board.size).all fun v => decide (flagCount (adjacent board v) board.size ≤ 3)

theorem named_degree_le {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} {board : Board} (placement : Placement G.Adj a b board)
    (v : Nat) (inside : v < board.size) :
    flagCount (adjacent board v) board.size ≤ G.degree (placement.name v) := by
  let name : Fin board.size ↪ V :=
    ⟨fun i => placement.name i.val, fun i j same => Fin.ext (placement.injective _ _ i.isLt j.isLt same)⟩
  let x : Fin board.size := ⟨v, inside⟩
  apply flags_le_degree G name x (adjacent board v)
  intro y bit
  have small := placement.small
  have yInside := y.isLt
  exact (placement.holds v y.val (by omega) (by omega) bit).2.2

theorem placement_fits {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} {board : Board} (placement : Placement G.Adj a b board)
    (order : Fintype.card V ≤ 20) (degrees : ∀ v, G.degree v ≤ 3) : fits board = true := by
  let name : Fin board.size ↪ V :=
    ⟨fun i => placement.name i.val, fun i j same => Fin.ext (placement.injective _ _ i.isLt j.isLt same)⟩
  have bound := Fintype.card_le_of_injective name name.injective
  rw [Fintype.card_fin] at bound
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true (bound.trans order), List.all_eq_true.mpr ?_⟩
  intro v member
  exact decide_eq_true ((named_degree_le placement v (List.mem_range.mp member)).trans (degrees _))

theorem restricted_impossible {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} (world : World G a b true) (apart : ¬ G.Adj a b)
    (order : Fintype.card V ≤ 20) (degrees : ∀ v, G.degree v ≤ 3)
    (retain includeLong : Nat → Bool) (pivotWord referenceWord : Nat → Nat)
    (fuel : Nat) (root : Board) (nodes finalOffset : Nat) (stable : Stable root)
    (checked : ((orientedProgram retain includeLong pivotWord referenceWord).filterChildren fits).check
      fuel root nodes finalOffset = true) : ¬ Nonempty (Placement G.Adj a b root) := by
  let real (board : Board) :=
    Nonempty (Placement G.Adj a b board) ∨ Nonempty (Placement G.Adj b a board)
  have necessary (board : Board) (actual : real board) : fits board = true := by
    rcases actual with ⟨placement⟩ | ⟨placement⟩
    · exact placement_fits placement order degrees
    · exact placement_fits placement order degrees
  have covered (board : Board) (position offset : Nat) (children : List Board) (after : Nat)
      (valid : Stable board)
      (decoded : orientedDecode includeLong pivotWord referenceWord board position offset =
        some (.split children, after))
      (actual : real board) : ∃ child ∈ children, real child := by
    rcases actual with forward | reverse
    · obtain ⟨child, member, placed⟩ := decode_covered includeLong world apart pivotWord referenceWord
        board position offset children after valid decoded forward
      exact ⟨child, member, Or.inl placed⟩
    · obtain ⟨child, member, placed⟩ := decode_covered includeLong (exchange_world world)
        (fun edge => apart edge.symm) pivotWord referenceWord board position offset children after
        valid decoded reverse
      exact ⟨child, member, Or.inr placed⟩
  have copied (old next : Board) (image : Nat → Nat) (ok : sparseEither old next image = true)
      (actual : real next) : real old := by
    have original := sparseEither_sound old next image ok
    rcases actual with ⟨placement⟩ | ⟨placement⟩
    · exact placement.eitherCopy image original
    · exact (placement.eitherCopy image original).symm
  have absent := (orientedProgram retain includeLong pivotWord referenceWord).filtered_check_sound
    fits real Stable necessary (decode_preserved includeLong pivotWord referenceWord) covered copied
    fuel root nodes finalOffset stable checked
  exact fun placed => absent (Or.inl placed)

end W402.DegreeStar

#print axioms W402.DegreeStar.named_degree_le
#print axioms W402.DegreeStar.placement_fits
#print axioms W402.DegreeStar.restricted_impossible
