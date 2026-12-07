import CloseWhen
import MarkedHigh

/-! Close either marked orientation when the board already shows a high neighbor of a mark. -/

namespace W402.DegreeStar

open SimpleGraph W402.GrowthProgram W402.MemoProof W402.OrientedMemo

theorem high_star_impossible {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} (world : World G a b true) (apart : ¬ G.Adj a b)
    (retain includeLong : Nat → Bool) (pivotWord referenceWord : Nat → Nat)
    (fuel : Nat) (root : Board) (nodes finalOffset : Nat) (stable : Stable root)
    (checked : ((orientedProgram retain includeLong pivotWord referenceWord).closeWhen markedHigh).check
      fuel root nodes finalOffset = true) : ¬ Nonempty (Placement G.Adj a b root) := by
  let real (board : Board) :=
    Nonempty (Placement G.Adj a b board) ∨ Nonempty (Placement G.Adj b a board)
  have rejected (board : Board) (positive : markedHigh board = true) (actual : real board) : False := by
    rcases actual with forward | reverse
    · exact no_marked_high world positive forward
    · exact no_marked_high (exchange_world world) positive reverse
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
  have absent := (orientedProgram retain includeLong pivotWord referenceWord).check_closeWhen
    markedHigh real Stable rejected (decode_preserved includeLong pivotWord referenceWord) covered copied
    fuel root nodes finalOffset stable checked
  exact fun placed => absent (Or.inl placed)


end W402.DegreeStar

#print axioms W402.DegreeStar.high_star_impossible
