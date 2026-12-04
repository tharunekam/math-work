/- SPDX-License-Identifier: Apache-2.0
In the nonconstant branch, the physical cut bound at every fixed scale
can be avoided on the very same clock as the splitting front.
-/
import W19IncreasingRecordBarrier
namespace W19UnifiedInsideBranch
open W19PlainFinish W19ControlShape W19CursorTransfer W19RecordedChoice W19GamePrediction
  W19GlobalTurns W19LateBranchRules W19FamilyReduction W19FixedOrEscaping W19DivergingBuilder
  W19SingleClockBarrier W19HigmanClock W19IncreasingRecordBarrier W19ActualTraceCover

theorem joint (P : Pay V V) (f : ℕ→ℕ) (floor : ℕ) (win : RootWin f P floor)
    (miss : ¬FixedWin P f floor) :
    ∃ (a b : ℕ→ℕ),StrictMono a ∧ StrictMono b ∧
      (∀ n,RootWin (f∘a∘b) (avoiding (smallKeys n) P) floor ∧
        ∀ t : Trace floor,avoiding (smallKeys n) P t.label → n<t.leftEvents.count .cut) ∧
      (W19SplittingBarrier.stop P record ((rootGame floor).reindex (f∘a))).outcome b true ∧
      ∀ (p : List ℕ) (kids : ℕ→LabelledGame Result),original (f∘a) (rootGame floor) p=.builder kids →
        Nonempty (Split P record (fun m => (kids ((f∘a) m)).reindex (f∘a))) →
        ∃ c : ℕ→Key,∀ n≥Encodable.encode p,
          ((kids ((f∘a∘b) n)).score (fixed (c n) P)).outcome (f∘a∘b) true ∧
          (∀ j<n,c n≠c j) ∧ ∀ j≥n,keyLE (c n) (c j) := by
  obtain ⟨a,ha,large⟩ := wins_with_large_cuts P f floor win miss
  have no : ¬FixedWin P (f∘a) floor := by
    rintro ⟨q,k,hq,h⟩
    exact miss ⟨a∘q,k,ha.comp hq,h⟩
  have w : RootWin (f∘a) P floor := PairGame.outcomeSubsequence _ f a ha true win
  obtain ⟨b,hb,_,hit,seen⟩ := increasing_records P (f∘a) floor w no
  exact ⟨a,b,ha,hb,fun n => ⟨PairGame.outcomeSubsequence _ (f∘a) b hb true (large n).1,(large n).2⟩,hit,seen⟩
end W19UnifiedInsideBranch
