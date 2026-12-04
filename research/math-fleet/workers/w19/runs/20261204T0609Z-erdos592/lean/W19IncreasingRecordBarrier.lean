/- SPDX-License-Identifier: Apache-2.0
In the no-fixed-record branch of the original marked root game, one
sequence both reaches a splitting node and supports at every splitting
address a strictly distinct tail of full record pairs increasing under
coordinatewise subsequence embedding with digit increases.
-/
import W19HigmanClock
namespace W19IncreasingRecordBarrier
open W19PlainFinish W19ControlShape W19CursorTransfer W19RecordedChoice W19GamePrediction
  W19GlobalTurns W19LateBranchRules W19FamilyReduction W19FixedOrEscaping W19DivergingBuilder
  W19SingleClockBarrier W19HigmanClock

def rootGame (floor : ℕ) :=
  let p := markCounts (root 2) []
  increasing (p.interleave p) floor

theorem increasing_records (P : Pay V V) (f : ℕ→ℕ) (floor : ℕ)
    (win : RootWin f P floor) (miss : ¬FixedWin P f floor) :
    ∃ s : ℕ→ℕ,StrictMono s ∧ RootWin (f∘s) P floor ∧
      (W19SplittingBarrier.stop P record ((rootGame floor).reindex f)).outcome s true ∧
      ∀ (p : List ℕ) (kids : ℕ→LabelledGame Result),original f (rootGame floor) p=.builder kids →
        Nonempty (Split P record (fun m => (kids (f m)).reindex f)) →
        ∃ c : ℕ→Key,∀ n≥Encodable.encode p,
          ((kids (f (s n))).score (fixed (c n) P)).outcome (f∘s) true ∧
          (∀ j<n,c n≠c j) ∧ ∀ j≥n,keyLE (c n) (c j) := by
  classical
  let u := rootGame floor
  obtain ⟨g,hg,w,hits,each⟩ := clock u P record f win miss
  let active (p : List ℕ) := ∃ kids : ℕ→LabelledGame Result,original f u p=.builder kids ∧
    Nonempty (Split P record (fun m => (kids (f m)).reindex f))
  let obs (p : List ℕ) := if h : active p then
    (each p h.choose h.choose_spec.1 h.choose_spec.2).choose else fun _ => ([],[])
  let observers (i : ℕ) := obs ((Encodable.decode (α:=List ℕ) i).getD [])
  obtain ⟨h,hh,mono⟩ := record_clocks observers
  refine ⟨g∘h,hg.comp hh,PairGame.outcomeSubsequence _ (f∘g) h hh true w,
    PairGame.outcomeSubsequence _ g h hh true hits,?_⟩
  intro p kids entry split
  have live : active p := ⟨kids,entry,split⟩
  have eq : live.choose=kids := LabelledGame.builder.inj (live.choose_spec.1.symm.trans entry)
  have play (n : ℕ) (hn : Encodable.encode p≤n) :
      ((kids (f (g n))).score (fixed (obs p n) P)).outcome (f∘g) true ∧ ∀ j<n,obs p n≠obs p j := by
    simp only [obs,dif_pos live]
    rw [←eq]
    exact (each p live.choose live.choose_spec.1 live.choose_spec.2).choose_spec n hn
  refine ⟨fun j => obs p (h j),?_⟩
  intro n hn
  obtain ⟨wins,diff⟩ := play (h n) (hn.trans (hh.id_le n))
  refine ⟨PairGame.outcomeSubsequence _ (f∘g) h hh true wins,fun j hj => diff _ (hh hj),?_⟩
  intro j hj
  simpa [observers] using mono (Encodable.encode p) n j hn hj
end W19IncreasingRecordBarrier
