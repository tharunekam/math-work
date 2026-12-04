/- SPDX-License-Identifier: Apache-2.0
At the ordinal omega^(omega^3), a true countergraph forces a winning
six/five-cut inside game on every prescribed infinite numerical reservoir.
-/
import W19SixCutGraphWitness
import W19BuilderCaseComplete
namespace W19SixCutCountergraph
open Ordinal Set W19OmegaRows W19BuilderSpacedCopy W19OutsideGraph W19FamilyReduction
  W19ActualTraceCover W19UnmarkedInsideObstruction W19GlobalTurns W19LateBranchRules
  W19GamePrediction W19OutsideOrdinal W19CursorTransfer W19PlainFinish W19RememberedPlay W19ControlShape W19RecordedChoice
noncomputable section
local instance : LinearOrder N := levelOrder 3
local instance : WellFoundedLT N := levelWF 3

def Inside (G : SimpleGraph N) (e : N ↪o N) (H : Set ℕ) (floor : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, StrictMono f ∧ Set.range f ⊆ H ∧
    RootWin f (W19InsideSixCuts.Large (markedInside (G.comap (phys e)))) floor ∧
    ∃ t : Trace floor,G.Adj (phys e t.x) (phys e t.y) ∧ t.side=true ∧
      6≤t.leftEvents.count .cut ∧ 5≤t.rightEvents.count .cut

theorem refine {G : SimpleGraph N} (free : G.CliqueFree 3) {e : N ↪o N} {H : Set ℕ} {floor : ℕ}
    (old : W19BuilderCaseComplete.Inside G e H floor) : Inside G e H floor := by
  obtain ⟨f,hf,subset,win,_⟩ := old
  let g := G.comap (phys e)
  let v : W19GlobalTurns.V ↪ N := (valueEquiv 3).toEmbedding.trans e.toEmbedding
  have hg : g.CliqueFree 3 := free.comap (SimpleGraph.Embedding.comap v G).isContained
  let p := markCounts (root 2) []
  have weak : RootWin f (markedInside g) floor :=
    LabelledGame.outcomeTrue_mono (increasing (p.interleave p) floor) (fun _ h => h.1) f win
  obtain ⟨k,hk,winning,t,good,side,lh,rh⟩ :=
    W19SixCutGraphWitness.unavoidable g hg (markedInside g) (fun h => h.1) (fun _ _ _ _ _ h => h.1)
      f hf floor weak (fun _ h => h.2)
  exact ⟨f∘k,hf.comp hk,(fun _ ⟨a,ha⟩ => subset ⟨k a,ha⟩),winning,t,good.1,side,lh,rh⟩

theorem failure_iff :
    ¬OrdinalCardinalRamsey (rank 3) (rank 3) 3 ↔
    ∃ G : SimpleGraph N, G.CliqueFree 3 ∧
      (∀ I : Set N,G.IsIndepSet I → typeLT I≠rank 3) ∧
      ∃ e : N ↪o N, ∀ H : Set ℕ,H.Infinite → ∀ floor : ℕ,Inside G e H floor := by
  constructor
  · intro fail
    obtain ⟨G,free,no,e,wins⟩ := W19BuilderCaseComplete.failure_iff.mp fail
    exact ⟨G,free,no,e,fun H hh floor => refine free (wins H hh floor)⟩
  · rintro ⟨G,free,no,_⟩ yes
    have all := (W19OrdinalCoreNarrow.ordinalCardinalRamsey_nat_iff_on (rank 3) (rank 3) 3
      (level_type 3)).mp yes
    obtain ⟨I,ind,full⟩ := all G free
    exact no I ind full
end
end W19SixCutCountergraph
