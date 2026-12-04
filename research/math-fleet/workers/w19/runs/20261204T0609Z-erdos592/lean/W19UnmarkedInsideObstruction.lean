/- SPDX-License-Identifier: Apache-2.0
An original rank-three, unmarked graph win in either direction yields
one further winning inside game with both full count records and a genuine
history with at least five left and four right cuts.
-/
import W19OutsideOrdinal
import W19FiveCutGraphWitness
import W19EarlyFamilyFinish

namespace W19UnmarkedInsideObstruction
open W19PlainFinish W19CursorTransfer W19ControlShape W19RecordedChoice W19RememberedPlay
  W19GlobalTurns W19LateBranchRules W19FamilyReduction W19ActualTraceCover W19InsideFiveCuts

def markedInside (G : SimpleGraph V) : Pay V V :=
  W19OutsideGraph.wins G id true ∘ bothMap Prod.snd Prod.snd

theorem refine {G : SimpleGraph V} (free : G.CliqueFree 3) (f : ℕ→ℕ) (hf : StrictMono f)
    (floor : ℕ) (win : PairTurn f (W19OutsideGraph.edge G id) true (root 2) (root 2) floor) :
    ∃ h : ℕ → ℕ, StrictMono h ∧ RootWin (f∘h) (Large (markedInside G)) floor ∧
      ∃ t : Trace floor, G.Adj t.x t.y ∧ t.side=true ∧
        5 ≤ t.leftEvents.count .cut ∧ 4 ≤ t.rightEvents.count .cut := by
  obtain ⟨k,hk,inside⟩ := W19OutsideGraph.thinInside G free id f hf floor win
  let p := markCounts (root 2) []
  have same : PairTurn (f∘k) (W19OutsideGraph.wins G id true) true
      (sMap Prod.snd p) (sMap Prod.snd p) floor := by
    simpa only [p,W19EarlyFamilyFinish.forgetCounts] using inside
  have record : RootWin (f∘k) (markedInside G) floor :=
    (turnMap p p Prod.snd Prod.snd _ _ true floor).mpr same
  obtain ⟨l,hl,hwin,t,good,side,hL,hR⟩ := W19FiveCutGraphWitness.unavoidable G free (markedInside G)
    (fun h => h.1) (fun _ _ _ _ _ h => h.1) (f∘k) (hf.comp hk) floor record (fun _ h => h.2)
  exact ⟨k∘l,hk.comp hl,hwin,t,good.1,side,hL,hR⟩

/-- Specialization to the canonical carrier of the first unresolved
three-level ordinal, via the structural physical encoding. -/
theorem ordinal (G : SimpleGraph (W19OmegaRows.rank 3).ToType) (free : G.CliqueFree 3)
    (f : ℕ → ℕ) (hf : StrictMono f) (floor : ℕ)
    (win : PairTurn f (W19OutsideGraph.edge G (W19OutsideOrdinal.vertex 3)) true (root 2) (root 2) floor) :
    ∃ h : ℕ → ℕ, StrictMono h ∧
      RootWin (f∘h) (Large (markedInside (G.comap (W19OutsideOrdinal.vertex 3)))) floor ∧
      ∃ t : Trace floor, G.Adj (W19OutsideOrdinal.vertex 3 t.x) (W19OutsideOrdinal.vertex 3 t.y) ∧
        t.side=true ∧ 5 ≤ t.leftEvents.count .cut ∧ 4 ≤ t.rightEvents.count .cut := by
  let e := W19OutsideOrdinal.vertex 3
  have hg : (G.comap e).CliqueFree 3 := free.comap (SimpleGraph.Embedding.comap e.toEmbedding G).isContained
  have he : W19OutsideGraph.edge (G.comap e) id=W19OutsideGraph.edge G e := by
    funext w
    rcases w with _|⟨x,y,b⟩ <;> rfl
  exact refine hg f hf floor (he.symm ▸ win)

end W19UnmarkedInsideObstruction
