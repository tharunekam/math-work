/- SPDX-License-Identifier: Apache-2.0
Keep every numerical move of the six/five-cut physical witness on its
specified reservoir, together with the game, both endpoints and full records.
-/
import W19SixCutCountergraph
import W19SplitTracePrefix
namespace W19SixCutReservoir
open Ordinal Set W19PlainFinish W19CursorTransfer W19ControlShape W19MarkedCuts W19RecordedChoice
  W19WeaveTokens W19ShapeCodec W19GlobalTurns W19LateBranchRules W19FamilyReduction
  W19ActualTraceCover W19UnmarkedInsideObstruction W19BuilderSpacedCopy W19OmegaRows
noncomputable section
local instance : LinearOrder N := levelOrder 3
local instance : WellFoundedLT N := levelWF 3

theorem witness (P : Pay W19GlobalTurns.V W19GlobalTurns.V) (bad : ¬P none) (f : ℕ→ℕ)
    (floor : ℕ) (win : RootWin f P floor) :
    ∃ t : Trace floor,P t.label ∧ ∀ v∈t.allEvents.filterMap Event.number,v∈Set.range f := by
  let p := markCounts (root 2) []
  obtain ⟨z,s,good,fo,clock⟩ := W19SplitTracePrefix.finish f (increasing (p.interleave p) floor) P win
  rcases z with _|⟨⟨ls,x⟩,⟨rs,y⟩,b⟩
  · exact (bad good).elim
  obtain ⟨play,sort⟩ := W19SplitTracePrefix.unwrap _ floor fo
  obtain ⟨l,r,hl,hr,weave⟩ := W19SplitTracePrefix.readInterleave p p play
  obtain ⟨xl,el⟩ := readCountHistory (root 2) [] hl
  obtain ⟨yr,er⟩ := readCountHistory (root 2) [] hr
  change ls=l.filterMap countEvent at el
  change rs=r.filterMap countEvent at er
  subst ls rs
  exact ⟨⟨x,y,b,l,r,s,xl,yr,weave,sort⟩,good,clock⟩

def Inside (G : SimpleGraph N) (e : N ↪o N) (H : Set ℕ) (floor : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, StrictMono f ∧ Set.range f ⊆ H ∧
    RootWin f (W19InsideSixCuts.Large (markedInside (G.comap (phys e)))) floor ∧
    ∃ t : Trace floor,G.Adj (phys e t.x) (phys e t.y) ∧ t.side=true ∧
      6≤t.leftEvents.count .cut ∧ 5≤t.rightEvents.count .cut ∧
      ∀ v∈t.allEvents.filterMap Event.number,v∈Set.range f

theorem refine {G : SimpleGraph N} {e : N ↪o N} {H : Set ℕ} {floor : ℕ}
    (original : W19SixCutCountergraph.Inside G e H floor) : Inside G e H floor := by
  obtain ⟨f,hf,sub,win,_⟩ := original
  let P := W19InsideSixCuts.Large (markedInside (G.comap (phys e)))
  obtain ⟨t,ok,onClock⟩ := witness P (fun h => h.1.1) f floor win
  obtain ⟨l,r⟩ := W19InsideSixCuts.large_cuts t ok ok.1.2
  exact ⟨f,hf,sub,win,t,ok.1.1,ok.1.2,l,r,onClock⟩

theorem failure_iff :
    ¬OrdinalCardinalRamsey (rank 3) (rank 3) 3 ↔
    ∃ G : SimpleGraph N, G.CliqueFree 3 ∧
      (∀ I : Set N,G.IsIndepSet I → typeLT I≠rank 3) ∧
      ∃ e : N ↪o N, ∀ H : Set ℕ,H.Infinite → ∀ floor : ℕ,Inside G e H floor := by
  constructor
  · intro fail
    obtain ⟨G,free,no,e,wins⟩ := W19SixCutCountergraph.failure_iff.mp fail
    exact ⟨G,free,no,e,fun H hh floor => refine (wins H hh floor)⟩
  · rintro ⟨G,free,no,_⟩ yes
    have all := (W19OrdinalCoreNarrow.ordinalCardinalRamsey_nat_iff_on (rank 3) (rank 3) 3
      (level_type 3)).mp yes
    obtain ⟨I,ind,eq⟩ := all G free
    exact no I ind eq
end
end W19SixCutReservoir
