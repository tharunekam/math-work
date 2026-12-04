/- SPDX-License-Identifier: Apache-2.0 -/
import W19FiniteCutLift

namespace W19UnboundedInsideWitness
open Ordinal Set W19PlainFinish W19CursorTransfer W19ControlShape W19MarkedCuts W19RecordedChoice
  W19WeaveTokens W19ShapeCodec W19GlobalTurns W19LateBranchRules W19FamilyReduction W19GamePrediction
  W19ActualTraceCover W19UnmarkedInsideObstruction W19BuilderSpacedCopy W19OmegaRows
noncomputable section

local instance : LinearOrder N := levelOrder 3
local instance : WellFoundedLT N := levelWF 3

/-- One fixed win and one fixed range, chosen before the universally quantified cut bound. -/
def Inside (G : SimpleGraph N) (e : N ↪o N) (H : Set ℕ) (floor : ℕ) : Prop :=
  ∃ f : ℕ→ℕ, StrictMono f ∧ Set.range f⊆H ∧
    RootWin f (markedInside (G.comap (phys e))) floor ∧
    ∀ K : ℕ, ∃ t : Trace floor,G.Adj (phys e t.x) (phys e t.y) ∧
      W19FiniteCutLift.On t f ∧ t.side=true ∧
      K<t.leftEvents.count .cut ∧ K≤t.rightEvents.count .cut

theorem refine (cert : ∀ K,W19FiniteCutLift.Certificates K) {G : SimpleGraph N}
    (free : G.CliqueFree 3) {e : N ↪o N} {H : Set ℕ} {floor : ℕ}
    (old : W19SixCutReservoir.Inside G e H floor) : Inside G e H floor := by
  obtain ⟨f,hf,subset,win,_⟩ := old
  let g := G.comap (phys e)
  let P := markedInside g
  let v : W19GlobalTurns.V ↪ N := (W19OutsideOrdinal.valueEquiv 3).toEmbedding.trans e.toEmbedding
  have hg : g.CliqueFree 3 := free.comap (SimpleGraph.Embedding.comap v G).isContained
  have nt : ¬Triangle P := by
    rintro ⟨a,b,d,l,r,l',r',l'',r'',s,i,j,k⟩
    have ab : g.Adj a b := i.1
    have ad : g.Adj a d := j.1
    have bd : g.Adj b d := k.1
    exact g.isIndepSet_neighborSet_of_triangleFree hg a ab ad bd.ne bd
  let p := markCounts (root 2) []
  have w : RootWin f P floor := LabelledGame.outcomeTrue_mono (increasing (p.interleave p) floor)
    (fun _ ok => ok.1) f win
  refine ⟨f,hf,subset,w,?_⟩
  intro K
  obtain ⟨t,ok,clock,s,lc,rc⟩ := W19FiniteCutLift.unbounded cert P (fun h=>h.1) nt
    f hf floor w (fun _ h _ => h.2) K
  exact ⟨t,ok.1,clock,s,lc,rc⟩

/-- Uniform physical certificate coverage forces same-sequence unbounded finite witnesses
in every infinite reservoir of a genuine Ramsey counterexample. -/
theorem failure_iff (cert : ∀ K,W19FiniteCutLift.Certificates K) :
    ¬OrdinalCardinalRamsey (rank 3) (rank 3) 3 ↔
    ∃ G : SimpleGraph N,G.CliqueFree 3 ∧
      (∀ I : Set N,G.IsIndepSet I → typeLT I≠rank 3) ∧
      ∃ e : N ↪o N,∀ H : Set ℕ,H.Infinite → ∀ floor : ℕ,Inside G e H floor := by
  constructor
  · intro fail
    obtain ⟨G,free,no,e,w⟩ := W19SixCutReservoir.failure_iff.mp fail
    exact ⟨G,free,no,e,fun H hi floor => refine cert free (w H hi floor)⟩
  · rintro ⟨G,free,no,_⟩ yes
    obtain ⟨I,ind,full⟩ := (W19OrdinalCoreNarrow.ordinalCardinalRamsey_nat_iff_on (rank 3) (rank 3) 3
      (level_type 3)).mp yes G free
    exact no I ind full
end
end W19UnboundedInsideWitness
