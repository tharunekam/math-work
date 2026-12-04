/- SPDX-License-Identifier: Apache-2.0
Conditional seven/six-cut lift at the first open three-core ordinal.
The input is one actual checked word per positive six/five pair. The
conclusion uses a single refined sequence for both the root win and all
numerical moves of its physical edge witness. No certificate hypothesis
appears inside the resulting graph predicate.
-/
import W19SevenCutCover
namespace W19SevenCutLift
open Ordinal Set W19PlainFinish W19CursorTransfer W19ControlShape W19MarkedCuts W19RecordedChoice
  W19WeaveTokens W19ShapeCodec W19GlobalTurns W19LateBranchRules W19FamilyReduction W19GamePrediction
  W19ActualTraceCover W19UnmarkedInsideObstruction W19BuilderSpacedCopy W19OmegaRows W19SevenCutCover
noncomputable section
local instance : LinearOrder N := levelOrder 3
local instance : WellFoundedLT N := levelWF 3

def Large (P : Pay W19GlobalTurns.V W19GlobalTurns.V) (z : Result) : Prop := W19InsideSixCuts.Large P z ∧ ¬Six z

theorem thin (c : Certificates) (P : Pay W19GlobalTurns.V W19GlobalTurns.V) (bad : ¬P none) (noTriangle : ¬Triangle P)
    (f : ℕ→ℕ) (hf : StrictMono f) (floor : ℕ) (win : RootWin f (W19InsideSixCuts.Large P) floor) :
    ∃ h : ℕ→ℕ,StrictMono h ∧ RootWin (f∘h) (Large P) floor := by
  have no : ¬Triangle (W19InsideSixCuts.Large P) := by
    rintro ⟨a,b,d,l,r,l',r',l'',r'',s,i,j,k⟩
    exact noTriangle ⟨a,b,d,l,r,l',r',l'',r'',s,i.1,j.1,k.1⟩
  obtain ⟨h,hh,w⟩ := W19FiniteAvoidance.avoid (entries c) (checked c) (W19InsideSixCuts.Large P)
    (fun h=>bad h.1) no f hf floor win
  let p := markCounts (root 2) []
  refine ⟨h,hh,LabelledGame.outcomeTrue_mono (increasing (p.interleave p) floor) ?_ (f∘h) w⟩
  intro z ok
  refine ⟨ok.1,?_⟩
  intro six
  obtain ⟨e,he,hit⟩ := covered c six
  exact ok.2 e he hit

theorem large_cuts {floor : ℕ} {P : Pay W19GlobalTurns.V W19GlobalTurns.V} (t : Trace floor) (ok : Large P t.label)
    (inside : t.side=true) : 7≤t.leftEvents.count .cut ∧ 6≤t.rightEvents.count .cut := by
  have low := (W19InsideSixCuts.large_cuts t ok.1 inside).1
  have bal := W19ActualCutBalance.inside t inside
  have skip : t.leftEvents.count .cut≠6 := fun six=>ok.2 (of_trace t inside six)
  omega

def Inside (G : SimpleGraph N) (e : N ↪o N) (H : Set ℕ) (floor : ℕ) : Prop :=
  ∃ f : ℕ→ℕ,StrictMono f ∧ Set.range f⊆H ∧
    RootWin f (Large (markedInside (G.comap (phys e)))) floor ∧
    ∃ t : Trace floor,G.Adj (phys e t.x) (phys e t.y) ∧ t.side=true ∧
      7≤t.leftEvents.count .cut ∧ 6≤t.rightEvents.count .cut ∧
      ∀ v∈t.allEvents.filterMap Event.number,v∈Set.range f

theorem refine (c : Certificates) {G : SimpleGraph N} (free : G.CliqueFree 3) {e : N ↪o N}
    {H : Set ℕ} {floor : ℕ} (old : W19SixCutReservoir.Inside G e H floor) : Inside G e H floor := by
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
  obtain ⟨h,hh,w⟩ := thin c P (fun h=>h.1) nt f hf floor win
  obtain ⟨t,ok,clock⟩ := W19SixCutReservoir.witness (Large P) (fun h=>h.1.1.1) (f∘h) floor w
  have side : t.side=true := ok.1.1.2
  obtain ⟨lc,rc⟩ := large_cuts t ok side
  exact ⟨f∘h,hf.comp hh,(fun _ ⟨i,hi⟩=>subset ⟨h i,hi⟩),w,t,ok.1.1.1,side,lc,rc,clock⟩

/-- The sole premise is the uniform six/five physical-certificate
existence statement. No certificate file, additional bound, or oracle is assumed. -/
theorem failure_iff (c : Certificates) :
    ¬OrdinalCardinalRamsey (rank 3) (rank 3) 3 ↔
    ∃ G : SimpleGraph N,G.CliqueFree 3 ∧
      (∀ I : Set N,G.IsIndepSet I → typeLT I≠rank 3) ∧
      ∃ e : N ↪o N,∀ H : Set ℕ,H.Infinite → ∀ floor : ℕ,Inside G e H floor := by
  constructor
  · intro fail
    obtain ⟨G,free,no,e,w⟩ := W19SixCutReservoir.failure_iff.mp fail
    exact ⟨G,free,no,e,fun H hi floor=>refine c free (w H hi floor)⟩
  · rintro ⟨G,free,no,_⟩ yes
    obtain ⟨I,ind,full⟩ := (W19OrdinalCoreNarrow.ordinalCardinalRamsey_nat_iff_on (rank 3) (rank 3) 3
      (level_type 3)).mp yes G free
    exact no I ind full

end
end W19SevenCutLift
