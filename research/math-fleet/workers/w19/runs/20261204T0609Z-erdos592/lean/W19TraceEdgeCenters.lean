/- SPDX-License-Identifier: Apache-2.0 -/
import W19SevenCutCountergraph
import W19InducedHexagons

namespace W19TraceEdgeCenters

open Ordinal Set W19OmegaRows W19BuilderSpacedCopy W19ActualTraceCover W19FamilyReduction
  W19UnmarkedInsideObstruction W19ShapeCodec W19WeaveTokens W19MarkedCuts
noncomputable section

local instance : LinearOrder N := levelOrder 3
local instance : WellFoundedLT N := levelWF 3

variable {A : Type} [LinearOrder A] [WellFoundedLT A] [Countable A] [Nonempty A]

/-- Physical value in the prescribed ordered carrier. -/
def point (e : N ↪o A) (v : W19GlobalTurns.V) := e (W19OutsideOrdinal.valueEquiv 3 v)

/-- Each point of the indicated full set is the opposite point of an induced pentagon
anchored at the ordered endpoints of this very trace. A hexagon lies within those points. -/
def Opposites (G : SimpleGraph A) (S : Set A) (a b : A) : Prop :=
  ∃ T⊆S,typeLT T=rank 3 ∧
    (∀ y∈T,∃ p : (SimpleGraph.cycleGraph 5) ↪g G,
      p 0=a ∧ p 1=b ∧ p 3=y ∧ Set.range p⊆S) ∧
    ∃ q : (SimpleGraph.cycleGraph 6) ↪g G,Set.range q⊆T

def Seven (G : SimpleGraph A) (e : N ↪o A) :=
  W19SevenCutLift.Large (markedInside (G.comap (point e)))

theorem selected (hA : typeLT A=rank 3) (G : SimpleGraph A) (free : G.CliqueFree 3)
    (S : Set A) (full : typeLT S=rank 3)
    (no : ∀ I⊆S,G.IsIndepSet I → typeLT I≠rank 3) :
    ∃ W⊆S,typeLT W=rank 3 ∧ ∃ e : N ↪o A,Set.range e⊆W ∧
      ∀ H : Set ℕ,H.Infinite → ∀ floor : ℕ,∃ f : ℕ→ℕ,StrictMono f ∧ Set.range f⊆H ∧
      RootWin f (Seven G e) floor ∧ ∃ t : Trace floor,
        Seven G e t.label ∧ G.Adj (point e t.x) (point e t.y) ∧
        t.side=true ∧ 7≤t.leftEvents.count .cut ∧ 6≤t.rightEvents.count .cut ∧
        (∀ v∈t.allEvents.filterMap Event.number,v∈Set.range f) ∧
        Opposites G S (point e t.x) (point e t.y) := by
  classical
  have localNo : ∀ I⊆S,G.IsIndepSet I → typeLT I≠typeLT A :=
    fun I iS ind eq => no I iS ind (eq.trans hA)
  obtain ⟨W,wS,wA,centers⟩ := W19PrincipalPentagons.centers (γ:=3) (by norm_num) hA
    G free S (full.trans hA.symm) localNo
  have ord : typeLT N=typeLT W := (level_type 3).trans (wA.trans hA).symm
  let iso : N ≃o W := OrderIso.ofRelIsoLT (Ordinal.type_eq.mp ord).some
  let into : N ↪o A := iso.toOrderEmbedding.trans (OrderEmbedding.subtype (·∈W))
  have inW (a : N) : into a∈W := (iso a).property
  let g := G.comap into
  have fg : g.CliqueFree 3 := free.comap (SimpleGraph.Embedding.comap into.toEmbedding G).isContained
  have noPull : ¬∃ I : Set N,g.IsIndepSet I ∧ typeLT I=rank 3 := by
    rintro ⟨I,ind,eq⟩
    obtain ⟨mapped,order⟩ := W19OrdinalCoreNarrow.independent_image_of_comap into G ind
    apply no (into '' I) _ mapped (order.trans eq)
    rintro _ ⟨a,_,rfl⟩
    exact wS (inW a)
  obtain ⟨inner,play⟩ := W19BuilderCaseComplete.alternative g fg
  let e := inner.trans into
  have eW (v : N) : e v∈W := inW (inner v)
  refine ⟨W,wS,wA.trans hA,e,?_,?_⟩
  · rintro _ ⟨v,rfl⟩
    exact eW v
  intro H inf floor
  have five := (play H inf floor).resolve_left noPull
  have six := W19SixCutReservoir.refine (W19SixCutCountergraph.refine fg five)
  obtain ⟨f,hf,sub,win,_⟩ := W19SevenCutLift.refine W19SevenCutCountergraph.certificates fg six
  have actualWin : RootWin f (Seven G e) floor := win
  obtain ⟨t,accepted,clock⟩ := W19SixCutReservoir.witness (Seven G e) (fun z=>z.1.1.1) f floor actualWin
  have adj : G.Adj (point e t.x) (point e t.y) := accepted.1.1.1
  have side : t.side=true := accepted.1.1.2
  obtain ⟨lc,rc⟩ := W19SevenCutLift.large_cuts t accepted side
  obtain ⟨T,tS,tA,opposites⟩ := centers (point e t.x) (eW _) (point e t.y) (eW _) adj
  obtain ⟨q,hq⟩ := W19InducedHexagons.pattern (γ:=3) (by norm_num) hA G free T tA
    (fun I is => localNo I (is.trans tS))
  exact ⟨f,hf,sub,actualWin,t,accepted,adj,side,lc,rc,clock,T,tS,tA.trans hA,opposites,q,hq⟩

end
end W19TraceEdgeCenters
