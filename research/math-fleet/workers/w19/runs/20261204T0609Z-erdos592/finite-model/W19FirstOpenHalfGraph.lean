/- SPDX-License-Identifier: Apache-2.0 -/
import W19Erdos592HalfGraph
import W19TraceEdgeCenters

namespace W19FirstOpenHalfGraph
open Ordinal Set W19OmegaRows W19BuilderSpacedCopy W19ActualTraceCover W19FamilyReduction
  W19UnmarkedInsideObstruction W19ShapeCodec W19WeaveTokens W19MarkedCuts W19TraceEdgeCenters
  W19InducedHalfGraph
noncomputable section
local instance : LinearOrder N := levelOrder 3
local instance : WellFoundedLT N := levelWF 3

variable {A : Type} [LinearOrder A] [WellFoundedLT A] [Countable A] [Nonempty A]

/-- On every prescribed reservoir and at every floor, a seven/six-cut
physical trace has a full set of opposite vertices for its ordered edge.
Both the induced hexagon and the induced infinite ladder lie in this set. -/
def Anchored (G : SimpleGraph A) (S : Set A) : Prop :=
  ∃ W⊆S,typeLT W=rank 3 ∧ ∃ e : N ↪o A,Set.range e⊆W ∧
    ∀ H : Set ℕ,H.Infinite → ∀ floor : ℕ,∃ f : ℕ→ℕ,StrictMono f ∧ Set.range f⊆H ∧
      RootWin f (Seven G e) floor ∧ ∃ t : Trace floor,
        Seven G e t.label ∧ G.Adj (point e t.x) (point e t.y) ∧
        t.side=true ∧ 7≤t.leftEvents.count .cut ∧ 6≤t.rightEvents.count .cut ∧
        (∀ v∈t.allEvents.filterMap Event.number,v∈Set.range f) ∧
        ∃ T⊆S,typeLT T=rank 3 ∧
          (∀ y∈T,∃ p : (SimpleGraph.cycleGraph 5) ↪g G,
            p 0=point e t.x ∧ p 1=point e t.y ∧ p 3=y ∧ Set.range p⊆S) ∧
          (∃ q : (SimpleGraph.cycleGraph 6) ↪g G,Set.range q⊆T) ∧
          Nonempty (ladder ↪g G.induce T)

theorem joint (hA : typeLT A=rank 3) (G : SimpleGraph A) (free : G.CliqueFree 3)
    (S : Set A) (full : typeLT S=rank 3)
    (no : ∀ I⊆S,G.IsIndepSet I → typeLT I≠rank 3) : Anchored G S := by
  obtain ⟨W,wS,wFull,e,eW,run⟩ := selected hA G free S full no
  refine ⟨W,wS,wFull,e,eW,?_⟩
  intro H inf floor
  obtain ⟨f,hf,sub,win,t,ok,edge,side,lc,rc,clock,T,tS,tFull,pent,hex⟩ := run H inf floor
  have hc := (W19OrdinalFrontier.countable_omega_power_iff (3 : Ordinal.{0})).mpr (by simp)
  have tf : (G.induce T).CliqueFree 3 := free.comap (SimpleGraph.Embedding.induce T).isContained
  have ladder := (W19Erdos592HalfGraph.alternative _ hc G T tf tFull.ge).resolve_left
    (fun ⟨I,iT,ind,eq⟩ => no I (iT.trans tS) ind eq)
  exact ⟨f,hf,sub,win,t,ok,edge,side,lc,rc,clock,T,tS,tFull,pent,hex,ladder⟩

/-- Failure at the first open exponent is equivalent to the existence of
one graph exhibiting the joint trace and induced patterns on every full suborder. -/
theorem firstOpen_iff : ¬OrdinalCardinalRamsey (rank 3) (rank 3) 3 ↔
    ∃ G : SimpleGraph N,G.CliqueFree 3 ∧ ∀ S : Set N,typeLT S=rank 3 → Anchored G S := by
  have on := W19OrdinalCoreNarrow.ordinalCardinalRamsey_nat_iff_on (rank 3) (rank 3) 3 (level_type 3)
  norm_num at on
  rw [on]
  constructor
  · intro fail
    obtain ⟨G,miss⟩ := Classical.not_forall.mp fail
    obtain ⟨free,no⟩ := Classical.not_imp.mp miss
    exact ⟨G,free,fun S full => joint (level_type 3) G free S full
      (fun I _ ind eq => no ⟨I,ind,eq⟩)⟩
  · rintro ⟨G,free,all⟩ win
    obtain ⟨I,ind,full⟩ := win G free
    obtain ⟨W,wI,_,e,eW,run⟩ := all I full
    obtain ⟨_,_,_,_,t,_,edge,_⟩ := run Set.univ Set.infinite_univ 0
    have within (v : W19GlobalTurns.V) : point e v∈I := wI (eW ⟨_,rfl⟩)
    exact ind (within t.x) (within t.y) edge.ne edge

end
end W19FirstOpenHalfGraph
