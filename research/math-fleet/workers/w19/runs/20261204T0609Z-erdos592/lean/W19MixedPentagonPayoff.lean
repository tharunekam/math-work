/- SPDX-License-Identifier: Apache-2.0
Put the mixed-height inside win on the same full suborder whose edges have
a full set of opposite vertices of induced pentagons in the original graph.
-/
import W19LimitInsideReduction
import W19PentagonObstruction
namespace W19MixedPentagonPayoff
open Ordinal Set W19OmegaRows W19LimitInsideReduction W19LimitStagePairs W19OutsideGraph
  W19LateBranchRules W19GamePrediction W19PlainFinish W19CursorTransfer
noncomputable section

def linked (G : SimpleGraph Carrier) (S : Set Carrier) (u v : Carrier) : Prop :=
  G.Adj u v ∧ ∃ T⊆S,typeLT T=target ∧ ∀ y∈T,
    ∃ emb : (SimpleGraph.cycleGraph 5) ↪g G,emb 0=u ∧ emb 1=v ∧ emb 3=y ∧ Set.range emb⊆S

def payoff (G : SimpleGraph Carrier) (S : Set Carrier) (e : Carrier ↪o Carrier) :
    Option (Carrier×Carrier×Bool) → Prop
  | some (u,v,b) => b=true ∧ linked G S (e u) (e v)
  | none => False

theorem every_full_set (G : SimpleGraph Carrier) (free : G.CliqueFree 3) (S : Set Carrier)
    (full : typeLT S=target) (noCopy : ∀ I⊆S,G.IsIndepSet I → typeLT I≠target) :
    ∃ e : Carrier ↪o Carrier,Set.range e⊆S ∧
      ∀ H : Set ℕ,H.Infinite → ∀ floor : ℕ,∃ f : ℕ → ℕ,StrictMono f ∧ Set.range f⊆H ∧
        PairTurn f (payoff G S e) true rootChoice rootChoice floor ∧
        ∃ witness : PhysicalEdge (G.comap e) f floor,
          linked G S (e (pack witness.d witness.x)) (e (pack witness.e witness.y)) := by
  obtain ⟨W,sub,ws,wings⟩ := W19PentagonObstruction.pentagon_centers G free S full noCopy
  obtain ⟨j⟩ := type_le_iff'.mp (carrier_type.le.trans_eq ws.symm)
  let t : Carrier ↪o Carrier := OrderEmbedding.ofStrictMono (fun x => (j x).val)
    (fun _ _ lt => j.map_rel_iff.mpr lt)
  have wt (x : Carrier) : t x∈W := (j x).property
  have ft := free.comap (SimpleGraph.Embedding.comap t.toEmbedding G).isContained
  obtain ⟨v,_,rows⟩ := homogeneous_rows (G.comap t) ft
  let e := v.trans t
  have we (x : Carrier) : e x∈W := wt (v x)
  have tri := free.comap (SimpleGraph.Embedding.comap e.toEmbedding G).isContained
  have miss : ¬∃ I : Set Carrier,(G.comap e).IsIndepSet I ∧ typeLT I=target := by
    rintro ⟨I,ind,ii⟩
    obtain ⟨ie,oe⟩ := W19OrdinalCoreNarrow.independent_image_of_comap e G ind
    exact noCopy (e '' I) (fun _ ⟨w,_,eq⟩ => eq ▸ sub (we w)) ie (oe.trans ii)
  have link {u v : Carrier} (adj : (G.comap e).Adj u v) : linked G S (e u) (e v) :=
    ⟨adj,wings _ (we u) _ (we v) adj⟩
  refine ⟨e,?_,?_⟩
  · rintro _ ⟨w,rfl⟩; exact sub (we w)
  intro H inf floor
  obtain ⟨f,hf,inH,b,win⟩ := W19LimitBuilderCase.forced (G.comap e) rows miss H inf floor
  cases b with
  | false => exact (W19MixedOutsideTriangle.outsideExclusion _ tri f hf floor win).elim
  | true =>
    obtain ⟨edge'⟩ := physical _ f floor win
    have stronger : ∀ z,wins (G.comap e) id true z → payoff G S e z := by
      rintro (_|⟨x,y,b⟩) good
      · exact good.1.elim
      · exact ⟨good.2,link good.1⟩
    exact ⟨f,hf,inH,LabelledGame.outcomeTrue_mono _ stronger _ win,edge',link edge'.edge⟩

end
end W19MixedPentagonPayoff
