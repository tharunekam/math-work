/- SPDX-License-Identifier: Apache-2.0
Triangle-free countergraphs on any countable nonzero principal exponent
must realize induced pentagons over a full-order set of opposite vertices.
-/
import W19PrincipalResidual
import W19PentagonGeometry
namespace W19PrincipalPentagons
open Ordinal Set W19PrincipalResidual
universe u
noncomputable section
theorem centers {V : Type u} [LinearOrder V] [WellFoundedLT V] [Countable V] [Nonempty V]
    {γ : Ordinal.{u}} (nonzero : γ≠0) (hV : typeLT V=ω^(ω^γ)) (g : SimpleGraph V) (triangleFree : g.CliqueFree 3)
    (S : Set V) (hS : typeLT S = typeLT V)
    (noFull : ∀ I ⊆ S, g.IsIndepSet I → typeLT I ≠ typeLT V) :
    ∃ W ⊆ S, typeLT W = typeLT V ∧
      ∀ v ∈ W, ∀ w ∈ W, g.Adj v w →
        ∃ T ⊆ S, typeLT T = typeLT V ∧ ∀ y ∈ T,
          ∃ f : (SimpleGraph.cycleGraph 5) ↪g g, f 0 = v ∧ f 1 = w ∧ f 3 = y ∧ Set.range f ⊆ S := by
  classical
  obtain ⟨R,hRS,hR,n,hn,stop⟩ := localize hV g S hS noFull
  have small := low_small nonzero hV hn g R (fun I hi => noFull I (hi.trans hRS))
  let W := R \ (R \ high g R n)
  have hW := W19NeighborhoodPruning.delete_small hV R (hR.trans hV) _ (small.trans_eq hV)
  have good {v : V} (hv : v ∈ W) : n ≤ typeLT ((R ∩ g.neighborSet v : Set V)) := by
    by_contra hn
    exact hv.2 ⟨hv.1,fun hg => hn hg.2⟩
  have antiSmall {v : V} (hv : v ∈ W) :
      typeLT (residual g R ((R ∩ g.neighborSet v : Set V))) < typeLT V :=
    stop _ inter_subset_left (fun _ hx _ hy hne =>
      g.isIndepSet_neighborSet_of_triangleFree triangleFree v hx.2 hy.2 hne) (good hv)
  have two {v y : V} (hy : y ∈ R) (bad : y ∉ residual g R ((R ∩ g.neighborSet v : Set V))) :
      ∃ z ∈ R, g.Adj v z ∧ g.Adj z y := by
    by_contra! no
    exact bad ⟨hy, fun z hz => no z hz.1 hz.2⟩
  refine ⟨W,fun _ h => hRS h.1,hW.trans hV.symm,?_⟩
  intro v hv w hw vw
  let T := (R \ residual g R ((R ∩ g.neighborSet v : Set V))) \ residual g R ((R ∩ g.neighborSet w : Set V))
  have hT := W19NeighborhoodPruning.delete_small hV _
    (W19NeighborhoodPruning.delete_small hV R (hR.trans hV) _ ((antiSmall hv).trans_eq hV)) _ ((antiSmall hw).trans_eq hV)
  refine ⟨T,fun _ h => hRS h.1.1,hT.trans hV.symm,?_⟩
  intro y hy
  obtain ⟨a,ha,va,ay⟩ := two hy.1.1 hy.1.2
  obtain ⟨b,hb,wb,by'⟩ := two hy.1.1 hy.2
  obtain ⟨f,h0,h1,h2,h3,h4⟩ := W19PentagonGeometry.closed_walk g triangleFree vw wb by' ay.symm va.symm
  refine ⟨f,h0,h1,h3,?_⟩
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact h0 ▸ hRS hv.1
  · exact h1 ▸ hRS hw.1
  · exact h2 ▸ hRS hb
  · exact h3 ▸ hRS hy.1.1
  · exact h4 ▸ hRS ha

theorem independent {V : Type u} [LinearOrder V] [WellFoundedLT V] [Countable V] [Nonempty V]
    {γ : Ordinal.{u}} (nonzero : γ≠0) (hV : typeLT V=ω^(ω^γ))
    (G : SimpleGraph V) (free : G.CliqueFree 3) (S : Set V) (full : typeLT S=typeLT V)
    (noFive : ¬∃ e : (SimpleGraph.cycleGraph 5) ↪g G,Set.range e⊆S) :
    ∃ I⊆S,G.IsIndepSet I ∧ typeLT I=typeLT V := by
  by_contra! no
  obtain ⟨W,sub,ord,edges⟩ := centers nonzero hV G free S full no
  apply no W sub _ ord
  intro a ha b hb _ adj
  obtain ⟨T,_,ht,opp⟩ := edges a ha b hb adj
  obtain ⟨y⟩ : Nonempty T := (type_ne_zero_iff_nonempty (r := LT.lt)).mp
    (by rw [ht,hV]; exact opow_ne_zero _ omega0_ne_zero)
  obtain ⟨e,_,_,_,inside⟩ := opp y.val y.property
  exact noFive ⟨e,inside⟩
end
end W19PrincipalPentagons
