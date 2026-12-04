/- SPDX-License-Identifier: Apache-2.0
Every full suborder in a countergraph contains a single edge over which
the opposite vertices of induced pentagons carry arbitrarily large
ordered induced bicliques. All witnesses live in the original suborder.
-/
import W19PrincipalPentagons
import W19PrincipalBicliques
namespace W19PrincipalPatterns
open Ordinal Set
open scoped SimpleGraph
noncomputable section

theorem anchored {V : Type} [LinearOrder V] [WellFoundedLT V] [Countable V] [Nonempty V]
    {γ : Ordinal.{0}} (nonzero : γ≠0) (hV : typeLT V=ω^(ω^γ))
    (G : SimpleGraph V) (free : G.CliqueFree 3) (S : Set V) (full : typeLT S=typeLT V)
    (no : ∀ I⊆S,G.IsIndepSet I → typeLT I≠typeLT V) :
    ∃ u∈S,∃ v∈S,G.Adj u v ∧ ∀ (k : ℕ) (β : Ordinal.{0}), β<typeLT V →
      ∃ e : completeBipartiteGraph (Fin k) β.ToType ↪g G,
        Set.range e⊆S ∧ StrictMono (fun x : β.ToType => e (Sum.inr x)) ∧
        ∀ z, ∃ f : (SimpleGraph.cycleGraph 5) ↪g G,
          f 0=u ∧ f 1=v ∧ f 3=e z ∧ Set.range f⊆S := by
  classical
  obtain ⟨W,ws,hw,all⟩ := W19PrincipalPentagons.centers nonzero hV G free S full no
  have edge : ∃ u∈W,∃ v∈W,G.Adj u v := by
    by_contra! missing
    exact no W ws (fun u hu v hv _ => missing u hu v hv) hw
  obtain ⟨u,hu,v,hv,adj⟩ := edge
  obtain ⟨T,ts,ht,opp⟩ := all u hu v hv adj
  refine ⟨u,ws hu,v,ws hv,adj,?_⟩
  intro k β small
  obtain ⟨e,inT,incr⟩ := W19PrincipalBicliques.embed G free T k β
    (W19PrincipalCommonRanks.all_arities nonzero hV (k+1) G T ht.ge (fun I sub => no I (sub.trans ts)) β small)
  exact ⟨e,inT.trans ts,incr,fun z => opp _ (inT (Set.mem_range_self z))⟩

theorem height_three {V : Type} [LinearOrder V] [WellFoundedLT V] [Countable V] [Nonempty V]
    (hV : typeLT V=ω^(ω^(3:Ordinal.{0}))) (G : SimpleGraph V) (free : G.CliqueFree 3)
    (S : Set V) (full : typeLT S=typeLT V)
    (noFive : ¬∃ e : (SimpleGraph.cycleGraph 5) ↪g G,Set.range e⊆S) :
    ∃ I⊆S,G.IsIndepSet I ∧ typeLT I=ω^(ω^(3:Ordinal.{0})) := by
  obtain ⟨I,sub,ind,eq⟩ := W19PrincipalPentagons.independent (by norm_num) hV G free S full noFive
  exact ⟨I,sub,ind,eq.trans hV⟩
end
end W19PrincipalPatterns
