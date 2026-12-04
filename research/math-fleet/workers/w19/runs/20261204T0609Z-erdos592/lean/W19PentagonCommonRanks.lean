/- SPDX-License-Identifier: Apache-2.0
For a single mixed-game pentagon edge, its opposite vertices carry
induced complete bipartite graphs with right side of arbitrarily large
proper order type. Each opposite vertex retains a pentagon in the
original ambient suborder, with fresh interior vertices.
-/
import W19UniformCodegree
import W19PentagonFreshInteriors
namespace W19PentagonCommonRanks
open Ordinal Set W19OmegaRows W19MixedPentagonPayoff W19LimitInsideReduction
  W19LimitStagePairs W19OutsideGraph W19GamePrediction W19PlainFinish W19CursorTransfer
noncomputable section

def rich (G : SimpleGraph Carrier) (S : Set Carrier) (u v : Carrier) : Prop :=
  ∀ θ : Ordinal.{0}, θ<target → ∀ bad : List Carrier,
    ∃ a∈S, ∃ b∈S, a≠b ∧ ¬G.Adj a b ∧ ∃ T⊆S, θ<typeLT T ∧ G.IsIndepSet T ∧
      ∀ y∈T, G.Adj a y ∧ G.Adj b y ∧ (∀ w∈bad,¬G.Adj w y) ∧
        ∃ e : (SimpleGraph.cycleGraph 5) ↪g G, e 0=u ∧ e 1=v ∧ e 3=y ∧
          Set.range e⊆S ∧ e 2∉bad ∧ e 3∉bad ∧ e 4∉bad

theorem edge {G : SimpleGraph Carrier} (free : G.CliqueFree 3) {S : Set Carrier}
    (noCopy : ∀ I⊆S,G.IsIndepSet I → typeLT I≠target) {u v : Carrier}
    (witness : linked G S u v) : rich G S u v := by
  intro θ small bad
  obtain ⟨U,sub,full,inside⟩ := W19PentagonFreshInteriors.fresh G free noCopy witness bad
  obtain ⟨I,isu,ind,ht⟩|⟨a,ha,b,hb,ne,big⟩ :=
    W19UniformCodegree.local_alternative G U full.ge θ small
  · exact (noCopy I (isu.trans sub) ind ht).elim
  let T := U ∩ G.commonNeighbors a b
  have ex : T.Nonempty := by
    by_contra! h
    have z : typeLT T=0 := by simp [h]
    exact (not_lt_of_ge (show 0 ≤ θ from bot_le)) (z ▸ big)
  obtain ⟨z,hz⟩ := ex
  have noedge : ¬G.Adj a b :=
    G.isIndepSet_neighborSet_of_triangleFree free z hz.2.1.symm hz.2.2.symm ne
  refine ⟨a,sub ha,b,sub hb,ne,noedge,T,(fun _ h => sub h.1),big,?_,?_⟩
  · intro x hx y hy xy
    exact G.isIndepSet_neighborSet_of_triangleFree free a hx.2.1 hy.2.1 xy
  · intro y hy
    exact ⟨hy.2.1,hy.2.2,inside y hy.1⟩

theorem game (G : SimpleGraph Carrier) (free : G.CliqueFree 3) (S : Set Carrier)
    (full : typeLT S=target) (noCopy : ∀ I⊆S,G.IsIndepSet I → typeLT I≠target) :
    ∃ e : Carrier ↪o Carrier,Set.range e⊆S ∧
      ∀ H : Set ℕ,H.Infinite → ∀ floor : ℕ,∃ f : ℕ → ℕ,StrictMono f ∧ Set.range f⊆H ∧
        PairTurn f (payoff G S e) true rootChoice rootChoice floor ∧
        ∃ z : PhysicalEdge (G.comap e) f floor, rich G S (e (pack z.d z.x)) (e (pack z.e z.y)) := by
  obtain ⟨e,sub,all⟩ := every_full_set G free S full noCopy
  refine ⟨e,sub,?_⟩
  intro H h floor
  obtain ⟨f,hf,inside,win,z,linked⟩ := all H h floor
  exact ⟨f,hf,inside,win,z,edge free noCopy linked⟩
end
end W19PentagonCommonRanks
