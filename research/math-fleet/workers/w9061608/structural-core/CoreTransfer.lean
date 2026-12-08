import EmbeddedCore
import LongestGeometry

namespace W9061608.StructuralCore
open SimpleGraph W402.LongestPath W9061608.GraphResolution.LongestGeometry

theorem dyadic_of_bounded_paths (bound : Nat)
    (obstructions : ∀ n, 3 ≤ n → n ≤ bound → LongestObstruction n)
    {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V)
    (many : 3 ≤ Fintype.card V) (few : M.card ≤ 2) (floor : ∀ v, 2 ≤ G.degree v)
    (ordinary : ∀ v ∉ M, 3 ≤ G.degree v)
    (paths : ∀ ys : List V, ys.Nodup → ys.IsChain G.Adj → ys.length ≤ bound) :
    ∃ exponent : Nat, 2 ≤ exponent ∧ cycleGraph (2^exponent) ⊑ G := by
  classical
  obtain ⟨X,fx,K,dk,a,b,⟨copy⟩,_,_,_,floorK,except,separated,near,indep⟩ :=
    embedded_core G M many few floor ordinary
  letI : Fintype X := fx
  letI : DecidableRel K.Adj := dk
  obtain ⟨xs,longest⟩ := exists_longest K.Adj
  have enough : 1 < (K.neighborFinset a).card := by
    rw [card_neighborFinset_eq_degree]
    have minimum := floorK a
    omega
  obtain ⟨p,hp,q,hq,distinct⟩ := Finset.one_lt_card.mp enough
  have ap := (K.mem_neighborFinset _ _).mp hp
  have aq := (K.mem_neighborFinset _ _).mp hq
  have simple : [p,a,q].Nodup := by simp [ap.ne.symm,aq.ne,distinct]
  have chain : [p,a,q].IsChain K.Adj := List.isChain_cons_cons.mpr ⟨ap.symm,List.isChain_pair.mpr aq⟩
  have lower : 3 ≤ xs.length := longest.maximal [p,a,q] simple chain
  have mapped : (xs.map copy.toEmbedding).IsChain G.Adj :=
    (List.isChain_map _).mpr (longest.chain.imp (fun _ _ edge => copy.toHom.map_adj edge))
  have upper : xs.length ≤ bound := by
    simpa only [List.length_map] using paths (xs.map copy.toEmbedding)
      (List.Nodup.map copy.toEmbedding.injective longest.simple) mapped
  obtain ⟨e,lo,cycle⟩ := force_cycle K a b xs longest (obstructions _ lower upper)
    floorK except separated near indep
  exact ⟨e,lo,cycle.trans ⟨copy⟩⟩

end W9061608.StructuralCore
