import W868Draft.NineCoverReduction
import W868Draft.IndependentDeletion
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.EquivFin

namespace W868.NineCover

open SimpleGraph
open scoped BigOperators

def Admissible (K : SimpleGraph (Fin 9)) (N : Finset (Fin 9)) : Prop :=
  ∀ i ∈ N, ∀ j ∈ N, ∀ k ∈ N, K.Adj i j → K.Adj i k → K.Adj j k → False

/-- The exact finite problem consumed by the catalogue search. Every list
entry is one independent attachment; its cardinal is the number of edges
charged for that vertex. Repeated neighbourhoods are allowed. -/
def PositiveNine : Prop :=
  ∀ (K : SimpleGraph (Fin 9)) (L : List (Finset (Fin 9))), K.CliqueFree 4 →
    (∀ N ∈ L, Admissible K N) → Nat.card K.edgeSet + (L.map Finset.card).sum ≤ 28 →
    ∃ f : Fin 9 → Fin 4, (∀ i j, K.Adj i j → f i ≠ f j) ∧
      ∀ N ∈ L, ∃ c : Fin 4, ∀ i ∈ N, f i ≠ c

private theorem forbidden {X : Type*} (G : SimpleGraph X) (free : G.CliqueFree 4)
    (a b c d : X) (ab : G.Adj a b) (ac : G.Adj a c) (ad : G.Adj a d)
    (bc : G.Adj b c) (bd : G.Adj b d) (cd : G.Adj c d) : False := by
  let f : Fin 4 → X := ![a,b,c,d]
  have linked (i j : Fin 4) (ne : i≠j) : G.Adj (f i) (f j) := by
    fin_cases i <;> fin_cases j <;> simp_all [f,SimpleGraph.adj_comm]
  let hom : completeGraph (Fin 4) →g G := ⟨f,fun h => linked _ _ h⟩
  have inj : Function.Injective f := fun i j eq => Classical.byContradiction
    (fun ne => (linked i j ne).ne eq)
  exact ((not_cliqueFree_iff_top_isContained 4).mpr ⟨hom.toCopy inj⟩) free

theorem colour_of_positive_nine (verified : PositiveNine) {X : Type*} [Fintype X]
    (G : SimpleGraph X) (free : G.CliqueFree 4) (cap : Nat.card G.edgeSet≤28)
    (covered : HasCover G 9) : G.Colorable 4 := by
  classical
  obtain ⟨C,small,cover⟩ := covered
  let D := Cᶜ
  have outside (a : D) : a.val ∉ C := Finset.mem_compl.mp a.property
  let H := G.induce (C : Set X)
  let idx : C ↪ Fin 9 := (Fintype.equivFin C).toEmbedding.trans (Fin.castLEEmb (by simpa using small))
  let K := H.map idx
  have rel (i j : C) : K.Adj (idx i) (idx j) ↔ G.Adj i.val j.val := SimpleGraph.map_adj_apply
  have clear : K.CliqueFree 4 := by
    intro T cl
    obtain ⟨U,hu,_⟩ := (SimpleGraph.isNClique_map_iff (by decide : 1<4)).mp cl
    exact ((G.cliqueFree_induce_iff _ _).mpr free.cliqueFreeOn) U hu
  let endpoints (a : D) : G.neighborSet a.val ↪ C :=
    ⟨fun w => ⟨w.val,(cover a.val w.val w.property).resolve_left (outside a)⟩,
     fun u v h => Subtype.ext (show u.val=v.val from congrArg (fun t : C => t.val) h)⟩
  let into (a : D) := (endpoints a).trans idx
  let N (a : D) : Finset (Fin 9) := Finset.univ.map (into a)
  let L := (Finset.univ : Finset D).toList.map N
  have listed (a : D) : N a ∈ L := List.mem_map.mpr ⟨a,Finset.mem_toList.mpr (Finset.mem_univ a),rfl⟩
  have count (a : D) : (N a).card = G.degree a.val := by
    simp only [N,Finset.card_map,Finset.card_univ,G.card_neighborSet_eq_degree]
  have incidence : (L.map Finset.card).sum = D.sum (fun x => G.degree x) := by
    simp only [L,List.map_map,Finset.sum_map_toList,Function.comp_def,count]
    exact Finset.sum_coe_sort D (fun x => G.degree x)
  have independent : ∀ a ∈ D, ∀ b ∈ D, ¬G.Adj a b := by
    intro a ha b hb ab
    exact (cover a b ab).elim (Finset.mem_compl.mp ha) (Finset.mem_compl.mp hb)
  have edgeBudget := W868.IndependentDeletion.edge_budget G D independent
  have sameSet : (D : Set X)ᶜ = (C : Set X) := by
    ext x
    simp [D]
  have sameNat := congrArg (fun S : Set X => Nat.card (G.induce S).edgeSet) sameSet
  have sameEdges : (G.induce (D : Set X)ᶜ).edgeFinset.card = H.edgeFinset.card := by
    simpa only [Nat.card_eq_fintype_card,SimpleGraph.card_edgeSet,H] using sameNat
  have standard : D.sum (fun x => G.degree x) + H.edgeFinset.card ≤ G.edgeFinset.card := by
    rw [←sameEdges]
    exact edgeBudget
  have charged : Nat.card K.edgeSet + (L.map Finset.card).sum ≤ 28 := by
    have ek : Nat.card K.edgeSet = H.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card,K.card_edgeSet]
      exact SimpleGraph.card_edgeFinset_map idx H
    have size : G.edgeFinset.card≤28 := by simpa only [Nat.card_eq_fintype_card,G.card_edgeSet] using cap
    rw [ek,incidence]
    omega
  have good (M : Finset (Fin 9)) (hm : M ∈ L) : Admissible K M := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hm
    intro i hi j hj l hl ij il jl
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hl
    exact forbidden G free a.val u.val v.val w.val u.property v.property w.property
      ((rel _ _).mp ij) ((rel _ _).mp il) ((rel _ _).mp jl)
  obtain ⟨f,proper,spare⟩ := verified K L clear good charged
  let g (a : D) : Fin 4 := Classical.choose (spare (N a) (listed a))
  have crossing (a : D) (w : C) (aw : G.Adj a.val w.val) : f (idx w) ≠ g a := by
    apply Classical.choose_spec (spare (N a) (listed a))
    exact Finset.mem_map.mpr ⟨⟨w.val,aw⟩,Finset.mem_univ _,rfl⟩
  let paint (x : X) : Fin 4 := if h : x ∈ C then f (idx ⟨x,h⟩) else g ⟨x,Finset.mem_compl.mpr h⟩
  refine ⟨SimpleGraph.Coloring.mk paint ?_⟩
  intro x y adj
  by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
  · simpa [paint,hx,hy] using proper (idx ⟨x,hx⟩) (idx ⟨y,hy⟩) ((rel _ _).mpr adj)
  · simpa [paint,hx,hy] using crossing ⟨y,Finset.mem_compl.mpr hy⟩ ⟨x,hx⟩ adj.symm
  · have different := crossing ⟨x,Finset.mem_compl.mpr hx⟩ ⟨y,hy⟩ adj
    simpa [paint,hx,hy] using (Ne.symm different)
  · exact False.elim ((cover x y adj).elim hx hy)

theorem four_colour_of_positive_nine (verified : PositiveNine) {X : Type*} [Fintype X]
    (G : SimpleGraph X) (free : G.CliqueFree 4) (cap : Nat.card G.edgeSet ≤ 28) :
    G.Colorable 4 :=
  four_colour_of_cover_nine (fun H => colour_of_positive_nine verified H) G free cap

end W868.NineCover

#print axioms W868.NineCover.colour_of_positive_nine
#print axioms W868.NineCover.four_colour_of_positive_nine
