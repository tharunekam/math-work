import Mathlib

set_option autoImplicit false
set_option warningAsError true

namespace Erdos595
open SimpleGraph
def IsCountableUnionOfTriangleFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i
end Erdos595

namespace W868.EdgeDetectingLifts

open SimpleGraph

universe u v

/-- If countably many maps detect every edge of `G` somewhere in `H`, a
countable triangle-free edge cover of `H` pulls back to one of `G`. The maps
may identify vertices and need not preserve edges outside the detected ones. -/
theorem pullback_cover {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W) (f : ℕ → V → W)
    (detects : ∀ x y, G.Adj x y → ∃ n, H.Adj (f n x) (f n y))
    (covered : Erdos595.IsCountableUnionOfTriangleFree H) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  obtain ⟨K, free, union⟩ := covered
  let layer (ij : ℕ × ℕ) : SimpleGraph V := G ⊓ (K ij.2).comap (f ij.1)
  have safe (ij : ℕ × ℕ) : (layer ij).CliqueFree 3 := by
    intro s hs
    obtain ⟨x, y, z, xy, xz, yz, _⟩ := is3Clique_iff.mp hs
    exact free ij.2 {f ij.1 x, f ij.1 y, f ij.1 z}
      (is3Clique_triple_iff.mpr ⟨xy.2, xz.2, yz.2⟩)
  refine ⟨fun n => layer (Nat.unpair n), fun n => safe (Nat.unpair n), ?_⟩
  ext x y
  rw [iSup_adj]
  constructor
  · intro edge
    obtain ⟨n, hit⟩ := detects x y edge
    rw [union, iSup_adj] at hit
    obtain ⟨j, hj⟩ := hit
    refine ⟨Nat.pair n j, ?_⟩
    rw [Nat.unpair_pair]
    exact ⟨edge, hj⟩
  · rintro ⟨_, h⟩
    exact h.1

end W868.EdgeDetectingLifts

#print axioms W868.EdgeDetectingLifts.pullback_cover

set_option autoImplicit false
set_option warningAsError true

namespace W868.OrderedLinks

open SimpleGraph

variable {V W : Type*} [LinearOrder V]

/-- A four-clique would give a triangle in the link attached to its largest
vertex. The ordered labels only need to distinguish adjacent vertices. -/
theorem cliqueFree_of_links (G : SimpleGraph W) (rank : W → V)
    (link : W → SimpleGraph V) (free : ∀ w, (link w).CliqueFree 3)
    (distinct : ∀ u v, G.Adj u v → rank u ≠ rank v)
    (link_triangle : ∀ u v w, rank u < rank v → rank v < rank w →
      G.Adj u v → G.Adj u w → G.Adj v w → (link w).Adj (rank u) (rank v)) :
    G.CliqueFree 4 := by
  classical
  intro s hs
  have inj : Set.InjOn rank (s : Set W) := by
    intro u hu v hv eq
    by_contra ne
    exact distinct u v (hs.isClique hu hv ne) eq
  let R := s.image rank
  have card : R.card = 4 := (Finset.card_image_of_injOn inj).trans hs.card_eq
  let e : Fin 4 ≃o ↥R := R.orderIsoOfFin card
  have pre (i : Fin 4) : ∃ w ∈ s, rank w = (e i).val := Finset.mem_image.mp (e i).property
  choose v mem val using pre
  have order (i j : Fin 4) (lt : i < j) : rank (v i) < rank (v j) := by
    rw [val i, val j]
    exact e.strictMono lt
  have adj (i j : Fin 4) (lt : i < j) : G.Adj (v i) (v j) :=
    hs.isClique (mem i) (mem j) (fun h => (order i j lt).ne (congrArg rank h))
  have edge (i j : Fin 4) (ij : i < j) (j3 : j < 3) :
      (link (v 3)).Adj (rank (v i)) (rank (v j)) :=
    link_triangle _ _ _ (order _ _ ij) (order _ _ j3) (adj _ _ ij)
      (adj _ _ (lt_trans ij j3)) (adj _ _ j3)
  exact free (v 3) {rank (v 0),rank (v 1),rank (v 2)}
    (is3Clique_triple_iff.mpr ⟨edge 0 1 (by decide) (by decide),
      edge 0 2 (by decide) (by decide),edge 1 2 (by decide) (by decide)⟩)

/-- A chart is a vertex label, a set of possible lower neighbours, and a
triangle-free graph containing its permitted neighbour pairs. -/
structure Charts (V A : Type*) where
  rank : A → V
  seen : A → Set V
  link : A → SimpleGraph V
  free : ∀ a, (link a).CliqueFree 3

variable {A : Type*} (C : Charts V A)

def before (a b : A) : Prop :=
  C.rank a < C.rank b ∧ C.rank a ∈ C.seen b ∧
    ∀ t ∈ C.seen a, t ∈ C.seen b → (C.link b).Adj t (C.rank a)

def graph : SimpleGraph A where
  Adj a b := before C a b ∨ before C b a
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.1.false) (fun h => h.1.false)⟩

theorem graph_cliqueFree : (graph C).CliqueFree 4 := by
  apply cliqueFree_of_links (graph C) C.rank C.link C.free
  · rintro a b (h | h)
    · exact h.1.ne
    · exact h.1.ne.symm
  · intro a b c ab bc hab hac hbc
    have dir {u v : A} (lt : C.rank u < C.rank v) (h : (graph C).Adj u v) : before C u v :=
      h.elim id (fun bad => (lt_asymm lt bad.1).elim)
    exact (dir bc hbc).2.2 (C.rank a) (dir ab hab).2.1 (dir (lt_trans ab bc) hac).2.1

/-- Each target chart may store a different lower neighbourhood. Covering an
edge only requires the upper endpoint to see the lower endpoint at one stage. -/
theorem rows_detect (G : SimpleGraph V) (chooseRow : ℕ → V → A)
    (anchor : ∀ n v, C.rank (chooseRow n v) = v)
    (seen_edge : ∀ n v t, t ∈ C.seen (chooseRow n v) → G.Adj t v)
    (sees : ∀ u v, u < v → G.Adj u v → ∃ n, u ∈ C.seen (chooseRow n v))
    (upper : ∀ n v t u, t ∈ C.seen (chooseRow n v) → u ∈ C.seen (chooseRow n v) →
      G.Adj t u → (C.link (chooseRow n v)).Adj t u) :
    ∀ u v, G.Adj u v → ∃ n, (graph C).Adj (chooseRow n u) (chooseRow n v) := by
  have up (u v : V) (lt : u < v) (edge : G.Adj u v) :
      ∃ n, before C (chooseRow n u) (chooseRow n v) := by
    obtain ⟨n,uv⟩ := sees u v lt edge
    refine ⟨n, ?_⟩
    unfold before
    simp only [anchor]
    exact ⟨lt,uv,fun t tu tv => upper n v t u tv uv (seen_edge n u t tu)⟩
  intro u v edge
  rcases lt_or_gt_of_ne edge.ne with lt | gt
  · obtain ⟨n,h⟩ := up u v lt edge
    exact ⟨n,Or.inl h⟩
  · obtain ⟨n,h⟩ := up v u gt edge.symm
    exact ⟨n,Or.inr h⟩

theorem chart_graph_witness (G : SimpleGraph V) (chooseRow : ℕ → V → A)
    (anchor : ∀ n v, C.rank (chooseRow n v) = v)
    (seen_edge : ∀ n v t, t ∈ C.seen (chooseRow n v) → G.Adj t v)
    (sees : ∀ u v, u < v → G.Adj u v → ∃ n, u ∈ C.seen (chooseRow n v))
    (upper : ∀ n v t u, t ∈ C.seen (chooseRow n v) → u ∈ C.seen (chooseRow n v) →
      G.Adj t u → (C.link (chooseRow n v)).Adj t u)
    (ramsey : ¬Erdos595.IsCountableUnionOfTriangleFree G) :
    (graph C).CliqueFree 4 ∧ ¬Erdos595.IsCountableUnionOfTriangleFree (graph C) :=
  ⟨graph_cliqueFree C, fun cover => ramsey (W868.EdgeDetectingLifts.pullback_cover G
    (graph C) chooseRow (rows_detect C G chooseRow anchor seen_edge sees upper) cover)⟩

end W868.OrderedLinks

#print axioms W868.OrderedLinks.cliqueFree_of_links
#print axioms W868.OrderedLinks.graph_cliqueFree
#print axioms W868.OrderedLinks.rows_detect
#print axioms W868.OrderedLinks.chart_graph_witness
