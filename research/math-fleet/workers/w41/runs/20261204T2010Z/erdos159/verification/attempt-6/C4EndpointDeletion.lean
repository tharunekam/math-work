import C4GlobalExchange

/-!
# Deleting one endpoint of every edge

This file proves the finite independent-set lower bound by an explicit endpoint
choice on unordered edges. It then applies the global maximum-independent-set
exchange bound. The edge count in the final statements is Mathlib's actual
`edgeFinset.card` of the graph induced on the outside family.

No C4-freeness assumption is needed, and no independence lower bound is assumed.
-/

namespace Erdos159Research

open SimpleGraph Finset

universe u
variable {V : Type u} (G : SimpleGraph V)

/--
Given a finite family of unordered pairs covering all edges inside `B`, choose
one endpoint per pair. Removing those choices leaves an independent subset
and deletes at most `E.card` vertices. The covering family may contain extra
pairs; the next theorem specializes it to precisely the induced graph's edges.
-/
theorem exists_independent_subset_card_add_edgeFamily {B : Finset V}
    (E : Finset (Sym2 V))
    (hcover : ∀ v ∈ B, ∀ w ∈ B, G.Adj v w → s(v, w) ∈ E) :
    ∃ J : Finset V, J ⊆ B ∧ G.IsIndepSet J ∧ B.card ≤ J.card + E.card := by
  classical
  let f : Sym2 V → V := fun e => e.out.1
  let D : Finset V := E.image f
  let J : Finset V := B \ D
  refine ⟨J, ?_, ?_, ?_⟩
  · intro v hv
    exact (Finset.mem_sdiff.mp hv).1
  · intro v hv w hw _ hadj
    have he : s(v, w) ∈ E :=
      hcover v (Finset.mem_sdiff.mp hv).1 w (Finset.mem_sdiff.mp hw).1 hadj
    have hchosen : f s(v, w) ∈ D := Finset.mem_image.mpr ⟨s(v, w), he, rfl⟩
    have hendpoint : f s(v, w) = v ∨ f s(v, w) = w :=
      Sym2.mem_iff.mp (Sym2.out_fst_mem s(v, w))
    rcases hendpoint with hfirst | hsecond
    · exact (Finset.mem_sdiff.mp hv).2 (hfirst ▸ hchosen)
    · exact (Finset.mem_sdiff.mp hw).2 (hsecond ▸ hchosen)
  · have hsubset : B ⊆ J ∪ D := by
      intro v hv
      by_cases hvD : v ∈ D
      · exact Finset.mem_union.mpr (Or.inr hvD)
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hv, hvD⟩))
    have hB : B.card ≤ J.card + D.card :=
      (Finset.card_le_card hsubset).trans (Finset.card_union_le J D)
    have hD : D.card ≤ E.card := Finset.card_image_le
    omega

/-- The exact endpoint-deletion bound using the edge count of the induced graph. -/
theorem exists_independent_subset_card_add_induced_edges [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (B : Finset V) :
    ∃ J : Finset V, J ⊆ B ∧ G.IsIndepSet J ∧
      B.card ≤ J.card + (G.induce (↑B : Set V)).edgeFinset.card := by
  classical
  let E : Finset (Sym2 V) := G.edgeFinset.filter (fun e => e.toFinset ⊆ B)
  have hcover : ∀ v ∈ B, ∀ w ∈ B, G.Adj v w → s(v, w) ∈ E := by
    intro v hv w hw hadj
    apply Finset.mem_filter.mpr
    constructor
    · simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using hadj
    · intro x hx
      rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hx) with h | h
      · exact h.symm ▸ hv
      · exact h.symm ▸ hw
  obtain ⟨J, hJB, hJ, hcard⟩ :=
    exists_independent_subset_card_add_edgeFamily G E hcover
  have hE : E.card = (G.induce (↑B : Set V)).edgeFinset.card :=
    SimpleGraph.card_filter_edgeFinset_toFinset_subset (G := G) B
  refine ⟨J, hJB, hJ, ?_⟩
  simpa only [hE] using hcard

/--
For an outside family supported on `T ⊆ I`, endpoint deletion and global
exchange give `|B| ≤ |T| + e(G[B])` with the actual induced edge count.
-/
theorem maximum_independent_exchange_card_add_edges [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {I B T : Finset V}
    (hI : G.IsMaximumIndepSet I) (hIB : Disjoint I B) (hTI : T ⊆ I)
    (hsupport : ∀ v ∈ I, ∀ w ∈ B, G.Adj v w → v ∈ T) :
    B.card ≤ T.card + (G.induce (↑B : Set V)).edgeFinset.card := by
  obtain ⟨J, hJB, hJ, hcard⟩ :=
    exists_independent_subset_card_add_induced_edges G B
  have hIJ : Disjoint I J := by
    apply Finset.disjoint_left.mpr
    intro v hvI hvJ
    exact Finset.disjoint_left.mp hIB hvI (hJB hvJ)
  have hJcard : J.card ≤ T.card := by
    apply maximum_independent_exchange_card G hI hJ hIJ hTI
    intro v hv w hw hadj
    exact hsupport v hv w (hJB hw) hadj
  omega

/-- The equivalent natural-number subtraction form of the exchange-edge bound. -/
theorem maximum_independent_exchange_sub_edges [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {I B T : Finset V}
    (hI : G.IsMaximumIndepSet I) (hIB : Disjoint I B) (hTI : T ⊆ I)
    (hsupport : ∀ v ∈ I, ∀ w ∈ B, G.Adj v w → v ∈ T) :
    B.card - (G.induce (↑B : Set V)).edgeFinset.card ≤ T.card := by
  have h := maximum_independent_exchange_card_add_edges G hI hIB hTI hsupport
  omega

end Erdos159Research
