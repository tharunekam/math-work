/-!
This suffix is appended to the accepted source of OMA PR 2517, credited to
JaviSoto, after importing FormalConjectures.ErdosProblems.«595». The original
finite construction stays in its own namespace and is reused in the same
module because its finite-host lemma is private.
-/
namespace W868

open SimpleGraph
universe u

/-- The original finite Folkman witness of PR 2517 supplies the exact finite
cover variant of Erdős 595 at every vertex universe. -/
theorem folkman_finite_from_accepted :
    type_of% @Erdos595.erdos_595.variants.folkman_finite.{u} := by
  classical
  intro n hn
  obtain ⟨m, hm⟩ := OMA.Folkman.triangle_ramsey hn
  obtain ⟨V, hV, H, noFour, forced⟩ := OMA.Folkman.folkman_of_indices hn hm
  let : Finite V := hV
  let : Fintype V := Fintype.ofFinite V
  let J : SimpleGraph (ULift.{u} V) := H.comap ULift.down
  have baseFree : H.CliqueFree 4 := by
    by_contra h
    exact noFour ((SimpleGraph.not_cliqueFree_iff_top_isContained 4).mp h)
  have four : J.CliqueFree 4 := baseFree.comap
    (SimpleGraph.Embedding.comap Equiv.ulift.toEmbedding H).isContained
  refine ⟨ULift.{u} V, inferInstance, J, four, ?_⟩
  intro L free cover
  let K (i : Fin n) : SimpleGraph V := (L i).comap ULift.up
  have coversOld : H = ⨆ i, K i := by
    ext x y
    change J.Adj (ULift.up x) (ULift.up y) ↔ (⨆ i, K i).Adj x y
    rw [cover]
    simp only [SimpleGraph.iSup_adj, K, SimpleGraph.comap_adj]
  obtain ⟨i, ⟨copy⟩⟩ := forced K coversOld
  have freeOld : (K i).CliqueFree 3 := (free i).comap
    (SimpleGraph.Embedding.comap Equiv.ulift.symm.toEmbedding (L i)).isContained
  exact ((SimpleGraph.not_cliqueFree_iff_top_isContained 3).mpr ⟨copy⟩) freeOld

end W868

#print axioms W868.folkman_finite_from_accepted
