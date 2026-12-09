import W57OuterGraph

/-! Contact-graph transport from the tail of SRC/Reduction/Core03.lean,
factory-ahmet-demirbas/erdos99-reduction, commit
6ac62e9246e8433fd5cec887b956282201c992be, adapted from Naveen Stewart,
Erdos99Proof/Core03.lean at d2bab08b0fbd5537310ec2e859107bbc042dd64d.
Apache License, Version 2.0. The graph connectivity is supplied directly. -/
open Erdos99 EstablishedExternalResults

namespace W57.OuterDiameter

theorem connected_complex_unit_graph {X : Finset Plane} (hXne : X.Nonempty)
    (hconn : (contactGraph X).Connected) : GraphConnected (cVerts X) (cUnitEdges X) := by
  refine ⟨hXne.image _, ?_⟩
  intro z hz w hw
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hw
  have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).1 (hconn.preconnected ⟨x, hx⟩ ⟨y, hy⟩)
  have key : ∀ a b : X, (contactGraph X).Adj a b → s(toC a.1, toC b.1) ∈ cUnitEdges X := by
    intro a b hab
    have hab' : dist (a : Plane) b = 1 := hab
    unfold cUnitEdges cVerts
    rw [mem_unitPairs]
    exact ⟨Finset.mem_image_of_mem _ a.2, Finset.mem_image_of_mem _ b.2, by rw [dist_toC]; exact hab'⟩
  have h2 : Relation.ReflTransGen (fun z w => s(z, w) ∈ cUnitEdges X)
      (toC (⟨x, hx⟩ : X).1) (toC (⟨y, hy⟩ : X).1) :=
    Relation.ReflTransGen.lift (fun v : X => toC v.1) key _ _ hr
  exact h2

/-- The exterior bound on the same Euclidean point and unit-edge types used by
the hereditary-minimal row count. Only a specified pair of points is needed. -/
theorem edge_bound_connected_plane {X : Finset Plane} (hsep : IsSeparated X)
    (htri : ¬ HasUnitTriangle X) (hconn : (contactGraph X).Connected)
    {p q : Plane} (hp : p ∈ X) (hq : q ∈ X) :
    ((unitEdges X).card : ℝ) ≤ 2 * X.card - 2 - dist p q := by
  classical
  have hcc := connected_complex_unit_graph ⟨p,hp⟩ hconn
  have hg := edge_bound_unit_distance (cVerts X) (cVerts_sep hsep) (cVerts_tri htri) hcc
    (Finset.mem_image_of_mem toC hp) (Finset.mem_image_of_mem toC hq)
  have hC : (cVerts X).card = X.card := Finset.card_image_of_injective _ toC.injective
  have hE : (unitPairs (cVerts X)).card = (unitEdges X).card := by
    change (unitPairs (X.image toC)).card = (unitEdges X).card
    rw [unitPairs_image, Finset.card_image_of_injective _ (Sym2.map.injective toC.injective)]
  rwa [hE,hC,dist_toC] at hg

end W57.OuterDiameter

#print axioms W57.OuterDiameter.connected_complex_unit_graph
#print axioms W57.OuterDiameter.edge_bound_connected_plane

