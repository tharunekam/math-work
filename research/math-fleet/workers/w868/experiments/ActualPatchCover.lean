import W868Draft.FinitePatchLift
import W868Draft.VertexSupports
import W868Draft.EdgeDetectingLifts

/-!
# Pullback of triangle-free covers along actual-edge finite-patch lifts.
-/

set_option autoImplicit false
set_option warningAsError true

namespace W868.FinitePatchLift

variable {V I L : Type*} (T : Template V I L)

/-- Vertex supports may depend on the actual selected graph. They only have
to cover the requirements for edges retained by this assignment. -/
theorem pullback_of_actual_supports (f : I → L) (S : V → Set I) (countable : ∀ v, (S v).Countable)
    (supports : ∀ u v, (selected T f).Adj u v → ∀ p ∈ T.require u v, p.1 ∈ S u ∪ S v)
    (cover : Erdos595.IsCountableUnionOfTriangleFree (lift T)) :
    Erdos595.IsCountableUnionOfTriangleFree (selected T f) := by
  classical
  obtain ⟨F, _, _, together⟩ := W868.VertexSupports.vertex_support_exhaustions S countable
  obtain ⟨maps, detects⟩ := detects_actual_edges T f F (by
    intro u v edge
    let K := (T.require u v).image Prod.fst
    have contained : (K : Set I) ⊆ S u ∪ S v := by
      intro i hi
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
      exact supports u v edge p hp
    obtain ⟨n, hn⟩ := together u v K contained
    exact ⟨n, fun p hp => hn (Finset.mem_image_of_mem Prod.fst hp)⟩)
  exact W868.EdgeDetectingLifts.pullback_cover (selected T f) (lift T) maps detects cover

/-- One assignment with the Ramsey property and point-countable coordinate
covers on actual edges certifies the Ramsey property of the ground patch graph. -/
theorem patch_graph_witness [Inhabited L] (f : I → L) (S : V → Set I)
    (countable : ∀ v, (S v).Countable)
    (supports : ∀ u v, (selected T f).Adj u v → ∀ p ∈ T.require u v, p.1 ∈ S u ∪ S v)
    (safe : ∀ g : I → L, (selected T g).CliqueFree 4)
    (ramsey : ¬Erdos595.IsCountableUnionOfTriangleFree (selected T f)) :
    (lift T).CliqueFree 4 ∧ ¬Erdos595.IsCountableUnionOfTriangleFree (lift T) :=
  ⟨lift_cliqueFree T 4 safe, fun h => ramsey (pullback_of_actual_supports T f S countable supports h)⟩

end W868.FinitePatchLift

#print axioms W868.FinitePatchLift.pullback_of_actual_supports
#print axioms W868.FinitePatchLift.patch_graph_witness
