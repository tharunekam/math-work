import DualNet
import NetDisjoint
import TetrahedronPlacements

namespace DurerFleet

open Set OMA.S_wp_shephard_s_problem_a_k_a_durer_s_conjecture

/-- Three differently indexed vertices of an affine basis are noncollinear. -/
theorem basis_triangle_noncollinear (b : AffineBasis (Fin 4) ℝ E3) (v : Fin 3 → Fin 4)
    (hv : Function.Injective v) : ¬ Collinear ℝ ({b (v 0), b (v 1), b (v 2)} : Set E3) := by
  apply affineIndependent_iff_not_collinear_set.mp
  have hi := b.ind.comp_embedding (⟨v,hv⟩ : Fin 3 ↪ Fin 4)
  have heq : ![b (v 0), b (v 1), b (v 2)] = b ∘ (⟨v,hv⟩ : Fin 3 ↪ Fin 4) := by
    funext i
    fin_cases i <;> rfl
  rw [heq]
  exact hi

private theorem metric_on_triangle {f : E3 →ᵃ[ℝ] E2} {a b c : E3}
    (h : FacetIsometry f a b c) :
    ∀ x ∈ convexHull ℝ ({a,b,c} : Set E3), ∀ y ∈ convexHull ℝ ({a,b,c} : Set E3),
      dist (f x) (f y) = dist x y :=
  fun x hx y hy => h x (convexHull_subset_affineSpan _ hx) y (convexHull_subset_affineSpan _ hy)

/-- Every genuine Euclidean tetrahedron can be unfolded along the three edges of one base. -/
theorem affine_basis_has_unfolding (b : AffineBasis (Fin 4) ℝ E3) :
    HasNonOverlappingEdgeUnfolding (convexHull ℝ (range b)) := by
  have h012 := basis_triangle_noncollinear b ![0,1,2] (by decide)
  have h013 := basis_triangle_noncollinear b ![0,1,3] (by decide)
  have h123 := basis_triangle_noncollinear b ![1,2,3] (by decide)
  have h203 := basis_triangle_noncollinear b ![2,0,3] (by decide)
  obtain ⟨t⟩ := exists_outward_tetrahedron_placements (b 0) (b 1) (b 2) (b 3) h012 h013 h123 h203
  apply unfolding_of_indexed_placements b (netMap t.bc.map t.ca.map t.ab.map t.base)
  · intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
    rcases hi with rfl | rfl | rfl | rfl
    · change ∀ x ∈ tetraFacet b 0, ∀ y ∈ tetraFacet b 0, dist (t.bc.map x) (t.bc.map y) = dist x y
      simpa only [tetraFacet_zero] using metric_on_triangle t.bc.isometric
    · change ∀ x ∈ tetraFacet b 1, ∀ y ∈ tetraFacet b 1, dist (t.ca.map x) (t.ca.map y) = dist x y
      simpa only [tetraFacet_one] using metric_on_triangle t.ca.isometric
    · change ∀ x ∈ tetraFacet b 2, ∀ y ∈ tetraFacet b 2, dist (t.ab.map x) (t.ab.map y) = dist x y
      simpa only [tetraFacet_two] using metric_on_triangle t.ab.isometric
    · change ∀ x ∈ tetraFacet b 3, ∀ y ∈ tetraFacet b 3, dist (t.base x) (t.base y) = dist x y
      simpa only [tetraFacet_three] using metric_on_triangle t.metric
  · intro i hi k hki hk
    fin_cases i <;> fin_cases k <;> first
      | exact (hi rfl).elim
      | exact (hki rfl).elim
      | exact (hk rfl).elim
      | exact t.ab.first
      | exact t.ab.second
      | exact t.bc.first
      | exact t.bc.second
      | exact t.ca.first
      | exact t.ca.second
  · exact netMap_disjoint b t.base t.metric t.positiveAB t.ab t.bc t.ca

/-- The registered four-vertex hypothesis, with its two original geometric assumptions. -/
theorem tetrahedron_unfolds : ∀ S : Finset E3,
    S.card = 4 →
    (0 : E3) ∈ interior (convexHull ℝ (S : Set E3)) →
    (∀ x ∈ S, x ∉ convexHull ℝ ((S.erase x : Finset E3) : Set E3)) →
    HasNonOverlappingEdgeUnfolding (convexHull ℝ (S : Set E3)) := by
  intro S hcard hzero _
  exact unfolding_of_four_vertices affine_basis_has_unfolding S hcard ⟨0,hzero⟩

end DurerFleet
