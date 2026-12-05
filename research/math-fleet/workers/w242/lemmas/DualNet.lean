import FacetClassification
import Hinges
import OMAStatements.S_wp_shephard_s_problem_a_k_a_durer_s_conjecture

namespace DurerFleet

open Set OMA.S_wp_shephard_s_problem_a_k_a_durer_s_conjecture

/-- The actual dual graph on the exposed faces is the three-edge star. -/
theorem dual_hinges_tree (b : AffineBasis (Fin 4) ℝ E3) :
    (SimpleGraph.fromRel (fun F G : faces (convexHull ℝ (range b)) 2 =>
      (F : Set E3) ∩ G ∈ baseHinges b)).IsTree := by
  let e := (tetraFacetEquiv b).symm
  apply isTree_of_base_facet _ e
  intro F G
  change (F ≠ G ∧ ((F : Set E3) ∩ G ∈ baseHinges b ∨ (G : Set E3) ∩ F ∈ baseHinges b)) ↔ _
  constructor
  · rintro ⟨hne, h | h⟩
    · refine ⟨hne, (facet_inter_mem_baseHinges_iff b (e.injective.ne hne)).1 ?_⟩
      simpa only [e, facet_index_val] using h
    · refine ⟨hne, (facet_inter_mem_baseHinges_iff b (e.injective.ne hne)).1 ?_⟩
      simpa only [e, facet_index_val, Set.inter_comm (G : Set E3) (F : Set E3)] using h
  · rintro ⟨hne, h⟩
    refine ⟨hne, Or.inl ?_⟩
    have hh := (facet_inter_mem_baseHinges_iff b (e.injective.ne hne)).2 h
    simpa only [e, facet_index_val] using hh

/-- Agreement at the two common vertices of a side and the base extends to their entire hinge. -/
theorem side_agrees_on_hinge (b : AffineBasis (Fin 4) ℝ E3) (f : Fin 4 → E3 →ᵃ[ℝ] E2)
    (hv : ∀ i : Fin 4, i ≠ 3 → ∀ k : Fin 4, k ≠ i → k ≠ 3 → f i (b k) = f 3 (b k))
    {i : Fin 4} (hi : i ≠ 3) :
    EqOn (f i) (f 3) (tetraFacet b i ∩ tetraFacet b 3) := by
  let t := (Finset.univ.erase i) ∩ (Finset.univ.erase (3 : Fin 4))
  have hface : tetraFacet b i ∩ tetraFacet b 3 = vertexHull b t := inter_vertexHull b _ _
  rw [hface]
  apply Set.EqOn.mono (convexHull_subset_affineSpan _)
  apply AffineMap.eqOn_affineSpan
  rintro x ⟨k, hk, rfl⟩
  have h : k ≠ i ∧ k ≠ 3 := by simpa [t, and_comm] using hk
  exact hv i hi k h.1 h.2

/-- Four compatible indexed placements give the exact edge unfolding in the registered statement. -/
theorem unfolding_of_indexed_placements (b : AffineBasis (Fin 4) ℝ E3)
    (f : Fin 4 → E3 →ᵃ[ℝ] E2)
    (hiso : ∀ i, ∀ x ∈ tetraFacet b i, ∀ y ∈ tetraFacet b i,
      dist (f i x) (f i y) = dist x y)
    (hglue : ∀ i : Fin 4, i ≠ 3 → ∀ k : Fin 4, k ≠ i → k ≠ 3 → f i (b k) = f 3 (b k))
    (hdisj : ∀ i j, i ≠ j → Disjoint
      (f i '' intrinsicInterior ℝ (tetraFacet b i)) (f j '' intrinsicInterior ℝ (tetraFacet b j))) :
    HasNonOverlappingEdgeUnfolding (convexHull ℝ (range b)) := by
  classical
  let idx (F : Set E3) := if h : F ∈ faces (convexHull ℝ (range b)) 2 then
    (tetraFacetEquiv b).symm ⟨F,h⟩ else 3
  have repr (F : Set E3) (hF : F ∈ faces (convexHull ℝ (range b)) 2) :
      tetraFacet b (idx F) = F := by
    simpa only [idx, dif_pos hF] using facet_index_val b ⟨F,hF⟩
  refine ⟨baseHinges b, fun F => f (idx F), baseHinges_subset_edges b, dual_hinges_tree b, ?_, ?_, ?_⟩
  · intro F hF
    simpa only [repr F hF] using hiso (idx F)
  · intro F hF G hG hFG
    by_cases heq : idx F = idx G
    · intro x _
      change f (idx F) x = f (idx G) x
      rw [heq]
    have hm : tetraFacet b (idx F) ∩ tetraFacet b (idx G) ∈ baseHinges b := by
      simpa only [repr F hF, repr G hG] using hFG
    rcases (facet_inter_mem_baseHinges_iff b heq).1 hm with hf | hg
    · have hn : idx G ≠ 3 := by simpa only [hf] using Ne.symm heq
      have hh := (side_agrees_on_hinge b f hglue hn).symm
      intro x hx
      change f (idx F) x = f (idx G) x
      rw [hf]
      apply hh
      rw [repr G hG, ← hf, repr F hF, Set.inter_comm]
      exact hx
    · have hn : idx F ≠ 3 := by simpa only [hg] using heq
      have hh := side_agrees_on_hinge b f hglue hn
      intro x hx
      change f (idx F) x = f (idx G) x
      rw [hg]
      apply hh
      rw [repr F hF, ← hg, repr G hG]
      exact hx
  · intro F hF G hG hFG
    have hne : idx F ≠ idx G := by
      intro hh
      exact hFG ((repr F hF).symm.trans ((congrArg (tetraFacet b) hh).trans (repr G hG)))
    simpa only [repr F hF, repr G hG] using hdisj (idx F) (idx G) hne

/-- Enumerate the given four generators and obtain the affine basis from ambient interior. -/
theorem unfolding_of_four_vertices
    (solve : ∀ b : AffineBasis (Fin 4) ℝ E3, HasNonOverlappingEdgeUnfolding (convexHull ℝ (range b)))
    (S : Finset E3) (hc : S.card = 4) (h : (interior (convexHull ℝ (S : Set E3))).Nonempty) :
    HasNonOverlappingEdgeUnfolding (convexHull ℝ (S : Set E3)) := by
  classical
  let e : Fin 4 ≃ S := (Fintype.equivFinOfCardEq (by simpa using hc)).symm
  let p : Fin 4 → E3 := fun i => (e i).val
  have hp : range p = (S : Set E3) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact (e i).property
    · intro hx
      refine ⟨e.symm ⟨x,hx⟩, ?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)
  let b : AffineBasis (Fin 4) ℝ E3 := basisOfHullInterior (n := 3) p (by simp) (by rwa [hp])
  have hb : (b : Fin 4 → E3) = p := rfl
  simpa only [hb, hp] using solve b

end DurerFleet
