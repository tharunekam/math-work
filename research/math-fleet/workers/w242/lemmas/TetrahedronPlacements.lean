import BasePlacement

namespace DurerFleet

open OMA.S_wp_shephard_s_problem_a_k_a_durer_s_conjecture

/-- Pairwise distances on the complete affine plane of a triangular facet. -/
def FaceMetric (f : E3 →ᵃ[ℝ] E2) (a b c : E3) : Prop :=
  ∀ x ∈ affineSpan ℝ ({a,b,c} : Set E3), ∀ y ∈ affineSpan ℝ ({a,b,c} : Set E3),
    dist (f x) (f y) = dist x y

/-- Oriented area is invariant under cyclic permutation of the three corners. -/
theorem det_edge_cycle (a b c : E2) :
    det (c - b) (a - b) = det (b - a) (c - a) := by
  simp only [det, PiLp.sub_apply]
  ring

/-- A side placement glued to a base edge, with apex on the right of the oriented edge. -/
structure ExteriorWing (f g : E3 →ᵃ[ℝ] E2) (a b d : E3) : Prop where
  first : g a = f a
  second : g b = f b
  metric : FaceMetric g a b d
  exterior : det (f b - f a) (g d - f a) < 0

private theorem place_exterior_wing (f : E3 →ᵃ[ℝ] E2) (a b c d : E3)
    (hn : ¬ Collinear ℝ ({a,b,d} : Set E3)) (hd : dist (f a) (f b) = dist a b)
    (hleft : 0 < det (f b - f a) (f c - f a)) :
    ∃ g : E3 →ᵃ[ℝ] E2, ExteriorWing f g a b d := by
  obtain ⟨g, ha, hb, hg, horient⟩ :=
    exists_facet_placement a b d (f a) (f b) (f c) hn hd (ne_of_gt hleft)
  refine ⟨g, ha, hb, hg, ?_⟩
  by_contra! h
  exact (not_lt_of_ge (mul_nonneg h hleft.le)) horient

/-- The four facets of a tetrahedron can be unfolded on the star centered at ABC, with the
apex of each wing strictly exterior to its prescribed oriented hinge. -/
theorem exists_outward_tetrahedron_placements (a b c d : E3)
    (hABC : ¬ Collinear ℝ ({a,b,c} : Set E3))
    (hABD : ¬ Collinear ℝ ({a,b,d} : Set E3))
    (hBCD : ¬ Collinear ℝ ({b,c,d} : Set E3))
    (hCAD : ¬ Collinear ℝ ({c,a,d} : Set E3)) :
    ∃ f gab gbc gca : E3 →ᵃ[ℝ] E2, FaceMetric f a b c ∧
      0 < det (f b - f a) (f c - f a) ∧
      0 < det (f c - f b) (f a - f b) ∧
      0 < det (f a - f c) (f b - f c) ∧
      ExteriorWing f gab a b d ∧ ExteriorWing f gbc b c d ∧ ExteriorWing f gca c a d := by
  obtain ⟨f, _, _, hf, hab⟩ := exists_base_placement a b c hABC
  have hbc : 0 < det (f c - f b) (f a - f b) := by
    rwa [det_edge_cycle]
  have hca : 0 < det (f a - f c) (f b - f c) := by
    rwa [det_edge_cycle]
  have ha : a ∈ affineSpan ℝ ({a,b,c} : Set E3) := subset_affineSpan ℝ _ (by simp)
  have hb : b ∈ affineSpan ℝ ({a,b,c} : Set E3) := subset_affineSpan ℝ _ (by simp)
  have hc : c ∈ affineSpan ℝ ({a,b,c} : Set E3) := subset_affineSpan ℝ _ (by simp)
  obtain ⟨gab, hgAB⟩ := place_exterior_wing f a b c d hABD (hf a ha b hb) hab
  obtain ⟨gbc, hgBC⟩ := place_exterior_wing f b c a d hBCD (hf b hb c hc) hbc
  obtain ⟨gca, hgCA⟩ := place_exterior_wing f c a b d hCAD (hf c hc a ha) hca
  exact ⟨f, gab, gbc, gca, hf, hab, hbc, hca, hgAB, hgBC, hgCA⟩

end DurerFleet
