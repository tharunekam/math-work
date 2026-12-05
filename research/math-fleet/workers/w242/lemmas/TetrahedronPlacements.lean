import CyclicSides

namespace DurerFleet

open OMA.S_wp_shephard_s_problem_a_k_a_durer_s_conjecture

/-- The planar base ABC and the three congruent triangles glued to its cyclic edges. -/
structure OutwardTetrahedron (a b c d : E3) where
  base : E3 →ᵃ[ℝ] E2
  metric : FacetIsometry base a b c
  positiveAB : 0 < area (base a) (base b) (base c)
  positiveBC : 0 < area (base b) (base c) (base a)
  positiveCA : 0 < area (base c) (base a) (base b)
  ab : SidePlacement base a b d
  bc : SidePlacement base b c d
  ca : SidePlacement base c a d

/-- All four facets can be placed simultaneously along the three base hinges. -/
theorem exists_outward_tetrahedron_placements (a b c d : E3)
    (hABC : ¬ Collinear ℝ ({a,b,c} : Set E3))
    (hABD : ¬ Collinear ℝ ({a,b,d} : Set E3))
    (hBCD : ¬ Collinear ℝ ({b,c,d} : Set E3))
    (hCAD : ¬ Collinear ℝ ({c,a,d} : Set E3)) : Nonempty (OutwardTetrahedron a b c d) := by
  obtain ⟨f, _, _, hf, hab⟩ := exists_base_placement a b c hABC
  have hab' : 0 < area (f a) (f b) (f c) := hab
  have hbc : 0 < area (f b) (f c) (f a) := by rwa [area_rotate]
  have hca : 0 < area (f c) (f a) (f b) := by rwa [area_rotate]
  have ha : a ∈ affineSpan ℝ ({a,b,c} : Set E3) := subset_affineSpan ℝ _ (by simp)
  have hb : b ∈ affineSpan ℝ ({a,b,c} : Set E3) := subset_affineSpan ℝ _ (by simp)
  have hc : c ∈ affineSpan ℝ ({a,b,c} : Set E3) := subset_affineSpan ℝ _ (by simp)
  exact ⟨{
    base := f
    metric := hf
    positiveAB := hab'
    positiveBC := hbc
    positiveCA := hca
    ab := makeSidePlacement f a b c d hABD (hf a ha b hb) hab'
    bc := makeSidePlacement f b c a d hBCD (hf b hb c hc) hbc
    ca := makeSidePlacement f c a b d hCAD (hf c hc a ha) hca
  }⟩

end DurerFleet
