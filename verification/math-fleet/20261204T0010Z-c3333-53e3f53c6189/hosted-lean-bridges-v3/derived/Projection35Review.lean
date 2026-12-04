import Geometry35
import Component35Review

/-!
Full-footprint region projection from the official packing definition.

The projection retains each selected tile that meets a region, without clipping
its footprint. It preserves coverage and holes inside that region. The final
result supplies the tile-size and covered-or-hole premises of the generic
small-component argument from an official physical packing.

Component closure, catalog membership and the finite catalog separator remain
explicit hypotheses. No catalog classification, DIMACS enumeration, symmetry
normalization, certificate acceptance or full A214294 theorem is asserted.
This source requires a genuine Lean run before any kernel-check claim.
-/

open OMA.S_oeis_a214294

namespace Packing35.ProjectionReview

/-- Keep whole tiles that meet the region; do not intersect their footprints. -/
def project (region : Tile) (F : Family) : Family :=
  F.filter (fun tile => (tile ∩ region).Nonempty)

/-- Holes of the projected packing, counted only inside the required region. -/
def regionHoles (region : Tile) (F : Family) : Tile :=
  region \ covered (project region F)

theorem project_subset (region : Tile) (F : Family) :
    project region F ⊆ F := by
  intro tile ht
  exact (Finset.mem_filter.mp ht).1

theorem project_isPacking (region : Tile) {n : ℕ} {F : Family}
    (hF : IsPacking n F) : IsPacking n (project region F) := by
  exact packing_subset hF (project_subset region F)

/-- Every selected tile covering a region cell survives full-footprint projection. -/
theorem project_covers (region : Tile) (F : Family) {cell : Cell}
    (inside : cell ∈ region) :
    cell ∈ covered (project region F) ↔ cell ∈ covered F := by
  constructor
  · intro hc
    obtain ⟨tile, ht, hct⟩ := Finset.mem_biUnion.mp hc
    exact Finset.mem_biUnion.mpr ⟨tile, project_subset region F ht, hct⟩
  · intro hc
    obtain ⟨tile, ht, hct⟩ := Finset.mem_biUnion.mp hc
    refine Finset.mem_biUnion.mpr ⟨tile, ?_, hct⟩
    exact Finset.mem_filter.mpr ⟨ht, ⟨cell, Finset.mem_inter.mpr ⟨hct, inside⟩⟩⟩

/-- The projected local holes are exactly the physical board holes in the region. -/
theorem regionHoles_eq (region : Tile) (F : Family) {n : ℕ}
    (inside : region ⊆ board n) :
    regionHoles region F = region ∩ holes n F := by
  ext cell
  simp only [regionHoles, holes, Finset.mem_sdiff, Finset.mem_inter]
  constructor
  · rintro ⟨hc, hnot⟩
    exact ⟨hc, inside hc,
      fun hcov => hnot ((project_covers region F hc).mpr hcov)⟩
  · rintro ⟨hc, _, hnot⟩
    exact ⟨hc, fun hcov => hnot ((project_covers region F hc).mp hcov)⟩

/-- Every official V-pentomino placement has five cells. -/
theorem packing_tile_size {n : ℕ} {F : Family} (hF : IsPacking n F) :
    ∀ tile ∈ F, tile.card = 5 := by
  intro tile ht
  obtain ⟨i, j, a, b, _, _, ha, hb, rfl⟩ := hF.1 tile ht
  exact vCells_card i j a b ha hb

/-- Coverage or a local hole follows from the definitions; it is not an extra axiom. -/
theorem region_covered_or_hole (region : Tile) (F : Family) :
    ∀ cell ∈ region,
      cell ∈ regionHoles region F ∨ ∃ tile ∈ project region F, cell ∈ tile := by
  intro cell hc
  by_cases covered_here : cell ∈ covered (project region F)
  · exact Or.inr (Finset.mem_biUnion.mp covered_here)
  · exact Or.inl (Finset.mem_sdiff.mpr ⟨hc, covered_here⟩)

/-- The covering tile is unique because projection preserves physical disjointness. -/
theorem region_hole_or_unique_tile (region : Tile) {n : ℕ} {F : Family}
    (hF : IsPacking n F) {cell : Cell} (inside : cell ∈ region) :
    cell ∈ regionHoles region F ∨
      ∃! tile, tile ∈ project region F ∧ cell ∈ tile := by
  rcases region_covered_or_hole region F cell inside with hole | ⟨tile, ht, hct⟩
  · exact Or.inl hole
  · right
    refine ⟨tile, ⟨ht, hct⟩, ?_⟩
    intro other ho
    by_contra different
    have disjoint := (project_isPacking region hF).2 ho.1 ht different
    exact (Finset.disjoint_left.mp disjoint) ho.2 hct

/--
Physical specialization of the retained small-component implication.

The hole set is the actual board-hole set restricted to the whole domain.
The component may be a proper subset of that domain. Only the geometric
closure and catalog obligations remain; tile sizes and coverage are supplied.
-/
theorem impossible_of_physical_catalog_separator
    {n : ℕ} {F : Family} (hF : IsPacking n F)
    (domain component : Tile) (catalog : Finset Tile)
    (domain_inside : domain ⊆ board n)
    (component_inside : component ⊆ domain)
    (small : component.card < 5)
    (closed : ∀ tile ∈ project domain F, ∀ cell ∈ component,
      cell ∈ tile → tile ⊆ component)
    (catalog_membership : domain ∩ holes n F ∈ catalog)
    (separator : ∀ pattern ∈ catalog, ¬ component ⊆ pattern) : False := by
  apply ComponentReview.impossible_of_catalog_separator
    component (regionHoles domain F) (project domain F) catalog
    (packing_tile_size (project_isPacking domain hF)) small closed
  · intro cell hc
    exact region_covered_or_hole domain F cell (component_inside hc)
  · rw [regionHoles_eq domain F domain_inside]
    exact catalog_membership
  · exact separator

#print axioms project_subset
#print axioms project_isPacking
#print axioms project_covers
#print axioms regionHoles_eq
#print axioms packing_tile_size
#print axioms region_covered_or_hole
#print axioms region_hole_or_unique_tile
#print axioms impossible_of_physical_catalog_separator

end Packing35.ProjectionReview
