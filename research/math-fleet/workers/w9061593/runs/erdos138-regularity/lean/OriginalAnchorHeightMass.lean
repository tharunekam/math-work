import TruePhysicalChartPackage

open Finset Classical E138Regularity.OriginalMixedMark

namespace E138Regularity.PhysicalProbeSampling

noncomputable def originalAnchorHeights {X Y : Type*} [Fintype Y]
    (A : Finset (X × Y)) (o : X) : Finset Y := univ.filter (fun z => (o,z) ∈ A)

/-- Every real height occurring in a surviving package also occurs in
the original anchor row. Thus the number of original package sites
bounds the anchor density with only the transverse-volume factor. -/
theorem original_anchor_height_mass {n p pOut : ℕ} [Fact p.Prime] {I : Type*}
    (A : Finset ((Fin (n+1) → ZMod p) × ZMod p))
    (F : (Fin (n+1) → ZMod p) → ZMod p → (I → ZMod pOut))
    (axes : List (Equiv.Perm (Fin (n+1)))) (v : ℕ) (r : ℝ)
    (c : TruePhysicalChartPackage n p I pOut) (g : c.genuine A F axes v r) :
    (∀ x z, (x,z) ∈ c.sites → z ∈ originalAnchorHeights A c.origin) ∧
      c.sites.card ≤ Fintype.card (Fin (n+1) → ZMod p)*(originalAnchorHeights A c.origin).card := by
  classical
  have corners := g.2.2.2.1
  have site := (original_anchored_physical_sites c.origin c.directions c.heights A corners).2.2
  have empty (h : Fin (n+1) → ZMod p) : corner c.origin h ∅=c.origin := by
    funext i
    simp [corner]
  have holds (x z) (member : (x,z) ∈ c.sites) : z ∈ originalAnchorHeights A c.origin := by
    obtain ⟨hx,hz⟩ := (site x z).mp member
    exact mem_filter.mpr ⟨mem_univ _,by simpa only [empty] using corners (x-c.origin) hx z hz ∅⟩
  refine ⟨holds,?_⟩
  have sub : c.sites ⊆ (univ : Finset (Fin (n+1) → ZMod p)) ×ˢ originalAnchorHeights A c.origin := by
    rintro ⟨x,z⟩ hz
    exact mem_product.mpr ⟨mem_univ _,holds x z hz⟩
  simpa only [card_product,card_univ] using card_le_card sub

end E138Regularity.PhysicalProbeSampling
