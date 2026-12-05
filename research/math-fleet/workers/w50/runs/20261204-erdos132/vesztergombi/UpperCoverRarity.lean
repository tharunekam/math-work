/- Quantitative consequence for the canonical spectrum. -/
namespace Erdos132.ExtremeLayerSupport
open Finset Erdos132.RankOneInner
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open OMA.R_erdos_132_R2 (multiplicity_pos)
open scoped Classical

private theorem two_internal_classes {C : Finset Plane} {r s : ℝ} (lt : r<s) :
    2*(pairMultiplicity C r+pairMultiplicity C s)≤ C.offDiag.card := by
  classical
  let F (t : ℝ) := C.offDiag.filter (fun p => dist p.1 p.2=t)
  have separate : Disjoint (F r) (F s) := by
    apply disjoint_left.mpr
    intro p hr hs
    exact lt.ne ((mem_filter.mp hr).2.symm.trans (mem_filter.mp hs).2)
  have sub : F r∪F s ⊆ C.offDiag := by
    intro p hp
    rcases mem_union.mp hp with hr|hs
    · exact (mem_filter.mp hr).1
    · exact (mem_filter.mp hs).1
  have bound := card_le_card sub
  rw [card_union_of_disjoint separate] at bound
  change 2*((F r).card/2+(F s).card/2)≤ C.offDiag.card
  omega

/-- Two popular lengths at or above the diameter after deletion require a
quadratic number of ordered pairs among the exceptional sites. -/
theorem two_popular_cover_size {A C : Finset Plane} {r s : ℝ} (hr : 0<r) (lt : r<s)
    (sub : C ⊆ A) (diam : ∀ x∈A\C, ∀ y∈A\C, dist x y≤ r)
    (popularR : A.card < pairMultiplicity A r) (popularS : A.card < pairMultiplicity A s) :
    2*A.card+4 ≤ 6*C.card+9*C.offDiag.card := by
  have bound := two_radii_cover hr lt sub diam
  have internal := two_internal_classes (C:=C) lt
  omega

/-- With a sufficiently small cover, among the realized lengths at or
above the remaining diameter at most one exceeds the rarity threshold. -/
theorem at_most_one_popular_upper {A C : Finset Plane} {d : ℝ} (hd : 0<d)
    (sub : C ⊆ A) (diam : ∀ x∈A\C, ∀ y∈A\C, dist x y≤ d)
    (small : 6*C.card+9*C.offDiag.card<2*A.card+4) :
    ((A.offDiag.image (fun p => dist p.1 p.2)).filter
      (fun r => d≤ r ∧ A.card<pairMultiplicity A r)).card≤1 := by
  apply card_le_one.mpr
  intro r hr s hs
  obtain ⟨dr,pr⟩ := (mem_filter.mp hr).2
  obtain ⟨ds,ps⟩ := (mem_filter.mp hs).2
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact (not_le_of_gt small) (two_popular_cover_size (hd.trans_le dr) lt sub
      (fun x hx y hy => (diam x hx y hy).trans dr) pr ps)
  · exact (not_le_of_gt small) (two_popular_cover_size (hd.trans_le ds) lt sub
      (fun x hx y hy => (diam x hx y hy).trans ds) ps pr)

/-- The number of rare lengths is at least the number of distinct realized
lengths at or above the cutoff, less one. -/
theorem upper_spectrum_le_rare_add_one {A C : Finset Plane} {d : ℝ} (hd : 0<d)
    (sub : C ⊆ A) (diam : ∀ x∈A\C, ∀ y∈A\C, dist x y≤ d)
    (small : 6*C.card+9*C.offDiag.card<2*A.card+4) :
    ((A.offDiag.image (fun p => dist p.1 p.2)).filter (fun r => d≤ r)).card ≤
      (rareDistances A).card+1 := by
  classical
  let L := (A.offDiag.image (fun p => dist p.1 p.2)).filter (fun r => d≤ r)
  let H := (A.offDiag.image (fun p => dist p.1 p.2)).filter
    (fun r => d≤ r ∧ A.card<pairMultiplicity A r)
  have high : H.card≤1 := at_most_one_popular_upper hd sub diam small
  have hsub : H⊆L := by
    intro r hr
    exact mem_filter.mpr ⟨(mem_filter.mp hr).1,(mem_filter.mp hr).2.1⟩
  have rare : L\H ⊆ rareDistances A := by
    intro r hr
    obtain ⟨low,notH⟩ := mem_sdiff.mp hr
    obtain ⟨seen,dr⟩ := mem_filter.mp low
    refine mem_filter.mpr ⟨seen,multiplicity_pos seen,?_⟩
    by_contra! rich
    exact notH (mem_filter.mpr ⟨seen,dr,rich⟩)
  have count : (L\H).card+H.card=L.card := card_sdiff_add_card_eq_card hsub
  have bound := card_le_card rare
  change L.card ≤ (rareDistances A).card+1
  omega

end Erdos132.ExtremeLayerSupport

#print axioms Erdos132.ExtremeLayerSupport.two_popular_cover_size
#print axioms Erdos132.ExtremeLayerSupport.at_most_one_popular_upper
#print axioms Erdos132.ExtremeLayerSupport.upper_spectrum_le_rare_add_one
