import TwoRingGeometry

namespace Erdos132.RingInternalRare

open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.TwoRingGeometry (spectrum cross crossSpectrum)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

private theorem circle_partners (A : Finset Plane) (o : Plane) (r d : ℝ)
    (circle : ∀ x ∈ A, dist x o = r) (x : Plane) (hx : x ∈ A) :
    (A.filter fun y => dist y x = d).card ≤ 2 :=
  Erdos132.SeparatedCircles.partners A o {r} (d+1) d
    (fun y hy => mem_singleton.mpr (circle y hy))
    (by intro u hu v hv ne; exact False.elim (ne ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm)))
    (by linarith) hx

theorem cross_spectrum_comm (A B : Finset Plane) : crossSpectrum A B = crossSpectrum B A := by
  classical
  have flip (U V : Finset Plane) : crossSpectrum U V ⊆ crossSpectrum V U := by
    intro d hd
    obtain ⟨⟨x,y⟩,p,e⟩ := mem_image.mp hd
    obtain ⟨xu,yv⟩ := mem_product.mp p
    exact mem_image.mpr ⟨(y,x),mem_product.mpr ⟨yv,xu⟩,(dist_comm y x).trans e⟩
  exact Finset.Subset.antisymm (flip A B) (flip B A)

theorem cross_count_comm (A B : Finset Plane) (d : ℝ) :
    (cross A B d).card = (cross B A d).card := by
  classical
  apply card_bij (fun p _ => p.swap)
  · rintro ⟨x,y⟩ h
    obtain ⟨pair,len⟩ := mem_filter.mp h
    obtain ⟨xa,yb⟩ := mem_product.mp pair
    exact mem_filter.mpr ⟨mem_product.mpr ⟨yb,xa⟩,(dist_comm y x).trans len⟩
  · intro p _ q _ eq
    exact Prod.swap_injective eq
  · rintro ⟨x,y⟩ h
    obtain ⟨pair,len⟩ := mem_filter.mp h
    obtain ⟨xb,ya⟩ := mem_product.mp pair
    exact ⟨(y,x),mem_filter.mpr ⟨mem_product.mpr ⟨ya,xb⟩,(dist_comm y x).trans len⟩,rfl⟩

theorem spectrum_mono {A B : Finset Plane} (sub : A ⊆ B) : spectrum A ⊆ spectrum B := by
  classical
  intro d hd
  obtain ⟨⟨x,y⟩,p,e⟩ := mem_image.mp hd
  obtain ⟨xa,ya,ne⟩ := mem_offDiag.mp p
  exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨sub xa,sub ya,ne⟩,e⟩

private theorem keep_own {A B : Finset Plane} {d : ℝ} (missing : d ∉ crossSpectrum A B)
    {x : Plane} (xa : x ∈ A) :
    ((A ∪ B).filter fun y => dist y x = d) ⊆ (A.filter fun y => dist y x = d) := by
  classical
  intro y hy
  obtain ⟨mem,len⟩ := mem_filter.mp hy
  rcases mem_union.mp mem with ya|yb
  · exact mem_filter.mpr ⟨ya,len⟩
  · exact False.elim (missing (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨xa,yb⟩,(dist_comm x y).trans len⟩))

/-- With no cross pair at this distance, each site has at most two partners
on its own circle. The centers may differ and the finite sets may overlap. -/
theorem rare_of_no_cross {A B : Finset Plane} (o p : Plane) (r s : ℝ)
    (outer : ∀ x ∈ A, dist x o = r) (inner : ∀ x ∈ B, dist x p = s)
    {d : ℝ} (seen : d ∈ spectrum (A ∪ B)) (missing : d ∉ crossSpectrum A B) :
    d ∈ rareDistances (A ∪ B) := by
  classical
  apply Erdos132.SeparatedCircles.short_rare _ _ _ seen
  intro x hx
  rcases mem_union.mp hx with xa|xb
  · exact (card_le_card (keep_own missing xa)).trans (circle_partners A o r d outer x xa)
  · have miss : d ∉ crossSpectrum B A := by simpa only [cross_spectrum_comm B A] using missing
    have h := (card_le_card (keep_own miss xb)).trans (circle_partners B p s d inner x xb)
    simpa only [Finset.union_comm B A] using h

/-- The lengths internal to either circle and absent from the cross spectrum
are rare in the whole physical configuration. -/
theorem internal_difference {A B : Finset Plane} (o p : Plane) (r s : ℝ)
    (outer : ∀ x ∈ A, dist x o = r) (inner : ∀ x ∈ B, dist x p = s) :
    (spectrum A ∪ spectrum B) \ crossSpectrum A B ⊆ rareDistances (A ∪ B) := by
  classical
  intro d hd
  obtain ⟨own,absent⟩ := mem_sdiff.mp hd
  apply rare_of_no_cross o p r s outer inner _ absent
  rcases mem_union.mp own with a|b
  · exact spectrum_mono (subset_union_left : A ⊆ A∪B) a
  · exact spectrum_mono (subset_union_right : B ⊆ A∪B) b

theorem internal_union_bound {A B : Finset Plane} (o p : Plane) (r s : ℝ)
    (outer : ∀ x ∈ A, dist x o = r) (inner : ∀ x ∈ B, dist x p = s) :
    (spectrum A ∪ spectrum B).card ≤ (crossSpectrum A B).card+(rareDistances (A∪B)).card := by
  classical
  apply le_trans _ (card_union_le (crossSpectrum A B) (rareDistances (A∪B)))
  apply card_le_card
  intro d hd
  by_cases hc : d ∈ crossSpectrum A B
  · exact mem_union_left _ hc
  · exact mem_union_right _ (internal_difference o p r s outer inner (mem_sdiff.mpr ⟨hd,hc⟩))

end Erdos132.RingInternalRare
#print axioms Erdos132.RingInternalRare.cross_spectrum_comm
#print axioms Erdos132.RingInternalRare.cross_count_comm
#print axioms Erdos132.RingInternalRare.spectrum_mono
#print axioms Erdos132.RingInternalRare.rare_of_no_cross
#print axioms Erdos132.RingInternalRare.internal_difference
#print axioms Erdos132.RingInternalRare.internal_union_bound
