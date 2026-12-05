module

public import CircleIncidence
public import Mathlib.Data.Finset.Powerset

public section
namespace Erdos132.TemplateCircleRadii

open Finset EuclideanGeometry Erdos132.CircleIncidence
open scoped Classical

private def HasCircle (T : Finset Plane) : Prop :=
  ∃ C : Sphere Plane, ∀ x ∈ T, x ∈ C

private noncomputable def tripleRadius (T : Finset Plane) : ℝ :=
  if h : HasCircle T then (Classical.choose h).radius else 0

/-- The radii of circles through three distinct sites of the template. -/
noncomputable def radii (B : Finset Plane) : Finset ℝ :=
  ((B.powersetCard 3).filter HasCircle).image tripleRadius

theorem card_radii_le (B : Finset Plane) : (radii B).card ≤ B.card.choose 3 := by
  calc
    (radii B).card ≤ ((B.powersetCard 3).filter HasCircle).card := card_image_le
    _ ≤ (B.powersetCard 3).card := card_filter_le _ _
    _ = _ := card_powersetCard _ _

theorem mem_radii_iff (B : Finset Plane) (r : ℝ) :
    r ∈ radii B ↔ ∃ C : Sphere Plane, C.radius = r ∧ 2 < (sitesOn B C).card := by
  classical
  constructor
  · intro member
    obtain ⟨T, good, eq⟩ := mem_image.mp member
    obtain ⟨part, circle⟩ := mem_filter.mp good
    obtain ⟨inside, three⟩ := mem_powersetCard.mp part
    refine ⟨Classical.choose circle, ?_, ?_⟩
    · simpa only [tripleRadius, dif_pos circle] using eq
    · have subset : T ⊆ sitesOn B (Classical.choose circle) := by
        intro x hx
        exact mem_filter.mpr ⟨inside hx, Classical.choose_spec circle x hx⟩
      have h := card_le_card subset
      omega
  · rintro ⟨C, rfl, many⟩
    obtain ⟨T, part, three⟩ := Finset.exists_subset_card_eq (show 3 ≤ (sitesOn B C).card by omega)
    have inside : T ⊆ B := part.trans (filter_subset _ _)
    have circle : HasCircle T := ⟨C, fun _ hx => (mem_filter.mp (part hx)).2⟩
    have unique : Classical.choose circle = C := by
      by_contra distinct
      have bound := overlap_le_two B distinct
      have both : T ⊆ sitesOn B (Classical.choose circle) ∩ sitesOn B C := by
        intro x hx
        exact mem_inter.mpr ⟨mem_filter.mpr ⟨inside hx, Classical.choose_spec circle x hx⟩, part hx⟩
      have h := card_le_card both
      omega
    apply mem_image.mpr
    refine ⟨T, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨inside, three⟩, circle⟩, ?_⟩
    rw [tripleRadius, dif_pos circle, unique]

theorem filter_dist_le_two (B : Finset Plane) (center : Plane) (r : ℝ)
    (outside : r ∉ radii B) : (B.filter (fun x => dist center x = r)).card ≤ 2 := by
  let C : Sphere Plane := ⟨center,r⟩
  have atMost : (sitesOn B C).card ≤ 2 :=
    le_of_not_gt (fun h => outside ((mem_radii_iff B r).mpr ⟨C,rfl,h⟩))
  simpa only [sitesOn, EuclideanGeometry.mem_sphere', C] using atMost

end Erdos132.TemplateCircleRadii
#print axioms Erdos132.TemplateCircleRadii.card_radii_le
#print axioms Erdos132.TemplateCircleRadii.mem_radii_iff
#print axioms Erdos132.TemplateCircleRadii.filter_dist_le_two
