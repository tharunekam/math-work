module
public import HullDiameterIncidence
public section

namespace Erdos132.DiameterArc
open Finset
open scoped Classical

/-- Invariant form of the incidence bound. The supporting line at the pin may be
sent to the horizontal axis by any Euclidean isometry. -/
theorem diameter_fiber_of_support_chart (A : Finset Plane) (x : Plane) (d D : ℝ)
    (small : d < D) (upper : ∀ y ∈ A, ∀ z ∈ A, dist y z ≤ D)
    (support : ∃ f : Plane → Plane, Isometry f ∧ ∀ y ∈ A, (f x) 1 ≤ (f y) 1) :
    (A.filter (fun y => dist x y = d ∧ ∃ z ∈ A, dist y z = D)).card ≤ 2 := by
  classical
  obtain ⟨f,iso,hf⟩ := support
  let B := A.image f
  have hB : ∀ v ∈ B, (f x) 1 ≤ v 1 := by
    intro v hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact hf y hy
  have diamB : ∀ u ∈ B, ∀ v ∈ B, dist u v ≤ D := by
    intro u hu v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    simpa [iso.dist_eq] using upper a ha b hb
  apply le_trans _ (horizontal_diameter_fiber B (f x) d D small hB diamB)
  apply card_le_card_of_injOn f
  · intro y hy
    obtain ⟨hyA,hd,z,hz,he⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_image.mpr ⟨y,hyA,rfl⟩, (iso.dist_eq x y).trans hd,
      f z,mem_image.mpr ⟨z,hz,rfl⟩,(iso.dist_eq y z).trans he⟩
  · exact iso.injective.injOn

#print axioms diameter_fiber_of_support_chart
end Erdos132.DiameterArc
