import C00RayAdmissible
import C00BoundaryLower

open W113Vega13
namespace VegaC00Sharp

theorem physical_ray_eq (e : ℝ) (z : Vertex) :
    ray e (FlatVega.flatten z) = VegaPhysicalRay.ray e z := by
  have fb : ∀ x : Vertex, (FlatVega.flatten x ∈ cycleSupport) ↔ x ∈ VegaPhysicalRay.cycle := by decide +kernel
  by_cases h : z ∈ VegaPhysicalRay.cycle
  · simp [ray,boundary,uniform,VegaPhysicalRay.ray,VegaPhysicalRay.cN,h,(fb z).mpr h]
    <;> ring
  · have hl : FlatVega.flatten z ∉ cycleSupport := fun h' => h ((fb z).mp h')
    simp [ray,boundary,uniform,VegaPhysicalRay.ray,VegaPhysicalRay.cN,h,hl]
    <;> ring

theorem original_ray_admissible (e : ℝ) (he : 0<e) (he1 : e≤1) :
    let w := fun z : Vertex => ray e (FlatVega.flatten z)
    Admissible w ∧ InStrongCell (OuterForms.bits 0) w ∧
      (∀ z, 0<w z) ∧ ∀ i, pairMass w i < 11/50 := by
  dsimp only
  simp_rw [physical_ray_eq]
  exact VegaPhysicalRay.complete_admission e he he1

end VegaC00Sharp
#print axioms VegaC00Sharp.original_ray_admissible
