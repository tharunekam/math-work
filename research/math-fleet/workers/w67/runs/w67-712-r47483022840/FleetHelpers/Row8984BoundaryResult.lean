import FleetHelpers.Row8984Boundary0
import FleetHelpers.Row8984Boundary1
import FleetHelpers.Row8984Boundary2
import FleetHelpers.Row8984Boundary3
import FleetHelpers.Row8984Boundary4
import FleetHelpers.Row8984Boundary5
namespace FleetHelpers.Row8984
open scoped BigOperators
open SixAlcoved
theorem boundary_upper (x : I → ℝ) (nn : ∀ i, 0 ≤ x i)
    (cap : ∀ i, x i ≤ 1/3) (mass : ∑ i,x i=1) (zero : ∃ z, x z=0) :
    CubicForms.score tensor x ≤ 5/9 := by
  obtain ⟨z,hz⟩ := zero
  obtain ⟨p,hp,hx⟩ := normalized_coverage x nn cap mass
  have all (i : I) : OnFace i p := by
    fin_cases i
    · exact Boundary0.all_faces p hp
    · exact Boundary1.all_faces p hp
    · exact Boundary2.all_faces p hp
    · exact Boundary3.all_faces p hp
    · exact Boundary4.all_faces p hp
    · exact Boundary5.all_faces p hp
  exact all z x hz hx mass
end FleetHelpers.Row8984
