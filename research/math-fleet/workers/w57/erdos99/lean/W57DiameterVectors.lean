import W57PathAdapter
import W57EndpointDistance

open Set Metric EuclideanGeometry
open scoped Classical InnerProductSpace

namespace W57.DiameterVectors

/-- The oriented diameter vectors are themselves a unit-separated set
whenever the original sites are unit-separated. -/
theorem unit_separated_displacements {A : Finset ℝ²} (hA : Erdos99.HasMinDist1 A)
    {p q r s : ℝ²} (hp : p ∈ A) (hq : q ∈ A) (hr : r ∈ A) (hs : s ∈ A)
    (hpq : dist p q = diam (A : Set ℝ²)) (hrs : dist r s = diam (A : Set ℝ²))
    (hdiff : p - q ≠ r - s) : 1 ≤ dist (p - q) (r - s) := by
  have hps : dist p s ≤ dist p q := by
    rw [hpq]
    exact dist_le_diam_of_mem A.finite_toSet.isBounded hp hs
  have hrq : dist r q ≤ dist r s := by
    rw [hrs]
    exact dist_le_diam_of_mem A.finite_toSet.isBounded hr hq
  obtain ⟨hstart,hend⟩ := endpoint_distances_le hps hrq
  rw [dist_eq_norm]
  by_cases he : p = r
  · have hqs : q ≠ s := by
      intro he'
      exact hdiff (congrArg₂ (· - ·) he he')
    exact (hA.1 q hq s hs hqs).trans hend
  · exact (hA.1 p hp r hr he).trans hstart

#print axioms endpoint_distances_le
#print axioms unit_separated_displacements

/-- Counting oriented diameter displacements gives exactly the ordered
diameter-pair count used in the contact-minimization development. -/
theorem card_displacements (A : Finset ℝ²) :
    let P := (A ×ˢ A).filter (fun z => dist z.1 z.2 = diam (A : Set ℝ²))
    (P.image (fun z => z.1 - z.2)).card = E99.ContactMinimal.diamPairs A := by
  classical
  let P := (A ×ˢ A).filter (fun z => dist z.1 z.2 = diam (A : Set ℝ²))
  change (P.image (fun z => z.1 - z.2)).card = P.card
  apply Finset.card_image_of_injOn
  intro a ha b hb he
  have ha' := Finset.mem_filter.mp ha
  have hb' := Finset.mem_filter.mp hb
  obtain ⟨hp,hq⟩ := Finset.mem_product.mp ha'.1
  obtain ⟨hr,hs⟩ := Finset.mem_product.mp hb'.1
  obtain ⟨h1,h2⟩ := endpoints_eq_of_displacement_eq hp hq hr hs ha'.2 he
  exact Prod.ext h1 h2

#print axioms card_displacements
#print axioms opposite_shifts_eq_zero
#print axioms endpoints_eq_of_displacement_eq

end W57.DiameterVectors
