import W57PathAdapter
import W57EndpointDistance

open Set Metric EuclideanGeometry
open scoped Classical InnerProductSpace

namespace W57.DiameterVectors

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
