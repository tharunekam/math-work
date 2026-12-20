import Mathlib

/-! Scalar certificates for odd-field polarity surgery. The complete graph
assembly is in ODD-FIELD-POLARITY-SURGERY.md. -/
namespace Erdos552.OddFieldSurgery
variable {K : Type*} [Field K]

theorem root_cube {w : K} (hw : w*w-w+1=0) : w*w*w = -1 := by
  linear_combination (w+1)*hw

theorem label_pair {w : K} (hw : w*w-w+1=0) (b : K) :
    b*b+(w*b)*(w*b)=b*(w*b) := by
  linear_combination b*b*hw

theorem internal_nondeficient (D : Set K) (b z : K)
    (hz : z ∈ D)
    (hbad : ∀ x ∈ D, ∀ y ∈ D, x+y ≠ -(b*b)) :
    -(b*b+z) ∉ D := by
  intro hy
  apply hbad z hz (-(b*b+z)) hy
  ring

theorem inserted_edge (D : Set K) (b z : K)
    (hz : z ∈ D)
    (hbad : ∀ x ∈ D, ∀ y ∈ D, x+y ≠ -(b*b)) :
    -z ≠ b*b+z ∧ -z+(b*b+z)=b*b := by
  constructor
  · intro he
    apply hbad z hz z hz
    linear_combination -he
  · ring

theorem repair_edge {b c : K} (hp : b*b+c*c=b*c) (z : K) :
    (b*b+z)+(c*c-z)=b*c := by
  linear_combination hp

theorem repair_surplus (D : Set K) (hD : ∀ z ∈ D, -z ∈ D)
    {b c z : K} (hz : z ∈ D) (hp : b*b+c*c=b*c) :
    (∃ t ∈ D, c*c+t=c*c-z) ∧ (b*b+z)+(c*c-z)=b*c := by
  constructor
  · refine ⟨-z, hD z hz, ?_⟩
    ring
  · exact repair_edge hp z

end Erdos552.OddFieldSurgery

#print axioms Erdos552.OddFieldSurgery.root_cube
#print axioms Erdos552.OddFieldSurgery.label_pair
#print axioms Erdos552.OddFieldSurgery.internal_nondeficient
#print axioms Erdos552.OddFieldSurgery.inserted_edge
#print axioms Erdos552.OddFieldSurgery.repair_edge
#print axioms Erdos552.OddFieldSurgery.repair_surplus
