import ConicObserverEquations

namespace Erdos132.ConicGeneric
open Erdos132.ConicSpokes (normForm)

noncomputable def first (px py qx qy : ℝ) : ℝ := 2*(qx-px)+(qy-py)
noncomputable def second (px py qx qy : ℝ) : ℝ := (qx-px)+2*(qy-py)

/-- Subtract two measured squared radii in the triangular coordinate system.
When both labels are the common sixth distance, the unknown radius cancels. -/
theorem measured_line (x y px py qx qy u v : ℝ)
    (left : normForm (x-px) (y-py)=u) (right : normForm (x-qx) (y-qy)=v) :
    first px py qx qy*x+second px py qx qy*y=normForm qx qy-normForm px py+u-v := by
  unfold first second normForm at *
  linear_combination left-right

theorem same_hue_line (x y px py qx qy u : ℝ)
    (left : normForm (x-px) (y-py)=u) (right : normForm (x-qx) (y-qy)=u) :
    first px py qx qy*x+second px py qx qy*y=normForm qx qy-normForm px py := by
  linear_combination measured_line x y px py qx qy u u left right

theorem cramer (a b c d u v x y : ℝ) (one : a*x+b*y=u) (two : c*x+d*y=v) :
    (a*d-b*c)*x=u*d-b*v ∧ (a*d-b*c)*y=a*v-c*u := by
  exact ⟨by linear_combination d*one-b*two,by linear_combination a*two-c*one⟩

theorem scaled_spoke (x y px py d a b r : ℝ) (hx : d*x=a) (hy : d*y=b)
    (radius : normForm (x-px) (y-py)=r) :
    normForm (a-d*px) (b-d*py)=d^2*r := by
  rw [←hx,←hy]
  unfold normForm at *
  linear_combination d^2*radius

theorem unique_center (d a b x₁ y₁ x₂ y₂ : ℝ) (nonzero : d≠0)
    (firstX : d*x₁=a) (firstY : d*y₁=b) (secondX : d*x₂=a) (secondY : d*y₂=b) :
    x₁=x₂ ∧ y₁=y₂ :=
  ⟨mul_left_cancel₀ nonzero (firstX.trans secondX.symm),
   mul_left_cancel₀ nonzero (firstY.trans secondY.symm)⟩

end Erdos132.ConicGeneric
#print axioms Erdos132.ConicGeneric.measured_line
#print axioms Erdos132.ConicGeneric.same_hue_line
#print axioms Erdos132.ConicGeneric.cramer
#print axioms Erdos132.ConicGeneric.scaled_spoke
#print axioms Erdos132.ConicGeneric.unique_center
