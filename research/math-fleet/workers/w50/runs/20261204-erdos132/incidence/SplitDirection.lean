import Mathlib

namespace Erdos132.SplitDirection

/-- The two candidate diagonals of a rhombus have complementary quadratic norms. -/
theorem norm_complement {K : Type*} [CommRing K]
    (A B C x y u v D : K)
    (hx : A*x^2+B*x*y+C*y^2=D)
    (hu : A*u^2+B*u*v+C*v^2=D) :
    (A*(x-u)^2+B*(x-u)*(y-v)+C*(y-v)^2) +
    (A*(x+u)^2+B*(x+u)*(y+v)+C*(y+v)^2)=4*D := by
  linear_combination 2*hx+2*hu

/-- Euclidean candidate complementary diagonals are perpendicular. -/
theorem perpendicular_complement (x y u v D : ℝ)
    (hx : x^2+y^2=D) (hu : u^2+v^2=D) :
    (x-u)*(x+u)+(y-v)*(y+v)=0 := by
  linear_combination hx-hu

/-- Grouping finer matching bounds cannot increase a scalar min budget. -/
theorem sum_min_le_min_sum {ι : Type*} (s : Finset ι)
    (a b : ι → ℕ) :
    (∑ i ∈ s, min (a i) (b i)) ≤
      min (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  apply le_min
  · exact Finset.sum_le_sum (fun i _ => min_le_left _ _)
  · exact Finset.sum_le_sum (fun i _ => min_le_right _ _)

end Erdos132.SplitDirection
#print axioms Erdos132.SplitDirection.norm_complement
#print axioms Erdos132.SplitDirection.perpendicular_complement
#print axioms Erdos132.SplitDirection.sum_min_le_min_sum
