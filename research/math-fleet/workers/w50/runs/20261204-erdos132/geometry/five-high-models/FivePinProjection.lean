import Mathlib

namespace Erdos132.FivePinProjection

def spoke (x y a b : ℝ) : ℝ := (x-a)^2+(y-b)^2

theorem unit_spoke {a b : ℝ} (unit : a^2+b^2=1) (x y : ℝ) :
    spoke x y a b = 1+x^2+y^2-2*(a*x+b*y) := by
  unfold spoke
  linear_combination unit

theorem difference {a b c d : ℝ} (first : a^2+b^2=1) (second : c^2+d^2=1)
    (x y : ℝ) :
    spoke x y a b - spoke x y c d = 2*((c-a)*x+(d-b)*y) := by
  rw [unit_spoke first,unit_spoke second]
  ring

theorem cramer_numerators {a b c d x y s t : ℝ}
    (first : a*x+b*y=s) (second : c*x+d*y=t) :
    (a*d-b*c)*x=d*s-b*t ∧ (a*d-b*c)*y=a*t-c*s := by
  rw [← first,← second]
  constructor <;> ring

theorem unique_coordinates {a b c d x y x' y' : ℝ} (det : a*d-b*c≠0)
    (first : a*x+b*y=a*x'+b*y') (second : c*x+d*y=c*x'+d*y') :
    x=x' ∧ y=y' := by
  have h := cramer_numerators first second
  have hx : (a*d-b*c)*(x-x')=0 := by linear_combination h.1
  have hy : (a*d-b*c)*(y-y')=0 := by linear_combination h.2
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left det),
    sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left det)⟩

theorem antipodal_sum {a b : ℝ} (unit : a^2+b^2=1) (x y : ℝ) :
    spoke x y a b+spoke x y (-a) (-b)=2*(1+x^2+y^2) := by
  unfold spoke
  linear_combination 2*unit

theorem projected_norm {a b : ℝ} (unit : a^2+b^2=1) (x y : ℝ) :
    (4-(2*a)^2)*(x^2+y^2) =
      (2*x)^2+(2*(a*x+b*y))^2-(2*a)*(2*x)*(2*(a*x+b*y)) := by
  linear_combination -4*y^2*unit

theorem axial_difference {a b c d p q : ℝ} (first : a^2+b^2=1)
    (second : c^2+d^2=1) (t : ℝ) :
    spoke (t*p) (t*q) a b-spoke (t*p) (t*q) c d =
      2*t*((c-a)*p+(d-b)*q) := by
  rw [difference first second]
  ring

end Erdos132.FivePinProjection

#print axioms Erdos132.FivePinProjection.unit_spoke
#print axioms Erdos132.FivePinProjection.difference
#print axioms Erdos132.FivePinProjection.cramer_numerators
#print axioms Erdos132.FivePinProjection.unique_coordinates
#print axioms Erdos132.FivePinProjection.antipodal_sum
#print axioms Erdos132.FivePinProjection.projected_norm
#print axioms Erdos132.FivePinProjection.axial_difference
