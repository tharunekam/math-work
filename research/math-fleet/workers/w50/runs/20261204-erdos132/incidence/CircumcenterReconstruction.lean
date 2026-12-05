import Mathlib

namespace Erdos132.CircumcenterReconstruction

/-- Equal squared distances give a linear equation in the center. -/
theorem bisector (x y a b c d : ℝ)
    (h : (x-a)^2+(y-b)^2 = (x-c)^2+(y-d)^2) :
    2*(c-a)*x + 2*(d-b)*y = c^2+d^2-a^2-b^2 := by
  linear_combination h

/-- Cramer's rule without any square-root or extension-field operation. -/
theorem coordinates (x y a b c d e f : ℝ)
    (h₁ : (x-a)^2+(y-b)^2 = (x-c)^2+(y-d)^2)
    (h₂ : (x-a)^2+(y-b)^2 = (x-e)^2+(y-f)^2)
    (det : (c-a)*(f-b)-(d-b)*(e-a) ≠ 0) :
    x = ((c^2+d^2-a^2-b^2)*(f-b)-(e^2+f^2-a^2-b^2)*(d-b)) /
        (2*((c-a)*(f-b)-(d-b)*(e-a))) ∧
    y = ((c-a)*(e^2+f^2-a^2-b^2)-(e-a)*(c^2+d^2-a^2-b^2)) /
        (2*((c-a)*(f-b)-(d-b)*(e-a))) := by
  have u := bisector x y a b c d h₁
  have v := bisector x y a b e f h₂
  have nz : 2*((c-a)*(f-b)-(d-b)*(e-a)) ≠ 0 := mul_ne_zero (by norm_num) det
  constructor
  · apply (eq_div_iff nz).2
    linear_combination (f-b)*u - (d-b)*v
  · apply (eq_div_iff nz).2
    linear_combination (c-a)*v - (e-a)*u

/-- A circumcenter of three noncollinear sites cannot introduce any new
coordinate field. The determinant condition is explicit; the geometric
noncollinearity bridge is a separate obligation. -/
theorem closed (K : Subfield ℝ) (x y a b c d e f : ℝ)
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K)
    (he : e ∈ K) (hf : f ∈ K)
    (h₁ : (x-a)^2+(y-b)^2 = (x-c)^2+(y-d)^2)
    (h₂ : (x-a)^2+(y-b)^2 = (x-e)^2+(y-f)^2)
    (det : (c-a)*(f-b)-(d-b)*(e-a) ≠ 0) :
    x ∈ K ∧ y ∈ K := by
  obtain ⟨hx,hy⟩ := coordinates x y a b c d e f h₁ h₂ det
  have two : (2 : ℝ) ∈ K := by
    simpa only [one_add_one_eq_two] using K.add_mem K.one_mem K.one_mem
  have p := K.sub_mem (K.sub_mem (K.add_mem (K.pow_mem hc 2) (K.pow_mem hd 2))
    (K.pow_mem ha 2)) (K.pow_mem hb 2)
  have q := K.sub_mem (K.sub_mem (K.add_mem (K.pow_mem he 2) (K.pow_mem hf 2))
    (K.pow_mem ha 2)) (K.pow_mem hb 2)
  have ca := K.sub_mem hc ha
  have db := K.sub_mem hd hb
  have ea := K.sub_mem he ha
  have fb := K.sub_mem hf hb
  have denom := K.mul_mem two (K.sub_mem (K.mul_mem ca fb) (K.mul_mem db ea))
  constructor
  · rw [hx]
    exact K.div_mem (K.sub_mem (K.mul_mem p fb) (K.mul_mem q db)) denom
  · rw [hy]
    exact K.div_mem (K.sub_mem (K.mul_mem ca q) (K.mul_mem ea p)) denom

end Erdos132.CircumcenterReconstruction
#print axioms Erdos132.CircumcenterReconstruction.bisector
#print axioms Erdos132.CircumcenterReconstruction.coordinates
#print axioms Erdos132.CircumcenterReconstruction.closed
