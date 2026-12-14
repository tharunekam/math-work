import Mathlib

namespace Erdos552

def templateInternal (a b e : Bool) : ℕ :=
  if a && b && e then 1 else 0

def templateOtherInternal (a b e : Bool) : ℕ :=
  if a && b && !e then 1 else 0

def templateOtherCross (a b e : Bool) : ℕ :=
  if (a != b) && !e then 1 else 0

theorem template_hall_triangle (a b c x y z : Bool)
    (ht : (x && y && z) = false) :
    templateInternal a b x + templateInternal b c y + templateInternal c a z ≤
      2*(templateOtherInternal a b x + templateOtherInternal b c y +
        templateOtherInternal c a z) +
      templateOtherCross a b x + templateOtherCross b c y + templateOtherCross c a z := by
  cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;>
    simp_all [templateInternal,templateOtherInternal,templateOtherCross]

theorem template_hall_sum {ι : Type*} (s : Finset ι)
    (a b c x y z : ι → Bool)
    (ht : ∀ i ∈ s, (x i && y i && z i) = false) :
    (∑ i ∈ s, (templateInternal (a i) (b i) (x i) +
      templateInternal (b i) (c i) (y i) + templateInternal (c i) (a i) (z i))) ≤
    2*(∑ i ∈ s, (templateOtherInternal (a i) (b i) (x i) +
      templateOtherInternal (b i) (c i) (y i) + templateOtherInternal (c i) (a i) (z i))) +
      ∑ i ∈ s, (templateOtherCross (a i) (b i) (x i) +
      templateOtherCross (b i) (c i) (y i) + templateOtherCross (c i) (a i) (z i)) := by
  have hs := Finset.sum_le_sum (s := s) (fun i hi =>
    template_hall_triangle (a i) (b i) (c i) (x i) (y i) (z i) (ht i hi))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs ⊢
  omega

theorem template_odd_scalar_rounding (m V P δ ε : ℝ)
    (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hδ : 0 ≤ δ) (he : 0 ≤ 1+δ-ε)
    (hgap : 4*δ ≤ 3*ε)
    (hv : V ≤ m*(1-m))
    (hp : (3-δ)*m^2-(1+δ-ε)*V ≤ P)
    (hε : ε ≤ 4) :
    (3-δ)*(m-1/3) ≤ P := by
  have h1 := mul_nonneg he (sub_nonneg.mpr hv)
  have h2 := mul_nonneg (sub_nonneg.mpr hε) (sq_nonneg (m-1/2))
  nlinarith only [hp,h1,h2,hgap]

theorem template_odd_jensen (V Q δ : ℝ)
    (hv : 0 ≤ V) (hδ : δ ≤ 1/3)
    (hQ : -(1+δ)*V ≤ Q) :
    0 ≤ Q+(3-δ)/2*V := by
  have h := mul_nonneg hv (show 0 ≤ 1-3*δ by linarith)
  nlinarith only [h,hQ]

end Erdos552

#print axioms Erdos552.template_hall_triangle
#print axioms Erdos552.template_hall_sum
#print axioms Erdos552.template_odd_scalar_rounding
#print axioms Erdos552.template_odd_jensen
