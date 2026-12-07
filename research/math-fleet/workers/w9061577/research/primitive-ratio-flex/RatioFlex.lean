import Mathlib

namespace W9061577.RatioFlex

def form {K : Type*} [CommRing K] (a b n x y z : K) : K :=
  a*x^3-y^3-b*x*z^2+y*z^2-n*z^3

def hessian {K : Type*} [CommRing K] (a b n x y z : K) : K :=
  3*a*x*y*(b*x-y+3*n*z)-a*x*z^2+b^2*y*z^2

theorem form_scale {K : Type*} [CommRing K] (a b n c x y z : K) :
    form a b n (c*x) (c*y) (c*z) = c^3 * form a b n x y z := by
  unfold form
  ring

theorem hessian_scale {K : Type*} [CommRing K] (a b n c x y z : K) :
    hessian a b n (c*x) (c*y) (c*z) = c^3 * hessian a b n x y z := by
  unfold hessian
  ring

/-- Two affine charts suffice. In the remaining class [0:1:0] the cubic has
value -1, independent of its coefficients. -/
def Clear {K : Type*} [CommRing K] (a b n : K) : Prop :=
  (∀ x y : K, ¬ (form a b n x y 1=0 ∧ hessian a b n x y 1=0)) ∧
   ∀ y : K, ¬ (form a b n 1 y 0=0 ∧ hessian a b n 1 y 0=0)

theorem only_zero {K : Type*} [Field K] (a b n x y z : K)
    (hc : Clear a b n) (hf : form a b n x y z=0)
    (hh : hessian a b n x y z=0) : x=0 ∧ y=0 ∧ z=0 := by
  have scaled (c : K) :
      form a b n (c*x) (c*y) (c*z)=0 ∧ hessian a b n (c*x) (c*y) (c*z)=0 := by
    rw [form_scale, hessian_scale, hf, hh]
    simp
  by_cases hz : z=0
  · subst z
    by_cases hx : x=0
    · subst x
      have hy : y=0 := by simpa [form] using hf
      exact ⟨rfl,hy,rfl⟩
    · have hs := scaled x⁻¹
      simp only [inv_mul_cancel₀ hx, mul_zero] at hs
      exact False.elim (hc.2 _ hs)
  · have hs := scaled z⁻¹
    simp only [inv_mul_cancel₀ hz] at hs
    exact False.elim (hc.1 _ _ hs)

set_option maxRecDepth 4096 in
theorem one_five : Clear (126 : ZMod 11) 6 210768 := by
  unfold Clear
  decide

set_option maxRecDepth 4096 in
theorem five_eleven : Clear (1456 : ZMod 19) 16 210768 := by
  unfold Clear
  decide

end W9061577.RatioFlex
