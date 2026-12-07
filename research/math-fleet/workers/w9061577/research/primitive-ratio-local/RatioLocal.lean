import Mathlib

namespace W9061577.RatioLocal

def normForm {K : Type*} [CommRing K] (n y z : K) : K := y^3-y*z^2+n*z^3

theorem projective_equation {K : Type*} [CommRing K] (a b n x y z : K) :
    a*x^3-y^3-b*x*z^2+y*z^2-n*z^3=0 ↔
      x*(a*x^2-b*z^2)=normForm n y z := by
  unfold normForm
  constructor <;> intro h <;> linear_combination h

theorem norm_homogeneous {K : Type*} [CommRing K] (n y z c : K) :
    normForm n (c*y) (c*z) = c^3*normForm n y z := by
  unfold normForm
  ring

theorem valuation_cofactor (u v : ℤ) :
    u^3+v^3=(u+v)*(3*u^2+(u+v)*(v-2*u)) := by ring

def SmoothAffine {K : Type*} [CommRing K] (u v n x y : K) : Prop :=
  (u^3+v^3)*x^3-y^3-(u+v)*x+y-n=0 ∧
  (3*(u^3+v^3)*x^2-(u+v)≠0 ∨ -3*y^2+1≠0)

set_option maxRecDepth 4096 in
theorem affine_five : ∀ u v : ZMod 5, u+v≠0 →
    ∃ x y : ZMod 5, SmoothAffine u v 210768 x y := by
  unfold SmoothAffine
  decide

set_option maxRecDepth 4096 in
theorem affine_seven : ∀ u v : ZMod 7, u+v≠0 →
    ∃ x y : ZMod 7, SmoothAffine u v 210768 x y := by
  unfold SmoothAffine
  decide

set_option maxRecDepth 4096 in
theorem every_inert_constant_five : ∀ n : ZMod 5, (∀ t : ZMod 5, t^3-t ≠ n) →
    ∀ u v : ZMod 5, u+v≠0 → ∃ x y : ZMod 5, SmoothAffine u v n x y := by
  unfold SmoothAffine
  decide

set_option maxRecDepth 4096 in
theorem every_inert_constant_seven : ∀ n : ZMod 7, (∀ t : ZMod 7, t^3-t ≠ n) →
    ∀ u v : ZMod 7, u+v≠0 → ∃ x y : ZMod 7, SmoothAffine u v n x y := by
  unfold SmoothAffine
  decide

end W9061577.RatioLocal
