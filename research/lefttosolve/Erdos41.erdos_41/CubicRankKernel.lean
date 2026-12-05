module
public import Mathlib.Tactic.Ring
public import Init.Omega

@[expose] public section

namespace Erdos41.CubicRankKernel

/-- The rank parameters are offset in two symmetric directions and in the sum
of those directions. This computes the exact obstruction before choosing them. -/
theorem signed_moment_identity (x a b c : Int) :
    (x+a+b-c)^3 + (x-a+c)^3 + (x-b+c)^3 -
      ((x+a+c)^3 + (x-a-b-c)^3 + (x+b+c)^3) =
        6*(a+b)*(a*b-4*x*c) := by ring

theorem signed_square_identity (x a b c : Int) :
    (x+a+b-c)^2 + (x-a+c)^2 + (x-b+c)^2 -
      ((x+a+c)^2 + (x-a-b-c)^2 + (x+b+c)^2) = -8*c*(a+b) := by ring

/-- When x=k*l, a=2*l*t, b=2*k*t and c=t², the cubic difference vanishes. -/
theorem product_template (k l t : Int) :
    let x := k*l
    let a := 2*l*t
    let b := 2*k*t
    let c := t*t
    (x+a+b-c)^3 + (x-a+c)^3 + (x-b+c)^3 =
      (x+a+c)^3 + (x-a-b-c)^3 + (x+b+c)^3 := by
  dsimp
  ring

theorem strict_order (x a b c : Int) (c0 : 0 < c) (ca : 2*c < a) (ab : a < b) :
    x-a-b-c < x-b+c ∧ x-b+c < x-a+c ∧ x-a+c < x+a+c ∧
      x+a+c < x+b+c ∧ x+b+c < x+a+b-c := by omega

theorem model_identity (w u v x a b c : Int) (h : a*b=4*x*c) :
    let f := fun (n : Int) => w*n^3+u*n+v
    f (x+a+b-c)+f (x-a+c)+f (x-b+c) =
      f (x+a+c)+f (x-a-b-c)+f (x+b+c) := by
  dsimp
  have h3 := signed_moment_identity x a b c
  rw [h] at h3
  have zero3 : (x+a+b-c)^3 + (x-a+c)^3 + (x-b+c)^3 =
      (x+a+c)^3 + (x-a-b-c)^3 + (x+b+c)^3 := by
    simp only [sub_self, mul_zero] at h3
    omega
  calc
    _ = w*((x+a+b-c)^3+(x-a+c)^3+(x-b+c)^3) + u*(3*x+c) + 3*v := by ring
    _ = w*((x+a+c)^3+(x-a-b-c)^3+(x+b+c)^3) + u*(3*x+c) + 3*v := by rw [zero3]
    _ = _ := by ring

/-- The pair-sum substitution on the elliptic equal-sum/product curve. -/
theorem transformed_cubes (u v w : Int) :
    let s := u+v+w
    (s-2*u)^3+(s-2*v)^3+(s-2*w)^3 = s^3-24*u*v*w := by
  dsimp
  ring

end Erdos41.CubicRankKernel

#print axioms Erdos41.CubicRankKernel.signed_moment_identity
#print axioms Erdos41.CubicRankKernel.product_template
#print axioms Erdos41.CubicRankKernel.model_identity
#print axioms Erdos41.CubicRankKernel.transformed_cubes
