import Mathlib

namespace Erdos132.ThreeAntipodalPairs

/-- The unit vectors are (1,0), (A,S) and (B,T). The functions a,b,c
are twice their pair dot products, and the X functions use a planar observer. -/
theorem unit_gram (A S B T : ℝ)
    (hA : A^2+S^2=1) (hB : B^2+T^2=1) :
    let a := 2*A
    let b := 2*B
    let c := 2*(A*B+S*T)
    4+a*b*c-a^2-b^2-c^2=0 := by
  dsimp
  linear_combination 4*(B^2-1)*hA - 4*S^2*hB

theorem radial (A S x y : ℝ) (hA : A^2+S^2=1) :
    let a := 2*A
    let X := 2*x
    let Y := 2*(A*x+S*y)
    (4-a^2)*(x^2+y^2)=X^2-a*X*Y+Y^2 := by
  dsimp
  linear_combination -4*y^2*hA

theorem third_projection (A S B T x y : ℝ) (hA : A^2+S^2=1) :
    let a := 2*A
    let b := 2*B
    let c := 2*(A*B+S*T)
    let X := 2*x
    let Y := 2*(A*x+S*y)
    let Z := 2*(B*x+T*y)
    (4-a^2)*Z=(2*b-a*c)*X+(2*c-a*b)*Y := by
  dsimp
  linear_combination -8*T*y*hA

theorem bisector_norm (A S t : ℝ) (hA : A^2+S^2=1) :
    (t*(1+A))^2+(t*S)^2=t^2*(2+2*A) := by
  linear_combination t^2*hA

theorem bisector_projections (A S B T t : ℝ) (hA : A^2+S^2=1) :
    let x := t*(1+A)
    let y := t*S
    (2*x=2*(A*x+S*y)) ∧
      (2*(B*x+T*y)=t*(2*B+2*(A*B+S*T))) := by
  dsimp
  constructor
  · linear_combination -2*t*hA
  · ring

/-- With the first moment real and the imaginary part of the second
moment nonzero, matching moments give identical phases or a vertical
reflected pair. The geometric argument excludes the second possibility. -/
theorem reflection_from_two_moments {x y u v A B : ℝ}
    (unit₁ : x^2+y^2=1) (unit₂ : u^2+v^2=1) (first : x=u)
    (second : A*(x^2-y^2)+2*B*x*y=A*(u^2-v^2)+2*B*u*v)
    (hB : B≠0) : (u=x ∧ v=y) ∨ (x=0 ∧ u=0 ∧ v=-y) := by
  subst u
  have h : (v-y)*(v+y)=0 := by
    linear_combination unit₂-unit₁
  rcases mul_eq_zero.mp h with h | h
  · left
    exact ⟨rfl, sub_eq_zero.mp h⟩
  · have hv : v=-y := by linarith
    rw [hv] at second
    have m : B*x*y=0 := by linear_combination second/4
    rcases mul_eq_zero.mp m with m | m
    · have hx := (mul_eq_zero.mp m).resolve_left hB
      exact Or.inr ⟨hx,hx,hv⟩
    · left
      exact ⟨rfl, by linarith⟩

#print axioms unit_gram
#print axioms third_projection
#print axioms reflection_from_two_moments

end Erdos132.ThreeAntipodalPairs
