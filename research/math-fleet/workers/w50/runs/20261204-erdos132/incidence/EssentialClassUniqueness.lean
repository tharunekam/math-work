import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Erdos132.EssentialClassUniqueness

/-- Fixed incidence of each pin with the other reflection axis forces
the identical scaling ratio for their common Apollonius circle. -/
theorem equal_multiplier {u v r dot h k : ℝ} (nu : 0<u)
    (axis₁ : 2*dot=u+r) (axis₂ : 2*dot=v+r)
    (inverse₁ : h*u=r) (inverse₂ : k*v=r) : h=k := by
  have same : v=u := by linarith only [axis₁,axis₂]
  rw [same] at inverse₂
  have prod : (h-k)*u=0 := by linear_combination inverse₁-inverse₂
  exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right nu.ne')

/-- A positive base-field multiplier cannot be a nontrivial quadratic conjugate
ratio fixed by its conjugation. The ring map need only square to the identity at x. -/
theorem fixed_ratio {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (σ : K →+* K) {x h : K}
    (nx : x≠0) (positive : 0<h) (fixed : σ h=h) (image : σ x=h*x)
    (twice : σ (σ x)=x) : h=1 := by
  have htwice : h*(h*x)=x := by
    calc
      h*(h*x) = σ (h*x) := by rw [map_mul,fixed,image]
      _ = σ (σ x) := congrArg σ image.symm
      _ = x := twice
  have prod : (h^2-1)*x=0 := by linear_combination htwice
  have sq := (mul_eq_zero.mp prod).resolve_right nx
  have factor : (h-1)*(h+1)=0 := by linear_combination sq
  exact sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right (by linarith only [positive]))

end Erdos132.EssentialClassUniqueness
#print axioms Erdos132.EssentialClassUniqueness.equal_multiplier
#print axioms Erdos132.EssentialClassUniqueness.fixed_ratio
