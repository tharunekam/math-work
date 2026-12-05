import PlanarGram
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace Erdos132.PositiveGram

open Erdos132.PlanarGram

noncomputable def chart (a t C u v : ℝ) : Plane :=
  !₂[u / a, (a^2*v-C*u)/(a*t)]

def dot (p q : Plane) : ℝ := p 0*q 0 + p 1*q 1

theorem chart_dot {a t C u v x y : ℝ} (ha : a ≠ 0) (ht : t ≠ 0) :
    dot (chart a t C u v) (chart a t C x y) =
      (t^2*u*x + (a^2*v-C*u)*(a^2*y-C*x))/(a^2*t^2) := by
  simp [dot, chart]
  field_simp
  <;> ring

theorem dot_from_minor {A B C H g u v x y : ℝ}
    (hA : 0 < A) (hH : 0 < H) (det : H = A*B-C^2)
    (minor : H*g = B*u*x-C*(u*y+v*x)+A*v*y) :
    dot (chart (Real.sqrt A) (Real.sqrt H) C u v)
        (chart (Real.sqrt A) (Real.sqrt H) C x y) = g := by
  rw [chart_dot (Real.sqrt_pos.mpr hA).ne' (Real.sqrt_pos.mpr hH).ne',
      Real.sq_sqrt hA.le, Real.sq_sqrt hH.le]
  apply (div_eq_iff (mul_ne_zero hA.ne' hH.ne')).mpr
  linear_combination -A*minor + u*x*det

theorem sqDist_dot (p q : Plane) :
    sqDist p q = dot p p + dot q q - 2*dot p q := by
  rw [sqDist_coords]
  unfold dot
  ring

noncomputable def dividePoint (k : ℝ) (p : Plane) : Plane :=
  !₂[p 0 / k, p 1 / k]

theorem sqDist_dividePoint (p q : Plane) {k : ℝ} (hk : k ≠ 0) :
    sqDist (dividePoint k p) (dividePoint k q) = sqDist p q / k^2 := by
  rw [sqDist_coords, sqDist_coords]
  simp [dividePoint]
  field_simp
  <;> ring

/-- An invertible positive frame and its bordered Gram identities construct a planar realization. -/
theorem realize {I : Type*} (D G : I → I → ℝ) (U V : I → ℝ) {A B C H k : ℝ}
    (hA : 0 < A) (hH : 0 < H) (hk : 0 < k) (det : H = A*B-C^2)
    (minor : ∀ i j, H*G i j = B*U i*U j - C*(U i*V j+V i*U j) + A*V i*V j)
    (polar : ∀ i j, G i i+G j j-2*G i j = k*D i j) :
    ∃ p : I → Plane, ∀ i j, sqDist (p i) (p j) = D i j := by
  let q := fun i => chart (Real.sqrt A) (Real.sqrt H) C (U i) (V i)
  have gram (i j) : dot (q i) (q j) = G i j :=
    dot_from_minor hA hH det (minor i j)
  refine ⟨fun i => dividePoint (Real.sqrt k) (q i), ?_⟩
  intro i j
  rw [sqDist_dividePoint _ _ (Real.sqrt_pos.mpr hk).ne', sqDist_dot,
    gram, gram, gram, polar, Real.sq_sqrt hk.le]
  field_simp

/-- Nonzero off-diagonal squared distances make the realized labels genuine distinct sites. -/
theorem realize_injective {I : Type*} (p : I → Plane) (D : I → I → ℝ)
    (metric : ∀ i j, sqDist (p i) (p j) = D i j)
    (separated : ∀ i j, i ≠ j → D i j ≠ 0) : Function.Injective p := by
  intro i j equal
  by_contra different
  apply separated i j different
  rw [← metric, equal]
  simp [sqDist]

end Erdos132.PositiveGram

#print axioms Erdos132.PositiveGram.chart_dot
#print axioms Erdos132.PositiveGram.dot_from_minor
#print axioms Erdos132.PositiveGram.sqDist_dot
#print axioms Erdos132.PositiveGram.sqDist_dividePoint
#print axioms Erdos132.PositiveGram.realize
#print axioms Erdos132.PositiveGram.realize_injective
