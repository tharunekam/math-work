import Mathlib

/-! Soundness of the two linear-algebra certificates in the nine-vertex router. -/
namespace W160Router
open scoped BigOperators
variable {X I J : Type*} [Fintype X] [Fintype I] [Fintype J]

noncomputable def dot (f w : X → ℝ) : ℝ := ∑ x, f x * w x

/-- A nonnegative linear combination is valid wherever all input halfspaces are valid. -/
theorem farkas (rows : J → X → ℝ) (weights : J → ℝ) (goal w : X → ℝ)
    (hweights : ∀ j, 0 ≤ weights j)
    (hcoeff : ∀ x, goal x = ∑ j, weights j * rows j x)
    (hrows : ∀ j, 0 ≤ dot (rows j) w) : 0 ≤ dot goal w := by
  have eqn : dot goal w = ∑ j, weights j * dot (rows j) w := by
    unfold dot
    simp_rw [hcoeff, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, mul_assoc]
  rw [eqn]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hweights j) (hrows j)

/-- Any input satisfying the certified facet inequalities lies in the given simplex. -/
theorem reconstruct [DecidableEq X] (vertices facets : I → X → ℝ) (w : X → ℝ)
    (hvertex : ∀ i, (∑ x, vertices i x) = 1) (hmass : (∑ x, w x) = 1)
    (hfacets : ∀ i, 0 ≤ dot (facets i) w)
    (hinverse : ∀ x y, (∑ i, vertices i x * facets i y) = (if x = y then 1 else 0)) :
    ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧
      ∀ x, (∑ i, a i * vertices i x) = w x := by
  let a (i : I) := dot (facets i) w
  have coord (x : X) : (∑ i, a i * vertices i x) = w x := by
    calc
      _ = ∑ i, ∑ y, (vertices i x * facets i y) * w y := by
        simp only [a, dot, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => by ring
      _ = ∑ y, (∑ i, vertices i x * facets i y) * w y := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
      _ = w x := by
        simp_rw [hinverse]
        simp [ite_mul]
  refine ⟨a, hfacets, ?_, coord⟩
  calc
    (∑ i, a i) = ∑ i, a i * (∑ x, vertices i x) := by simp [hvertex]
    _ = ∑ x, ∑ i, a i * vertices i x := by simp only [Finset.mul_sum]; exact Finset.sum_comm
    _ = 1 := by simp_rw [coord]; exact hmass

end W160Router
