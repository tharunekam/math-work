import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open Finset
open scoped BigOperators

namespace E138Regularity.PhysicalProbeSampling

/-- An actual bijection from a finite family of rectangular cells to the
original sites preserves the marked mass. Some cell retains the full
global density, even when all cell sizes and strides vary. -/
theorem select_positive_original_box {I X : Type*} [Fintype I] [Nonempty I] [Fintype X] [DecidableEq X]
    (B : I → Type*) [∀ i, Fintype (B i)] (place : ((i : I) × B i) → X)
    (bij : Function.Bijective place) (A : Finset X) {δ : ℝ}
    (mass : δ*(Fintype.card X:ℝ)≤A.card) :
    ∃ i, δ*(Fintype.card (B i):ℝ) ≤
      ((Finset.univ.filter (fun t : B i => place ⟨i,t⟩ ∈ A)).card:ℝ) := by
  classical
  let w (x : X) := if x ∈ A then (1:ℝ) else 0
  have inside : (∑ x, w x)=(A.card:ℝ) := by simp [w,Finset.sum_boole]
  have total : (∑ i, ∑ t : B i, w (place ⟨i,t⟩))=(A.card:ℝ) := by
    rw [← Fintype.sum_sigma (fun z : (i : I) × B i => w (place z)),bij.sum_comp,inside]
  have vol : (∑ i, (Fintype.card (B i):ℝ))=(Fintype.card X:ℝ) := by
    exact_mod_cast (by simpa only [Fintype.card_sigma] using
      Fintype.card_congr (Equiv.ofBijective place bij) : (∑ i, Fintype.card (B i))=Fintype.card X)
  by_contra! bad
  have poor (i : I) : (∑ t : B i, w (place ⟨i,t⟩))<δ*(Fintype.card (B i):ℝ) := by
    simpa only [w,Finset.sum_boole] using bad i
  have allPoor := Finset.sum_lt_sum_of_nonempty (s:=Finset.univ) Finset.univ_nonempty
    (fun i _ => poor i)
  rw [total,←Finset.mul_sum,vol] at allPoor
  exact mass.not_gt allPoor

end E138Regularity.PhysicalProbeSampling
