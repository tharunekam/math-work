import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Erdos132.LacunaryLineRoots
open scoped BigOperators

/-- On one integer line, a six-term Laurent sum whose signed exponent span
is at most four has at most four roots of the form 4^j, unless every such
input is a root. A single non-root suffices to exclude that alternative. -/
theorem card_le_four (T : Finset ℤ) (c : Fin 6 → ℝ) (w : Fin 6 → ℤ) (lo : ℤ)
    (window : ∀ i, lo ≤ w i ∧ w i ≤ lo + 4)
    (roots : ∀ j ∈ T, ∑ i, c i * ((4 : ℝ)^j)^(w i) = 0)
    (probe : ∃ j : ℤ, ∑ i, c i * ((4 : ℝ)^j)^(w i) ≠ 0) :
    T.card ≤ 4 := by
  classical
  let d : Fin 6 → ℕ := fun i => (w i - lo).toNat
  have width (i : Fin 6) : (d i : ℤ) + lo = w i := by
    have h := (window i).1
    dsimp only [d]
    omega
  have bound (i : Fin 6) : d i ≤ 4 := by
    have h := window i
    dsimp only [d]
    omega
  let h : ℤ → ℝ := fun j => 4 ^ j
  let P : Polynomial ℝ := ∑ i, Polynomial.monomial (d i) (c i)
  have evaluate (j : ℤ) : P.eval (h j) * (h j)^lo = ∑ i, c i * (h j)^(w i) := by
    have hpos : 0 < h j := by dsimp [h]; positivity
    dsimp only [P]
    rw [Polynomial.eval_finsetSum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Polynomial.eval_monomial, mul_assoc, ← zpow_natCast, ← zpow_add₀ hpos.ne', width i]
  have degree : P.natDegree ≤ 4 := by
    exact Polynomial.natDegree_sum_le_of_forall_le _ _
      (fun i _ => (Polynomial.natDegree_monomial_le (c i)).trans (bound i))
  have nonzero : P ≠ 0 := by
    obtain ⟨j, hj⟩ := probe
    intro hp
    apply hj
    simpa [hp] using (evaluate j).symm
  have zeros : (T.image h).val ⊆ P.roots := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (show x ∈ T.image h from hx)
    apply (Polynomial.mem_roots nonzero).mpr
    have hv : P.eval (h j) * (h j)^lo = 0 := (evaluate j).trans (roots j hj)
    exact (mul_eq_zero.mp hv).resolve_right (zpow_ne_zero _ (zpow_ne_zero j (by norm_num : (4:ℝ) ≠ 0)))
  have hinj : Function.Injective h :=
    (zpow_right_strictMono₀ (by norm_num : (1:ℝ)<4)).injective
  have size := Polynomial.card_le_degree_of_subset_roots zeros
  rw [Finset.card_image_of_injective T hinj] at size
  exact size.trans degree

end Erdos132.LacunaryLineRoots
#print axioms Erdos132.LacunaryLineRoots.card_le_four
