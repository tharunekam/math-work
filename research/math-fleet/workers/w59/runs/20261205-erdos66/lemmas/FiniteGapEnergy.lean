import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

noncomputable section

namespace Erdos66Work

variable {G : Type*} [Fintype G] [AddCommGroup G]

/-- Weighted number of ordered differences of size h, for real weights. -/
def gapWeight (a : G → ℝ) (h : G) : ℝ :=
  ∑ x : G, a x * a (x + h)

/-- Weighted number of ordered sums of size n. -/
def sumWeight (a : G → ℝ) (n : G) : ℝ :=
  ∑ x : G, a x * a (n - x)

private def parallelogramEquiv : G × G × G ≃ G × G × G where
  toFun := fun ⟨n, x, y⟩ => (y - x, x, n - y)
  invFun := fun ⟨h, x, v⟩ => (v + (x + h), x, x + h)
  left_inv := by
    rintro ⟨n, x, y⟩
    dsimp
    apply Prod.ext
    · dsimp
      abel
    · apply Prod.ext
      · rfl
      · dsimp
        abel
  right_inv := by
    rintro ⟨h, x, v⟩
    dsimp
    apply Prod.ext
    · dsimp
      abel
    · apply Prod.ext
      · rfl
      · dsimp
        abel

/-- Keep all repeated-gap contributions in the exact finite energy identity. -/
theorem sumWeight_energy_eq_gapWeight_energy (a : G → ℝ) :
    ∑ n : G, (sumWeight a n) ^ 2 = ∑ h : G, (gapWeight a h) ^ 2 := by
  classical
  let term : G × G × G → ℝ := fun p =>
    (a p.2.1 * a (p.2.1 + p.1)) * (a p.2.2 * a (p.2.2 + p.1))
  calc
    _ = ∑ p : G × G × G, term (parallelogramEquiv p) := by
      simp only [sumWeight, pow_two, Finset.sum_mul, Finset.mul_sum,
        Fintype.sum_prod_type, term, parallelogramEquiv, Equiv.coe_fn_mk]
      apply Finset.sum_congr rfl
      intro n _
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      rw [show x + (y - x) = y by abel, show n - y + (y - x) = n - x by abel]
      ring
    _ = ∑ p : G × G × G, term p := Equiv.sum_comp parallelogramEquiv term
    _ = _ := by
      simp only [gapWeight, pow_two, Fintype.sum_prod_type, term,
        Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring

/-- An arbitrary family of lags gives a certified lower bound; no counting
of elements outside the selected family is needed. -/
theorem gaps_le_sumWeight_energy (a : G → ℝ) (lags : Finset G) :
    ∑ h ∈ lags, (gapWeight a h) ^ 2 ≤ ∑ n : G, (sumWeight a n) ^ 2 := by
  rw [sumWeight_energy_eq_gapWeight_energy]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun h _ _ => sq_nonneg (gapWeight a h))

end Erdos66Work

#print axioms Erdos66Work.sumWeight_energy_eq_gapWeight_energy
#print axioms Erdos66Work.gaps_le_sumWeight_energy
