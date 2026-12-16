import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

namespace SparseLaplacian

open scoped BigOperators
variable {ι ε K : Type*} [DecidableEq ι] [Fintype ε] [Field K]

def incidence (src dst : ε → ι) : Matrix ι ε K :=
  fun i e => (if i = src e then 1 else 0) - (if i = dst e then 1 else 0)

def fit (src dst : ε → ι) : Matrix ι ι K :=
  incidence src dst * (fun e i => -(incidence (K := K) src dst i e))

def joins (src dst : ε → ι) (i j : ι) (e : ε) : Prop :=
  (i = src e ∧ j = dst e) ∨ (j = src e ∧ i = dst e)

theorem off_diagonal (src dst : ε → ι) (i j : ι) (hne : i ≠ j) :
    fit (K := K) src dst i j =
      ∑ e, if ((i = src e ∧ j = dst e) ∨ (j = src e ∧ i = dst e))
        then (1 : K) else 0 := by
  classical
  change (∑ e, incidence src dst i e * -(incidence src dst j e)) = _
  apply Finset.sum_congr rfl
  intro e _
  by_cases h₁ : i = src e <;> by_cases h₂ : i = dst e <;>
    by_cases h₃ : j = src e <;> by_cases h₄ : j = dst e <;>
    simp_all [incidence]

theorem edge_entry (src dst : ε → ι) (i j : ι) (hne : i ≠ j)
    (e₀ : ε) (edge : joins src dst i j e₀)
    (unique : ∀ e, joins src dst i j e → e = e₀) :
    fit (K := K) src dst i j = 1 := by
  classical
  rw [off_diagonal src dst i j hne]
  let P := joins src dst i j
  change (∑ e, if P e then (1 : K) else 0) = 1
  calc
    _ = (if P e₀ then (1 : K) else 0) := by
      apply Finset.sum_eq_single e₀
      · intro e _ he
        have hp : ¬ P e := fun h => he (unique e h)
        simp [hp]
      · simp
    _ = _ := if_pos edge

theorem nonedge_entry (src dst : ε → ι) (i j : ι) (hne : i ≠ j)
    (absent : ∀ e, ¬ joins src dst i j e) :
    fit (K := K) src dst i j = 0 := by
  classical
  rw [off_diagonal src dst i j hne]
  apply Finset.sum_eq_zero
  intro e _
  exact if_neg (absent e)

theorem rank_le_edges [Fintype ι] (src dst : ε → ι) :
    (fit (K := K) src dst).rank ≤ Fintype.card ε :=
  (Matrix.rank_mul_le_left (incidence src dst) _).trans (Matrix.rank_le_width _)

end SparseLaplacian

#print axioms SparseLaplacian.off_diagonal
#print axioms SparseLaplacian.edge_entry
#print axioms SparseLaplacian.nonedge_entry
#print axioms SparseLaplacian.rank_le_edges
