module
public import FleetResearch.W104.A401119.MersenneIntervalCycle
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section

namespace A401119.MersenneCycleMinor
open A401119.MersenneIntervalCycle Matrix Finset
variable {R : Type*} [CommRing R] [Nontrivial R]

theorem permutation_minor_nonzero {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n R) (σ : Equiv.Perm n)
    (h : ∀ i j, A i j = if i = σ j then 1 else 0) : A.det ≠ 0 := by
  classical
  have hm : A.submatrix σ id = 1 := by
    ext i j
    simp [Matrix.submatrix_apply, h, Matrix.one_apply]
  have he := Matrix.det_permute σ A
  rw [hm, Matrix.det_one] at he
  intro hz
  rw [hz, mul_zero] at he
  exact one_ne_zero he

private theorem eq_rotate_iff {k : ℕ} (i j : Fin (k+1)) :
    i = finRotate (k+1) j ↔ i.val=j.val+1 ∨ (i.val=0 ∧ j.val=k) := by
  rcases j with ⟨j,hj⟩
  by_cases hr : j<k
  · rw [finRotate_of_lt hr, Fin.ext_iff]
    change i.val=j+1 ↔ i.val=j+1 ∨ (i.val=0 ∧ j=k)
    omega
  · have he : j=k := by omega
    subst j
    rw [finRotate_last', Fin.ext_iff]
    change i.val=0 ↔ i.val=k+1 ∨ (i.val=0 ∧ k=k)
    have := i.isLt
    omega

/-- A nonsingular principal matrix on the explicit progression of marked vertices. -/
theorem marked_minor_nonzero {L k b : ℕ}
    (hL : 0<L) (hk : 0<k) (hb : 0<b) (hbL : b≤L) :
    (Matrix.of (fun i j : Fin (k+1) =>
        if 0 < backwardDistance (k*L+b) (i.val*L) (j.val*L) ∧
            backwardDistance (k*L+b) (i.val*L) (j.val*L) ≤ L
        then (1:R) else 0)).det ≠ 0 := by
  apply permutation_minor_nonzero _ (finRotate (k+1))
  intro i j
  change (if _ then (1:R) else 0) = if _ then 1 else 0
  simp only [backward_edge hL hk hb hbL (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt),
      eq_rotate_iff]

#print axioms permutation_minor_nonzero
#print axioms marked_minor_nonzero
end A401119.MersenneCycleMinor
