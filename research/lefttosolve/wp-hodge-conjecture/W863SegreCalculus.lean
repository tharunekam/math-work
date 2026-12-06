import W863LinearPlanes
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Segre coordinates and Hermitian projectors in the exact ambient types of the
registered Hodge statement. Both partial traces recover the factors. -/

namespace W863SegreCalculus

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1 W863LinearPlanes
open scoped BigOperators

def dim (a b : ℕ) := a * (b + 1) + b

theorem dim_succ (a b : ℕ) : dim a b + 1 = (a + 1) * (b + 1) := by
  unfold dim
  ring

def index (a b : ℕ) : Fin (a + 1) × Fin (b + 1) ≃ Fin (dim a b + 1) :=
  finProdFinEquiv.trans (finCongr (dim_succ a b).symm)

noncomputable def tensor {a b : ℕ} (z : Coordinates a) (w : Coordinates b) : Coordinates (dim a b) :=
  fun k => z ((index a b).symm k).1 * w ((index a b).symm k).2

theorem tensor_apply {a b : ℕ} (z : Coordinates a) (w : Coordinates b)
    (i : Fin (a + 1)) (j : Fin (b + 1)) : tensor z w (index a b (i, j)) = z i * w j := by
  simp only [tensor, Equiv.symm_apply_apply]

theorem tensor_ne_zero {a b : ℕ} {z : Coordinates a} {w : Coordinates b}
    (hz : z ≠ 0) (hw : w ≠ 0) : tensor z w ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  intro h
  apply mul_ne_zero hi hj
  exact (tensor_apply z w i j).symm.trans (congrFun h (index a b (i, j)))

noncomputable def matrixTensor {a b : ℕ} (M : HSpace a) (N : HSpace b) : HSpace (dim a b) :=
  fun p => M (((index a b).symm p.1).1, ((index a b).symm p.2).1) *
    N (((index a b).symm p.1).2, ((index a b).symm p.2).2)

theorem tensor_norm {a b : ℕ} (z : Coordinates a) (w : Coordinates b) :
    (∑ k, tensor z w k * star (tensor z w k)) =
      (∑ i, z i * star (z i)) * ∑ j, w j * star (w j) := by
  calc
    _ = ∑ p : Fin (a + 1) × Fin (b + 1),
        (z p.1 * w p.2) * star (z p.1 * w p.2) :=
      (index a b).symm.sum_comp _
    _ = _ := by
      rw [Fintype.sum_prod_type, Fintype.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [star_mul]
      ring

/-- The Segre product of projector matrices is exactly the projector of the tensor vector. -/
theorem projPt_tensor {a b : ℕ} (z : Coordinates a) (w : Coordinates b) :
    projPt (tensor z w) = matrixTensor (projPt z) (projPt w) := by
  funext p
  change tensor z w p.1 * star (tensor z w p.2) / (∑ k, tensor z w k * star (tensor z w k)) = _
  rw [tensor_norm]
  simp only [projPt, matrixTensor, tensor, star_mul, div_eq_mul_inv, mul_inv_rev]
  ring

noncomputable def trace {n : ℕ} (M : HSpace n) : ℂ := ∑ i, M (i, i)

theorem trace_projPt {n : ℕ} {z : Coordinates n} (hz : z ≠ 0) : trace (projPt z) = 1 := by
  unfold trace projPt
  rw [← Finset.sum_div, div_self (sum_mul_star_ne_zero hz)]

/-- Trace out the second factor. -/
noncomputable def leftTrace (a b : ℕ) (M : HSpace (dim a b)) : HSpace a :=
  fun p => ∑ j, M (index a b (p.1, j), index a b (p.2, j))

/-- Trace out the first factor. -/
noncomputable def rightTrace (a b : ℕ) (M : HSpace (dim a b)) : HSpace b :=
  fun p => ∑ i, M (index a b (i, p.1), index a b (i, p.2))

theorem leftTrace_matrixTensor {a b : ℕ} (M : HSpace a) (N : HSpace b)
    (hN : trace N = 1) : leftTrace a b (matrixTensor M N) = M := by
  funext p
  simp only [leftTrace, matrixTensor, Equiv.symm_apply_apply, ← Finset.mul_sum]
  change M p * trace N = M p
  rw [hN, mul_one]

theorem rightTrace_matrixTensor {a b : ℕ} (M : HSpace a) (N : HSpace b)
    (hM : trace M = 1) : rightTrace a b (matrixTensor M N) = N := by
  funext p
  simp only [rightTrace, matrixTensor, Equiv.symm_apply_apply, ← Finset.sum_mul]
  change trace M * N p = N p
  rw [hM, one_mul]

theorem trace_projectivize {n : ℕ} (W : Submodule ℂ (Coordinates n)) (M : projectivize W) :
    trace M.val = 1 := by
  obtain ⟨z, _, hz, hM⟩ := M.property
  exact hM ▸ trace_projPt hz

end W863SegreCalculus
