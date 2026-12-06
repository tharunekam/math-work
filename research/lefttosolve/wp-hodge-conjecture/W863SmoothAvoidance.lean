import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-! # General-position choices outside families of lower-dimensional smooth images -/

namespace W863SmoothAvoidance

open Set Module MeasureTheory

/-- Smooth incidence charts with a common strict dimension bound have a dense
complement. The parameter space may differ from chart to chart. -/
theorem dense_avoid {I V : Type*} [Countable I] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (P : I → Type*)
    [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)]
    [∀ i, FiniteDimensional ℝ (P i)] (F : ∀ i, P i → V)
    (smooth : ∀ i, ContDiff ℝ 1 (F i)) (D : ℕ)
    (bound : ∀ i, finrank ℝ (P i) ≤ D) (strict : D < finrank ℝ V) :
    Dense (⋃ i, range (F i))ᶜ := by
  apply dense_compl_of_dimH_lt_finrank
  rw [dimH_iUnion]
  apply lt_of_le_of_lt (iSup_le (fun i => (smooth i).dimH_range_le.trans
    (Nat.cast_le.mpr (bound i))))
  exact Nat.cast_lt.mpr strict

/-- In particular, one may prescribe any nonempty open set of allowed frames. -/
theorem choose_in_open {I V : Type*} [Countable I] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (P : I → Type*)
    [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)]
    [∀ i, FiniteDimensional ℝ (P i)] (F : ∀ i, P i → V)
    (smooth : ∀ i, ContDiff ℝ 1 (F i)) (D : ℕ)
    (bound : ∀ i, finrank ℝ (P i) ≤ D) (strict : D < finrank ℝ V)
    (G : Set V) (hG : IsOpen G) (exists_frame : G.Nonempty) :
    ∃ A ∈ G, ∀ i t, F i t ≠ A := by
  obtain ⟨A, hA, away⟩ :=
    (dense_avoid P F smooth D bound strict).inter_open_nonempty G hG exists_frame
  exact ⟨A, hA, fun i t eq => away (Set.mem_iUnion.mpr ⟨i, t, eq⟩)⟩

/-- Real dimension of a rectangular complex matrix space. -/
theorem rows_finrank (a b : ℕ) :
    finrank ℝ (Fin a → Fin b → ℂ) = a * b * 2 := by
  simp only [Module.finrank_pi_fintype, Complex.finrank_real_complex, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (Nat.mul_assoc _ _ _).symm

/-- Eliminating one complex coefficient from each of k+1 rows costs two more
real dimensions than are restored by the 2k simplex parameters. -/
theorem simplex_incidence_gap (n k : ℕ) :
    finrank ℝ ((Fin (2*k) → ℝ) × (Fin (k+1) → Fin n → ℂ)) + 2 =
      finrank ℝ (Fin (k+1) → Fin (n+1) → ℂ) := by
  rw [Module.finrank_prod, Module.finrank_fin_fun, rows_finrank, rows_finrank]
  ring

end W863SmoothAvoidance
