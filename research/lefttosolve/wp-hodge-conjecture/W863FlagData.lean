import W863SegreProduct
import W863PlanePresentation
import W863SmoothAvoidance
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-! # Smooth matrix columns and open flag conditions for Segre chains -/

namespace W863FlagData

open OMA.S_wp_hodge_conjecture W863LinearPlanes W863PlanePresentation W863SegreCalculus
open scoped BigOperators

abbrev Frame (a : ℕ) := Matrix (Fin (a+1)) (Fin (a+1)) ℂ
abbrev Frames (a b : ℕ) := Frame a × Frame b

/-- Invertible matrices provide actual coordinate flags for both factors. -/
def openFrames (a b : ℕ) : Set (Frames a b) := {A | A.1.det ≠ 0 ∧ A.2.det ≠ 0}

theorem isOpen_frames (a b : ℕ) : IsOpen (openFrames a b) := by
  apply IsOpen.inter
  · exact isOpen_ne_fun continuous_fst.matrix_det continuous_const
  · exact isOpen_ne_fun continuous_snd.matrix_det continuous_const

theorem frames_nonempty (a b : ℕ) : (openFrames a b).Nonempty :=
  ⟨(1, 1), by simp [openFrames]⟩

theorem extension_spec {a b j : ℕ} (s : Simplex j (HSpace (dim a b))) (h : IsSmoothSimplex s) :
    (∀ r : ℕ, ContDiff ℝ r (simplexExtension s)) ∧
      ∀ t : BarySimplex j, simplexExtension s (fun i => t.val i.succ) = s t := by
  classical
  simpa only [simplexExtension, dif_pos h] using Classical.choose_spec h

/-- The two extensions are used on all of real parameter space. At simplex
points their values are the corresponding columns of the factor projectors. -/
noncomputable def leftColumn {a b j : ℕ} (s : Simplex j (HSpace (dim a b)))
    (p : Fin (a+1)) (u : Param j) : Coordinates a :=
  column (leftTrace a b (simplexExtension s u)) p

noncomputable def rightColumn {a b j : ℕ} (s : Simplex j (HSpace (dim a b)))
    (p : Fin (b+1)) (u : Param j) : Coordinates b :=
  column (rightTrace a b (simplexExtension s u)) p

theorem smooth_leftColumn {a b j : ℕ} (s : Simplex j (HSpace (dim a b)))
    (h : IsSmoothSimplex s) (p : Fin (a+1)) : ContDiff ℝ 1 (leftColumn s p) := by
  have hc := (extension_spec s h).1 1
  unfold leftColumn column leftTrace
  fun_prop

theorem smooth_rightColumn {a b j : ℕ} (s : Simplex j (HSpace (dim a b)))
    (h : IsSmoothSimplex s) (p : Fin (b+1)) : ContDiff ℝ 1 (rightColumn s p) := by
  have hc := (extension_spec s h).1 1
  unfold rightColumn column rightTrace
  fun_prop

theorem leftColumn_on {a b j : ℕ} (s : Simplex j (HSpace (dim a b)))
    (h : IsSmoothSimplex s) (p : Fin (a+1)) (t : BarySimplex j) :
    leftColumn s p (fun i => t.val i.succ) = column (leftTrace a b (s t)) p := by
  unfold leftColumn
  rw [(extension_spec s h).2 t]

theorem rightColumn_on {a b j : ℕ} (s : Simplex j (HSpace (dim a b)))
    (h : IsSmoothSimplex s) (p : Fin (b+1)) (t : BarySimplex j) :
    rightColumn s p (fun i => t.val i.succ) = column (rightTrace a b (s t)) p := by
  unfold rightColumn
  rw [(extension_spec s h).2 t]

end W863FlagData
