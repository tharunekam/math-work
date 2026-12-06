import W863SimplexInterior
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Finsupp.Pi

/-! Affine coordinate formulae for the registered simplexFace. The affine-barycentric
inverse used here builds on the earlier extension analysis by AscentSB in
findings/hodge/Audit.lean, commit 1e79be8f4a9373432247a69fae3748a59f9046b6. -/

namespace W863SimplexFaces

open OMA.S_wp_hodge_conjecture W863SimplexInterior
open scoped BigOperators

theorem at_omitted {j : ℕ} (i : Fin (j+2)) (t : BarySimplex j) :
    (_root_.stdSimplex.map i.succAbove t).val i = 0 := by
  classical
  change FunOnFinite.linearMap ℝ ℝ i.succAbove t.val i = 0
  rw [FunOnFinite.linearMap_apply_apply]
  have empty : Finset.univ.filter (fun a : Fin (j+1) => i.succAbove a = i) = ∅ := by
    ext a
    simp [Fin.succAbove_ne]
  rw [empty, Finset.sum_empty]

theorem at_retained {j : ℕ} (i : Fin (j+2)) (t : BarySimplex j) (a : Fin (j+1)) :
    (_root_.stdSimplex.map i.succAbove t).val (i.succAbove a) = t.val a := by
  classical
  change FunOnFinite.linearMap ℝ ℝ i.succAbove t.val (i.succAbove a) = _
  rw [FunOnFinite.linearMap_apply_apply]
  have one : Finset.univ.filter (fun b : Fin (j+1) => i.succAbove b = i.succAbove a) = {a} := by
    ext b
    simp [Fin.succAbove_right_inj]
  rw [one, Finset.sum_singleton]

/-- Face zero restores the skipped coordinate as the first affine coordinate.
Face i+1 inserts zero at the affine coordinate i. -/
noncomputable def faceAffine {j : ℕ} (i : Fin (j+2)) (u : Param j) : Param (j+1) :=
  Fin.cases (Fin.cons (1 - ∑ a, u a) u) (fun b => b.insertNth 0 u) i

theorem affine_face_zero {j : ℕ} (t : BarySimplex j) :
    affine (_root_.stdSimplex.map (0 : Fin (j+2)).succAbove t) =
      Fin.cons (1 - ∑ a, affine t a) (affine t) := by
  calc
    _ = t.val := funext fun a => at_retained (0 : Fin (j+2)) t a
    _ = _ := (congrArg Subtype.val (bary_affine t)).symm

theorem affine_face_succ {j : ℕ} (i : Fin (j+1)) (t : BarySimplex j) :
    affine (_root_.stdSimplex.map i.succ.succAbove t) = i.insertNth 0 (affine t) := by
  apply Fin.eq_insertNth_iff.mpr
  refine ⟨at_omitted i.succ t, ?_⟩
  funext a
  change (_root_.stdSimplex.map i.succ.succAbove t).val (i.succAbove a).succ = t.val a.succ
  rw [← Fin.succ_succAbove_succ]
  exact at_retained i.succ t a.succ

theorem affine_face {j : ℕ} (i : Fin (j+2)) (t : BarySimplex j) :
    affine (_root_.stdSimplex.map i.succAbove t) = faceAffine i (affine t) :=
  Fin.cases (affine_face_zero t) (fun b => affine_face_succ b t) i

theorem extension_on_face {j : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex (j+1) E)
    (g : Param (j+1) → E) (hg : ∀ t, g (affine t) = s t)
    (i : Fin (j+2)) (t : BarySimplex j) :
    g (faceAffine i (affine t)) = simplexFace s i t := by
  rw [← affine_face]
  exact hg (_root_.stdSimplex.map i.succAbove t)

end W863SimplexFaces
