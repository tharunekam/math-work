import ExtensionPatterns
import RamseyHollowRank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Erdos77DiagonalExtension

open Erdos77Deletion
open scoped BigOperators

/-- At the true Ramsey threshold, the diagonal coloring of a new neighborhood
forces either a hollow all-ones block or a nonsingular diagonal block. -/
theorem critical_rank {F : Type*} [Field F] (t : ℕ)
    (G : SimpleGraph (Fin (SimpleGraph.diagonalRamsey (t+2)-1))) [DecidableRel G.Adj]
    (red : G.CliqueFree (t+2)) (blue : Gᶜ.CliqueFree (t+2))
    (M : Matrix (Fin (SimpleGraph.diagonalRamsey (t+2)-1))
      (Fin (SimpleGraph.diagonalRamsey (t+2)-1)) F)
    (fit : ∀ x y, x ≠ y → M x y = if G.Adj x y then 1 else 0) :
    t ≤ M.rank ∧ ((t : F) ≠ 0 → t+1 ≤ M.rank) := by
  classical
  let V := Fin (SimpleGraph.diagonalRamsey (t+2)-1)
  let Z : Finset V := Finset.univ.filter (fun v => M v v = 0)
  have memZ (v : V) : v ∈ Z ↔ M v v = 0 := by simp [Z]
  have next (H : SimpleGraph (Option V)) :
      ¬(H.CliqueFree (t+2) ∧ Hᶜ.CliqueFree (t+2)) := by
    apply Erdos77Bounds.diagonalRamsey_property_of_card (t+2) _ H
    have positive := Erdos77Bounds.le_diagonalRamsey (t+2)
    simp only [V, Fintype.card_option, Fintype.card_fin]
    omega
  rcases Erdos77Extension.patterns_cover_of_no_larger_graph (n := t+1) red blue next Z with
    ⟨S,hS,sub⟩ | ⟨S,hS,disj⟩
  · have clique := ((mem_cliquesIn G Finset.univ S (t+1)).mp hS).2
    have size : Fintype.card ↥S = t+1 := by simpa only [Fintype.card_coe] using clique.card_eq
    have block : M.submatrix (fun i : S => i.val) (fun i : S => i.val) =
        (hollow : Matrix S S F) := by
      ext i j
      by_cases same : i = j
      · subst j
        simpa [hollow, Matrix.submatrix_apply, Matrix.one_apply] using (memZ i).mp (sub i.property)
      · have ne : i.val ≠ j.val := fun h => same (Subtype.ext h)
        have ed := clique.isClique i.property j.property ne
        simpa [hollow, Matrix.submatrix_apply, Matrix.one_apply, same, ed] using fit i.val j.val ne
    have restricted := M.rank_submatrix_le (fun i : S => i.val) (fun i : S => i.val)
    rw [block] at restricted
    have weak := hollow_rank_add_one (F := F) (ι := S)
    rw [size] at weak
    constructor
    · omega
    · intro char
      have nonzero : (Fintype.card ↥S : F)-1 ≠ 0 := by simpa [size] using char
      rw [hollow_rank_full nonzero, size] at restricted
      exact restricted
  · have clique := ((mem_cliquesIn Gᶜ Finset.univ S (t+1)).mp hS).2
    have size : Fintype.card ↥S = t+1 := by simpa only [Fintype.card_coe] using clique.card_eq
    let d : S → F := fun v => M v.val v.val
    have nz (v : S) : d v ≠ 0 := fun zero =>
      Finset.disjoint_left.mp disj v.property ((memZ v).mpr zero)
    have block : M.submatrix (fun i : S => i.val) (fun i : S => i.val) = Matrix.diagonal d := by
      ext i j
      by_cases same : i = j
      · subst j
        simp [d]
      · have ne : i.val ≠ j.val := fun h => same (Subtype.ext h)
        have nonedge := (clique.isClique i.property j.property ne).2
        simpa [Matrix.submatrix_apply, Matrix.diagonal_apply, same, nonedge] using fit i.val j.val ne
    have restricted := M.rank_submatrix_le (fun i : S => i.val) (fun i : S => i.val)
    have full : (Matrix.diagonal d).rank = Fintype.card ↥S := Matrix.rank_of_det_ne_zero (by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => nz i))
    rw [block, full, size] at restricted
    exact ⟨by omega, fun _ => restricted⟩

end Erdos77DiagonalExtension

#print axioms Erdos77DiagonalExtension.critical_rank
