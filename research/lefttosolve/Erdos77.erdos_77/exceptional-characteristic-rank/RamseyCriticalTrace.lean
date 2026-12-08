import ExtensionPatterns
import RamseySaturatedTrace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open scoped BigOperators

namespace Erdos77DiagonalExtension

open Erdos77Deletion

/-- In an extension-maximal avoiding graph, a matrix of borderline rank has a
single red clique whose Boolean incidence vectors reconstruct the full matrix. -/
theorem trace_of_no_extension {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ)
    (red : G.CliqueFree (t+2)) (blue : Gᶜ.CliqueFree (t+2))
    (maximal : ∀ A : Finset V, ¬ ((Erdos77Extension.extension G A).CliqueFree (t+2) ∧
      (Erdos77Extension.extension G A)ᶜ.CliqueFree (t+2)))
    (M : Matrix V V F)
    (fit : ∀ x y, x ≠ y → M x y = if G.Adj x y then 1 else 0)
    (low : M.rank ≤ t) :
    (∀ v, M v v = 0) ∧
    ∃ S : Finset V, G.IsNClique (t+1) S ∧
      (Fintype.card ↥S : F) = 1 ∧
      (∀ v, (∑ i : S, M i.val v) = 0) ∧
      (∀ u v, M u v = -(∑ i : S, M i.val u * M i.val v)) := by
  classical
  let Z : Finset V := Finset.univ.filter (fun v => M v v = 0)
  have memZ (v : V) : v ∈ Z ↔ M v v = 0 := by simp [Z]
  rcases Erdos77Extension.patterns_cover_of_no_extension (n := t+1) red blue maximal Z with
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
    let e : S → V := fun i => i.val
    have restricted := M.rank_submatrix_le e e
    have weak := hollow_rank_add_one (F := F) (ι := S)
    rw [size] at weak
    have full : M.rank ≤ (M.submatrix e e).rank := by
      change M.rank ≤ (M.submatrix (fun i : S => i.val) (fun i : S => i.val)).rank
      rw [block]
      omega
    have exceptional : (Fintype.card ↥S : F) = 1 := by
      by_contra h
      have strong := hollow_rank_full (F := F) (ι := S) (sub_ne_zero.mpr h)
      change (M.submatrix (fun i : S => i.val) (fun i : S => i.val)).rank ≤ M.rank at restricted
      rw [block,strong,size] at restricted
      omega
    have sym (u v : V) : M u v = M v u := by
      by_cases eq : u = v
      · subst v
        rfl
      rw [fit u v eq,fit v u (Ne.symm eq)]
      by_cases uv : G.Adj u v
      · simp [uv,G.symm.symm _ _ uv]
      · have vu : ¬ G.Adj v u := fun h => uv (G.symm.symm _ _ h)
        simp [uv,vu]
    have binary (i : S) (v : V) : M (e i) v = 0 ∨ M (e i) v = 1 := by
      by_cases eq : e i = v
      · subst v
        exact Or.inl ((memZ i.val).mp (sub i.property))
      · rw [fit (e i) v eq]
        by_cases edge : G.Adj (e i) v <;> simp [edge]
    have diag := saturated_diagonal_zero M e sym block full exceptional binary
    have reconstruction := saturated_trace M e sym block full exceptional
    exact ⟨diag,S,clique,exceptional,reconstruction⟩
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
    omega

/-- Every graph of the true critical diagonal Ramsey order is extension-maximal. -/
theorem critical_trace {F : Type*} [Field F] (t : ℕ)
    (G : SimpleGraph (Fin (SimpleGraph.diagonalRamsey (t+2)-1))) [DecidableRel G.Adj]
    (red : G.CliqueFree (t+2)) (blue : Gᶜ.CliqueFree (t+2))
    (M : Matrix (Fin (SimpleGraph.diagonalRamsey (t+2)-1))
      (Fin (SimpleGraph.diagonalRamsey (t+2)-1)) F)
    (fit : ∀ x y, x ≠ y → M x y = if G.Adj x y then 1 else 0) (low : M.rank ≤ t) :
    (∀ v, M v v = 0) ∧
    ∃ S : Finset (Fin (SimpleGraph.diagonalRamsey (t+2)-1)), G.IsNClique (t+1) S ∧
      (Fintype.card ↥S : F) = 1 ∧
      (∀ v, (∑ i : S, M i.val v) = 0) ∧
      (∀ u v, M u v = -(∑ i : S, M i.val u * M i.val v)) := by
  apply trace_of_no_extension G t red blue _ M fit low
  intro A
  apply Erdos77Bounds.diagonalRamsey_property_of_card (t+2) _ (Erdos77Extension.extension G A)
  have positive := Erdos77Bounds.le_diagonalRamsey (t+2)
  simp only [Fintype.card_option, Fintype.card_fin]
  omega

end Erdos77DiagonalExtension

#print axioms Erdos77DiagonalExtension.trace_of_no_extension
#print axioms Erdos77DiagonalExtension.critical_trace
