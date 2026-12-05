import Mathlib

/-!
# Symmetric-coordinate bound for real fooling-set matrices

The trace pairing of a real skew-symmetric matrix with itself is nonpositive.
Consequently, symmetrizing any trace-orthonormal family of real matrices gives
a linearly independent family on the unordered pairs of coordinates.
-/

open scoped BigOperators

namespace Erdos86.SymmetricFooling

/-- The symmetric parts of matrices orthonormal for the trace pairing are
linearly independent. Coordinates are unordered pairs, including the diagonal. -/
theorem card_le_symmetric_coordinates {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I]
    (P : I → K × K → ℝ)
    (dual : ∀ i j, (∑ p, P i p * P j p.swap) = if i = j then 1 else 0) :
    Fintype.card I ≤ (Fintype.card K + 1).choose 2 := by
  classical
  let sym (i : I) : Sym2 K → ℝ :=
    Sym2.lift ⟨fun a b => P i (a,b) + P i (b,a), fun _ _ => add_comm _ _⟩
  have indep : LinearIndependent ℝ sym := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    let w (p : K × K) : ℝ := ∑ j, c j * P j p
    have skew (p : K × K) : w p + w p.swap = 0 := by
      rcases p with ⟨a,b⟩
      have h := congrFun hc (Sym2.mk a b)
      rw [Finset.sum_apply] at h
      change (∑ j, c j * (P j (a,b) + P j (b,a))) = 0 at h
      change (∑ j, c j * P j (a,b)) + (∑ j, c j * P j (b,a)) = 0
      simpa only [mul_add, Finset.sum_add_distrib] using h
    have recover (j : I) : (∑ p, w p * P j p.swap) = c j := by
      simp only [w, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp_rw [mul_assoc, ← Finset.mul_sum, dual]
      simp
    have energy : (∑ p, w p * w p.swap) = ∑ j, (c j) ^ 2 := by
      calc
        _ = ∑ p, ∑ j, c j * (w p * P j p.swap) := by
          apply Finset.sum_congr rfl
          intro p _
          change w p * (∑ j, c j * P j p.swap) = _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = ∑ j, ∑ p, c j * (w p * P j p.swap) := Finset.sum_comm
        _ = ∑ j, (c j) ^ 2 := by
          apply Finset.sum_congr rfl
          intro j _
          rw [← Finset.mul_sum, recover, pow_two]
    have nonpos : (∑ p, w p * w p.swap) ≤ 0 := by
      apply Finset.sum_nonpos
      intro p _
      have h : w p.swap = -w p := by linarith [skew p]
      rw [h]
      nlinarith [sq_nonneg (w p)]
    have one_le : (c i)^2 ≤ ∑ j, (c j)^2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (c j)) (Finset.mem_univ i)
    rw [energy] at nonpos
    by_contra h
    exact (not_lt_of_ge (one_le.trans nonpos)) (sq_pos_of_ne_zero h)
  simpa only [Module.finrank_fintype_fun_eq_card, Sym2.card] using indep.fintype_card_le_finrank

/-- A real fooling-set matrix factored through r coordinates has at most
choose(r+1, 2) rows. -/
theorem card_le_factor_choose {I K : Type*} [Fintype I] [Fintype K]
    (A : Matrix I K ℝ) (B : Matrix K I ℝ)
    (diag : ∀ i, (A * B) i i = 1)
    (off : ∀ i j, i ≠ j → (A * B) i j * (A * B) j i = 0) :
    Fintype.card I ≤ (Fintype.card K + 1).choose 2 := by
  classical
  let P (i : I) (p : K × K) : ℝ := A i p.1 * B p.2 i
  apply card_le_symmetric_coordinates P
  intro i j
  calc
    _ = (A * B) i j * (A * B) j i := by
      change (∑ k : K × K, (A i k.1 * B k.2 i) * (A j k.2 * B k.1 j)) =
        (∑ s : K, A i s * B s j) * (∑ t : K, A j t * B t i)
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by
      by_cases e : i = j
      · subst j
        simp [diag]
      · simp [e, off i j e]

/-- Taking coordinates in the image gives the bound directly in terms of the
ordinary real rank, including in dimension zero. -/
theorem card_le_rank_choose {I : Type*} [Fintype I] (M : Matrix I I ℝ)
    (diag : ∀ i, M i i = 1)
    (off : ∀ i j, i ≠ j → M i j * M j i = 0) :
    Fintype.card I ≤ (M.rank + 1).choose 2 := by
  classical
  let S : Submodule ℝ (I → ℝ) := Submodule.span ℝ (Set.range M.col)
  let b := Module.finBasis ℝ S
  let column (j : I) : S := ⟨M.col j, Submodule.subset_span (Set.mem_range_self j)⟩
  let ev (i : I) : S →ₗ[ℝ] ℝ := (LinearMap.proj i).comp S.subtype
  let A : Matrix I (Fin (Module.finrank ℝ S)) ℝ := fun i k => ev i (b k)
  let B : Matrix (Fin (Module.finrank ℝ S)) I ℝ := fun k j => b.repr (column j) k
  have factor : A * B = M := by
    ext i j
    change (∑ k, ev i (b k) * b.repr (column j) k) = M i j
    calc
      _ = ∑ k, b.repr (column j) k * ev i (b k) := by
        apply Finset.sum_congr rfl
        intro k _
        exact mul_comm _ _
      _ = ev i (column j) := by
        simpa only [map_sum, map_smul, smul_eq_mul] using
          congrArg (fun x : S => ev i x) (b.sum_repr (column j))
      _ = M i j := rfl
  have result := card_le_factor_choose A B
    (by simpa only [factor] using diag) (by simpa only [factor] using off)
  rw [M.rank_eq_finrank_span_cols]
  simpa only [Fintype.card_fin] using result

end Erdos86.SymmetricFooling

#print axioms Erdos86.SymmetricFooling.card_le_symmetric_coordinates
#print axioms Erdos86.SymmetricFooling.card_le_factor_choose
#print axioms Erdos86.SymmetricFooling.card_le_rank_choose
