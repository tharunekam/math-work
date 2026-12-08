import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Block

namespace RamseyWalshLayers

variable {F I : Type*} [Field F] [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- The factor I+J in the connector Gram matrix has zero kernel provided the
number of labels plus one is nonzero in the field. -/
theorem identity_add_ones_kernel (x : I → F)
    (hc : 1+(Fintype.card I : F) ≠ 0)
    (h : ∀ i, x i + ∑ j, x j = 0) : x = 0 := by
  classical
  have hs : (∑ i, (x i + ∑ j, x j)) = 0 := by simp [h]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hp : (1+(Fintype.card I : F)) * (∑ i, x i) = 0 := by
    rw [add_mul, one_mul]
    exact hs
  have hz := (mul_eq_zero.mp hp).resolve_left hc
  funext i
  change x i = 0
  simpa only [hz, add_zero] using h i

/-- Identify a fixed layer of a product index set with the common label set. -/
def layerEquiv {b : ℕ} (a : Fin b) : {z : Fin b × I // z.1 = a} ≃ I where
  toFun z := z.val.2
  invFun y := ⟨(a,y),rfl⟩
  left_inv := by
    rintro ⟨⟨i,x⟩,h⟩
    change i = a at h
    subst i
    rfl
  right_inv _ := rfl

/-- A path of square invertible subdiagonal blocks forces a large rank even
when all within-layer blocks, including their diagonals, are arbitrary. -/
theorem path_block_rank {b : ℕ} (M : Matrix (Fin (b+1) × I) (Fin (b+1) × I) F)
    (K : Matrix I I F) (hinv : K.det ≠ 0)
    (hfar : ∀ (i j : Fin (b+1)), j.val+1 < i.val →
      ∀ x y : I, M (i,x) (j,y) = 0)
    (hnear : ∀ (i : Fin b) (x y : I), M (i.succ,x) (i.castSucc,y) = K x y) :
    b * Fintype.card I ≤ M.rank := by
  classical
  let row : Fin b × I → Fin (b+1) × I := fun z => (z.1.succ,z.2)
  let col : Fin b × I → Fin (b+1) × I := fun z => (z.1.castSucc,z.2)
  let P := M.submatrix row col
  let block : Fin b × I → Fin b := Prod.fst
  have tri : P.BlockTriangular block := by
    intro i j hlt
    apply hfar
    exact Nat.add_lt_add_right (show j.1.val < i.1.val from hlt) 1
  have pivots (a : Fin b) : (P.toSquareBlock block a).det ≠ 0 := by
    let E : {z : Fin b × I // block z = a} ≃ I := layerEquiv a
    have eq : P.toSquareBlock block a = K.submatrix E E := by
      ext i j
      rcases i with ⟨⟨i,x⟩,hi⟩
      rcases j with ⟨⟨j,y⟩,hj⟩
      change i = a at hi
      change j = a at hj
      subst i
      subst j
      exact hnear a x y
    rw [eq, Matrix.det_submatrix_equiv_self]
    exact hinv
  have detP : P.det ≠ 0 := by
    rw [tri.det_fintype]
    exact Finset.prod_ne_zero_iff.mpr (fun a _ => pivots a)
  have full : Fintype.card (Fin b × I) ≤ M.rank :=
    (Matrix.rank_of_det_ne_zero detP).ge.trans (M.rank_submatrix_le row col)
  simpa only [Fintype.card_prod, Fintype.card_fin] using full

end RamseyWalshLayers

#print axioms RamseyWalshLayers.identity_add_ones_kernel
#print axioms RamseyWalshLayers.layerEquiv
#print axioms RamseyWalshLayers.path_block_rank
