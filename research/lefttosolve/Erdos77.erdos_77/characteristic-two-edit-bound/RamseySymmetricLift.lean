import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Erdos77SymmetricLift

/-- Retain the principal block in the selected coordinates. -/
def keep {I R : Type*} [DecidableEq I] [Zero R] (s : Finset I)
    (B : Matrix I I R) : Matrix I I R :=
  fun i j => if i∈s ∧ j∈s then B i j else 0

theorem keep_symmetric {I R : Type*} [DecidableEq I] [Zero R] (s : Finset I)
    (B : Matrix I I R) (hs : B.transpose=B) :
    (keep s B).transpose=keep s B := by
  ext i j
  have eq : B j i=B i j := congrFun (congrFun hs i) j
  by_cases hi : i∈s <;> by_cases hj : j∈s <;>
    simp [Matrix.transpose_apply,keep,hi,hj,eq]

theorem keep_rank {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    (s : Finset I) (B : Matrix I I ℤ) :
    ((keep s B).map (Int.castRingHom K)).rank≤s.card := by
  apply Matrix.rank_le_card_of_support_subset
  rw [Function.support_subset_iff']
  intro i hi
  change i ∉ s at hi
  ext j
  simp [Matrix.row,keep,hi]

/-- A Smith right change of basis is sufficient. If all rows outside s vanish modulo m
after the congruence, a symmetric integer lift of rank at most |s| over any selected field
exists. The same explicit lift is used for every field. -/
theorem compress_basis {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    (m : ℕ) (s : Finset I) (A U V : Matrix I I ℤ)
    (inv : U*V=1) (hs : A.transpose=A)
    (tail : ∀ i,i∉s → ∀ j,(Int.castRingHom (ZMod m)) ((U.transpose*A*U) i j)=0) :
    let B := U.transpose*A*U
    let C := V.transpose*keep s B*V
    C.transpose=C ∧ C.map (Int.castRingHom (ZMod m))=A.map (Int.castRingHom (ZMod m)) ∧
      (C.map (Int.castRingHom K)).rank≤s.card := by
  dsimp only
  let B := U.transpose*A*U
  have bs : B.transpose=B := by
    simp only [B,Matrix.transpose_mul,Matrix.transpose_transpose,hs,Matrix.mul_assoc]
  have kept := keep_symmetric s B bs
  have eq : (keep s B).map (Int.castRingHom (ZMod m))=B.map (Int.castRingHom (ZMod m)) := by
    ext i j
    have symmEntry : B i j=B j i := congrFun (congrFun bs j) i
    by_cases hi : i∈s
    · by_cases hj : j∈s
      · simp [keep,hi,hj]
      · change (Int.castRingHom (ZMod m)) (if i∈s ∧ j∈s then B i j else 0)=_
        rw [if_neg (by simp [hj]),map_zero]
        change 0 = (Int.castRingHom (ZMod m)) (B i j)
        rw [symmEntry]
        exact (tail j hj i).symm
    · change (Int.castRingHom (ZMod m)) (if i∈s ∧ j∈s then B i j else 0)=_
      rw [if_neg (by simp [hi]),map_zero]
      exact (tail i hi j).symm
  have back : V.transpose*B*V=A := by
    calc
      V.transpose*B*V=(U*V).transpose*A*(U*V) := by
        simp only [B,Matrix.transpose_mul,Matrix.mul_assoc]
      _ = A := by simp [inv]
  change (V.transpose * keep s B * V).transpose=V.transpose * keep s B * V ∧ _ ∧ _
  refine ⟨?_,?_,?_⟩
  · simp only [Matrix.transpose_mul,Matrix.transpose_transpose,kept,Matrix.mul_assoc]
  · change (V.transpose*keep s B*V).map (Int.castRingHom (ZMod m))=_
    simpa only [Matrix.map_mul,eq] using congrArg (fun X => X.map (Int.castRingHom (ZMod m))) back
  · change ((V.transpose*keep s B*V).map (Int.castRingHom K)).rank≤s.card
    rw [Matrix.map_mul,Matrix.map_mul]
    exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans (keep_rank s B)

end Erdos77SymmetricLift
#print axioms Erdos77SymmetricLift.keep_symmetric
#print axioms Erdos77SymmetricLift.keep_rank
#print axioms Erdos77SymmetricLift.compress_basis
