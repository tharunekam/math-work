import Mathlib

open scoped BigOperators

namespace ShallitHankelDirect

theorem complementary_minor_ne_zero {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (hLeft : Matrix.vecMul (fun _ => (1 : K)) A = 0)
    (hRight : ∀ v : Fin (n+1) → K, A.mulVec v = 0 → ∀ a b, v a = v b)
    (i j : Fin (n+1)) : (A.submatrix i.succAbove j.succAbove).det ≠ 0 := by
  intro hd
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  let z : Fin (n+1) → K := j.insertNth (α := fun _ => K) 0 v
  have hz0 : z j = 0 := Fin.insertNth_apply_same _ _ _
  have hzsucc (t : Fin n) : z (j.succAbove t) = v t := Fin.insertNth_apply_succAbove _ _ _ _
  have hoff (t : Fin n) : A.mulVec z (i.succAbove t) = 0 := by
    change (∑ r, A (i.succAbove t) r * z r) = 0
    rw [Fin.sum_univ_succAbove _ j, hz0, mul_zero, zero_add]
    simp_rw [hzsucc]
    exact congrFun hMv t
  have total : (∑ t, A.mulVec z t) = 0 := by
    calc
      (∑ t, A.mulVec z t) = dotProduct (fun _ => (1 : K)) (A.mulVec z) := by
        simp [dotProduct]
      _ = dotProduct (Matrix.vecMul (fun _ => (1 : K)) A) z := Matrix.dotProduct_mulVec _ _ _
      _ = 0 := by rw [hLeft, zero_dotProduct]
  have hi : A.mulVec z i = 0 := by
    rw [Fin.sum_univ_succAbove _ i] at total
    simpa [hoff] using total
  have hk : A.mulVec z = 0 := by
    funext t
    exact (Fin.forall_iff_succAbove (P := fun r => A.mulVec z r = 0) i).2 ⟨hi, hoff⟩ t
  apply hv
  funext t
  exact (hzsucc t).symm.trans ((hRight z hk _ j).trans hz0)

#print axioms complementary_minor_ne_zero

end ShallitHankelDirect
