import Mathlib

namespace E138Regularity.Higher
open Finset Matrix
open scoped BigOperators

/-- The Laplace bound for an integer minor with uniformly bounded
entries. The argument works also for the empty minor of value one. -/
theorem ambient_integer_minor_bound (n W : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (small : ∀ i j, |A i j|≤(W:ℤ)) : |A.det|≤(n.factorial:ℤ)*(W:ℤ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Matrix.det_succ_row_zero]
    have bound (j : Fin (n+1)) : |(-1:ℤ)^j.val*A 0 j*(A.submatrix Fin.succ j.succAbove).det|≤
        (W:ℤ)*((n.factorial:ℤ)*(W:ℤ)^n) := by
      have cap := ih (A.submatrix Fin.succ j.succAbove) (fun x y => small x.succ (j.succAbove y))
      simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      exact mul_le_mul (small 0 j) cap (abs_nonneg _) (Int.natCast_nonneg W)
    calc
      _ ≤ ∑ j : Fin (n+1), |(-1:ℤ)^j.val*A 0 j*(A.submatrix Fin.succ j.succAbove).det| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (n+1), (W:ℤ)*((n.factorial:ℤ)*(W:ℤ)^n) := sum_le_sum (fun j _ => bound j)
      _ = _ := by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.factorial_succ,pow_succ]
        push_cast
        ring

/-- Extend a true cofactor column on a nonsingular selected minor to
all original ambient integer coordinates. Its pairings with every old
row vanish exactly; its pairing with the designated row is the true
minor determinant. -/
theorem ambient_integer_cofactor_witness (n d W : ℕ) (A : Matrix (Fin (n+1)) (Fin d) ℤ)
    (small : ∀ i j, |A i j|≤(W:ℤ)) (e : Fin (n+1) ↪ Fin d) (pivot : Fin (n+1)) :
    let M := A.submatrix id e
    ∃ v : Fin d → ℤ,
      (∀ i, |v i|≤(n.factorial:ℤ)*(W:ℤ)^n) ∧
      (∀ i, (∑ j : Fin d, A i j*v j)=if i=pivot then M.det else 0) ∧
      |M.det|≤((n+1).factorial:ℤ)*(W:ℤ)^(n+1) := by
  classical
  intro M
  let v := fun j : Fin d => ∑ i : Fin (n+1), if e i=j then M.adjugate i pivot else 0
  have coefficients (i : Fin (n+1)) : |M.adjugate i pivot|≤(n.factorial:ℤ)*(W:ℤ)^n := by
    rw [adjugate_fin_succ_eq_det_submatrix,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact ambient_integer_minor_bound n W _ (fun x y => small _ _)
  refine ⟨v,?_,?_,ambient_integer_minor_bound (n+1) W M (fun i j => small i (e j))⟩
  · intro j
    by_cases found : ∃ i, e i=j
    · obtain ⟨i,rfl⟩ := found
      have same (k : Fin (n+1)) : (e k=e i) ↔ k=i := e.injective.eq_iff
      simpa only [v,same,Finset.sum_ite_eq',Finset.mem_univ,if_true] using coefficients i
    · have empty (i : Fin (n+1)) : e i≠j := fun h => found ⟨i,h⟩
      simp only [v,if_neg (empty _),sum_const_zero,abs_zero]
      positivity
  · intro i
    calc
      _ = ∑ k : Fin (n+1), ∑ j : Fin d, A i j*(if e k=j then M.adjugate k pivot else 0) := by
        simp only [v,mul_sum]
        rw [sum_comm]
      _ = ∑ k : Fin (n+1), A i (e k)*M.adjugate k pivot := by
        refine sum_congr rfl (fun k _ => ?_)
        simp only [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
      _ = (M*M.adjugate) i pivot := rfl
      _ = _ := by
        rw [Matrix.mul_adjugate]
        simp [Matrix.one_apply,smul_eq_mul]

end E138Regularity.Higher
