import PolynomialOnGenuineCommonAnchorCube

namespace E138Regularity.PhysicalProbeSampling
open MvPolynomial

private theorem anchor_factor_degrees {I K : Type*} [DecidableEq I] [Field K]
    (i j : I) (s t : K) :
    (C t-X i : MvPolynomial I K).degreeOf j≤(if j=i then 1 else 0) ∧
    (X i-C s : MvPolynomial I K).degreeOf j≤(if j=i then 1 else 0) := by
  let z : ℕ := if j=i then 1 else 0
  have xdeg : (X i : MvPolynomial I K).degreeOf j=z := degreeOf_X j i
  have ct : (C t : MvPolynomial I K).degreeOf j≤z := (degreeOf_C t j).le.trans (Nat.zero_le _)
  have cs : (C (-s) : MvPolynomial I K).degreeOf j≤z := (degreeOf_C (-s) j).le.trans (Nat.zero_le _)
  have first : (C t-X i : MvPolynomial I K)=C t+C (-1)*X i := by simp [sub_eq_add_neg]
  have second : (X i-C s : MvPolynomial I K)=X i+C (-s) := by simp [sub_eq_add_neg]
  rw [first,second]
  exact ⟨(degreeOf_add_le _ _ _).trans (max_le ct ((degreeOf_C_mul_le _ j (-1:K)).trans xdeg.le)),
    (degreeOf_add_le _ _ _).trans (max_le xdeg.le cs)⟩

/-- The polynomial from actual anchor values is multiaffine in the
standard multivariate polynomial ring. Unselected physical coordinates
have degree zero; each selected coordinate has degree at most one. -/
theorem genuine_anchor_polynomial_degree {I K : Type*} [DecidableEq I] [Field K] {J : ℕ}
    (c : Fin J → K) (g : (I → Fin J) → K) (labels : List (I × Fin J × Fin J))
    (w : I → Fin J) (j : I) (separate : (labels.map Prod.fst).Nodup) :
    (genuineAnchorPolynomial c g labels w).degreeOf j≤if j∈labels.map Prod.fst then 1 else 0 := by
  induction labels generalizing w with
  | nil => simp [genuineAnchorPolynomial]
  | cons a rest ih =>
    rcases a with ⟨i,s,t⟩
    have listOK : i∉rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup := List.nodup_cons.mp separate
    have part := anchor_factor_degrees i j (c s) (c t)
    have bound : (if j=i then 1 else 0)+(if j∈rest.map Prod.fst then 1 else 0)≤
        (if j∈i::rest.map Prod.fst then 1 else 0 : ℕ) := by
      by_cases same : j=i
      · subst j
        simp [listOK.1]
      · simp [same]
    apply (degreeOf_C_mul_le _ j _).trans
    apply (degreeOf_add_le _ _ _).trans
    apply max_le
    · exact (degreeOf_mul_le _ _ _).trans ((Nat.add_le_add part.1 (ih (Function.update w i s) listOK.2)).trans bound)
    · exact (degreeOf_mul_le _ _ _).trans ((Nat.add_le_add part.2 (ih (Function.update w i t) listOK.2)).trans bound)

end E138Regularity.PhysicalProbeSampling
