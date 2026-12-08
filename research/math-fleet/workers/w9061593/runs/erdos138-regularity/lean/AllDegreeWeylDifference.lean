import Mathlib

namespace OMA.AllDegreeSimultaneous
open Finset Polynomial
open scoped BigOperators

/-- A true finite difference of an arbitrary polynomial, including all
lower coefficients, loses a degree and has the required leading
coefficient on the original physical shift. -/
theorem actual_polynomial_difference {R:Type*} [CommRing R] (s:ℕ) (h:R)
    (P:R[X]) (degree:P.natDegree≤ s+1) :
    (taylor h P-P).natDegree≤ s ∧
    (taylor h P-P).coeff s=((s+1:ℕ):R)*h*P.coeff (s+1) := by
  classical
  have dt:(taylor h P).natDegree≤ s+1:=by rwa [natDegree_taylor]
  have top:(taylor h P).coeff (s+1)=P.coeff (s+1):=by
    by_cases eq:P.natDegree=s+1
    · rw [←eq,coeff_taylor_natDegree] <;> rfl
    · have small:P.natDegree< s+1:=by omega
      rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor];exact small),
        coeff_eq_zero_of_natDegree_lt small]
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr ?_,?_⟩
  · intro j hj
    rw [coeff_sub]
    by_cases eq:j=s+1
    · subst j;rw [top,sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : (taylor h P).natDegree<j),
        coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree<j),sub_self]
  · let F:=fun Q:R[X]=>(taylor h Q-Q).coeff s
    have term (j:ℕ) (a:R) (cap:j≤ s+1) :
        F (monomial j a)=(if j=s+1 then ((s+1:ℕ):R)*h*a else 0) := by
      dsimp only [F]
      rw [coeff_sub,taylor_monomial,coeff_C_mul,coeff_X_add_C_pow,coeff_monomial]
      rcases lt_trichotomy j s with lo|eq|hi
      · simp [Nat.choose_eq_zero_of_lt lo,lo.ne,lo.ne',show j≠s+1 by omega]
      · subst j;simp
      · have same:j=s+1:=by omega
        subst j
        simp [Nat.choose_succ_self_right] <;> ring
    have sum : F P=∑j∈range (s+2),F (monomial j (P.coeff j)) := by
      have z:=congrArg F (P.as_sum_range' (s+2) (by omega))
      apply z.trans
      simp only [F,map_sum,coeff_sub,finsetSum_coeff,Finset.sum_sub_distrib]
    change F P=_
    rw [sum]
    calc
      _ = ∑j∈range (s+2),if j=s+1 then ((s+1:ℕ):R)*h*P.coeff j else 0 :=
        sum_congr rfl (fun j hj=>term j _ (by have :=mem_range.mp hj;omega))
      _ = _ := by simp

/-- Evaluating the actual derivative polynomial on an incomplete
interval recovers the two original terms at every integer argument. -/
theorem difference_evaluation {R:Type*} [CommRing R] (h x:R) (P:R[X]) :
    (taylor h P-P).eval x=P.eval (x+h)-P.eval x := by simp [taylor_apply,eval_comp]

end OMA.AllDegreeSimultaneous
