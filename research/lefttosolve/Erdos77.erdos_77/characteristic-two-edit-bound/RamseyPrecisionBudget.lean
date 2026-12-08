import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

namespace Erdos77PrecisionBudget

/-- Independent divisibility in selected columns gives the product of the individual
moduli as a determinant divisor. -/
theorem divisor_of_columns {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℤ) (S : Finset I) (q : ℤ)
    (h : ∀ j,j∈S → ∀ i,q ∣ A i j) : q^S.card ∣ A.det := by
  classical
  let E : Matrix I I ℤ := fun i j => if hj : j∈S then (h j hj i).choose else A i j
  let w : I → ℤ := fun j => if j∈S then q else 1
  have split : A=Matrix.of (fun i j => w j * E i j) := by
    ext i j
    by_cases hj : j∈S
    · simpa [Matrix.of_apply,E,w,hj] using (h j hj i).choose_spec
    · simp [Matrix.of_apply,E,w,hj]
  refine ⟨E.det,?_⟩
  calc
    A.det=(Matrix.of (fun i j => w j*E i j)).det := congrArg Matrix.det split
    _=(∏ j,w j)*E.det := Matrix.det_mul_row w E
    _=q^S.card*E.det := by simp [w,Finset.prod_ite]

/-- Transfer the divisibility to the given integer matrix from any unimodular right
basis of a congruent lift's null coordinates. -/
theorem divisor_of_kernel_basis {I : Type*} [Fintype I] [DecidableEq I]
    (A C E V : Matrix I I ℤ) (S : Finset I) (q : ℤ)
    (lift : A=C+q•E) (unit : V.det=1 ∨ V.det= -1)
    (kernel : ∀ j,j∈S → ∀ i,(C*V) i j=0) : q^S.card ∣ A.det := by
  have h : ∀ j,j∈S → ∀ i,q ∣ (A*V) i j := by
    intro j hj i
    refine ⟨(E*V) i j,?_⟩
    simp only [lift,Matrix.add_mul,Matrix.smul_mul,Matrix.add_apply,Matrix.smul_apply,
      kernel j hj i,zero_add,smul_eq_mul]
  have hv := divisor_of_columns (A*V) S q h
  rw [Matrix.det_mul] at hv
  rcases unit with hu|hu <;> simpa [hu] using hv

/-- The sum of the elementary-divisor valuations pays at least h per lost generator. -/
theorem valuation_budget (xs : List ℕ) (h : ℕ) :
    h*(xs.filter (fun x => decide (h≤x))).length ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : h≤x
    · simp only [List.filter_cons,decide_eq_true hx,if_true,List.length_cons,
        Nat.mul_succ,List.sum_cons]
      omega
    · simp [hx]
      omega

end Erdos77PrecisionBudget
#print axioms Erdos77PrecisionBudget.divisor_of_columns
#print axioms Erdos77PrecisionBudget.divisor_of_kernel_basis
#print axioms Erdos77PrecisionBudget.valuation_budget
