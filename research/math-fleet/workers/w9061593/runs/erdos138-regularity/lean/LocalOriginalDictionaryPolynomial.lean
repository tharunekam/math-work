import Mathlib

namespace E138Regularity.PhysicalProbeSampling
open Finset MvPolynomial
open scoped BigOperators

/-- Convert a separated linear dictionary on a true physical box to one
standard polynomial. The number of labels and vector output dimension
do not enter the individual-degree bound. -/
noncomputable def localDictionaryPolynomial {I J K : Type*} [Fintype I] [CommSemiring K]
    (labels : Finset J) (weights : J→K) (offset slope : I→J→K) : MvPolynomial I K :=
  ∑ j∈labels, C (weights j)*∏ i, (C (offset i j)+C (slope i j)*X i)

theorem local_dictionary_polynomial_eval {I J K : Type*} [Fintype I] [CommSemiring K]
    (labels : Finset J) (weights : J→K) (offset slope : I→J→K) (x : I→K) :
    MvPolynomial.eval x (localDictionaryPolynomial labels weights offset slope)=
      ∑ j∈labels, weights j*∏ i, (offset i j+slope i j*x i) := by
  simp [localDictionaryPolynomial]

theorem local_dictionary_polynomial_multiaffine {I J K : Type*} [Fintype I] [DecidableEq I] [Field K]
    (labels : Finset J) (weights : J→K) (offset slope : I→J→K) (axis : I) :
    (localDictionaryPolynomial labels weights offset slope).degreeOf axis≤1 := by
  classical
  let f (i : I) (j : J) : MvPolynomial I K := C (offset i j)+C (slope i j)*X i
  have factor (i : I) (j : J) : (f i j).degreeOf axis≤if axis=i then 1 else 0 := by
    apply (degreeOf_add_le _ _ _).trans
    apply max_le
    · rw [degreeOf_C]
      exact Nat.zero_le _
    · exact (degreeOf_C_mul_le _ axis _).trans (degreeOf_X axis i).le
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro j _
  apply (degreeOf_C_mul_le _ axis _).trans
  apply (degreeOf_prod_le _ _ _).trans
  exact (Finset.sum_le_sum (s:=univ) (fun i _ => factor i j)).trans (by simp)

end E138Regularity.PhysicalProbeSampling
