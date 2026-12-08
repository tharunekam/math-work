import Mathlib

namespace Erdos132.FiveChartRows

open Finset
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]

/-- An augmented linear equation over the residue field. -/
structure Row (K I : Type*) where
  coeff : I → K
  target : K

def evalRow (r : Row K I) (x : I → K) : K := ∑ j, r.coeff j * x j

def Satisfies (r : Row K I) (x : I → K) : Prop := evalRow r x = r.target

/-- A certificate row contains its multipliers on the original equations. -/
def combine (A : J → Row K I) (w : J → K) : Row K I where
  coeff i := ∑ j, w j * (A j).coeff i
  target := ∑ j, w j * (A j).target

theorem satisfies_combine (A : J → Row K I) (w : J → K) (x : I → K)
    (h : ∀ j, Satisfies (A j) x) : Satisfies (combine A w) x := by
  classical
  change (∑ i, (∑ j, w j * (A j).coeff i) * x i) = ∑ j, w j * (A j).target
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp_rw [mul_assoc]
  rw [← mul_sum]
  exact congrArg (fun z => w j * z) (h j)

/-- Inconsistency needs only one linear combination with zero left side. -/
theorem impossible (A : J → Row K I) (w : J → K)
    (zeroColumns : ∀ i, (combine A w).coeff i = 0)
    (nonzeroTarget : (combine A w).target ≠ 0) :
    ¬ ∃ x, ∀ j, Satisfies (A j) x := by
  rintro ⟨x,h⟩
  have row := satisfies_combine A w x h
  unfold Satisfies evalRow at row
  simp only [zeroColumns,zero_mul,sum_const_zero] at row
  exact nonzeroTarget row.symm

/-- A certified pivot explicitly recovers a variable from the remaining terms. -/
theorem solve_pivot [DecidableEq I] (A : J → Row K I) (w : J → K) (i : I)
    (one : (combine A w).coeff i = 1) (x : I → K) (h : ∀ j, Satisfies (A j) x) :
    x i = (combine A w).target -
      ∑ k ∈ (univ : Finset I).erase i, (combine A w).coeff k * x k := by
  have row := satisfies_combine A w x h
  unfold Satisfies evalRow at row
  rw [← sum_erase_add _ _ (mem_univ i), one, one_mul] at row
  exact eq_sub_of_add_eq (by simpa only [add_comm] using row)

#print axioms satisfies_combine
#print axioms impossible
#print axioms solve_pivot

end Erdos132.FiveChartRows
