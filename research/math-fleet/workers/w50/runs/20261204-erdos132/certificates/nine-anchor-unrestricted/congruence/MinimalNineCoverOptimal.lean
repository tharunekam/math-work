import MinimalNineCoverBank
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Erdos132.MinimalNineCover

open Finset

/-- Dual-weight lower bound. Every chosen numerical incidence row comes
from the checked bank. Covering the 45 weighted triangular targets and the
centered dodecagon alone already requires at least eleven rows. -/
theorem eleven_necessary {α : Type*} [DecidableEq α] (selected : Finset α)
    (row : α → Nat × Nat) (valid : ∀ i∈selected,row i∈bank)
    (cover : ∀ j : Fin 45,∃ i∈selected,(row i).2.testBit (orbit j)=true)
    (center : ∃ i∈selected,(row i).2.testBit 151=true) :
    11≤selected.card := by
  classical
  have ok (i : α) (hi : i∈selected) := List.all_eq_true.mp bank_valid (row i) (valid i hi)
  have upper (i : α) (hi : i∈selected) : credit (row i).2≤37 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (ok i hi)).1
  obtain ⟨z,hz,fixed⟩ := center
  have noCredit : credit (row z).2=0 := by
    have h := (Bool.and_eq_true_iff.mp (ok z hz)).2
    have result : decide (credit (row z).2=0)=true := by simpa [fixed] using h
    exact of_decide_eq_true result
  let piece := fun (j : Fin 45) (i : α) =>
    if (row i).2.testBit (orbit j) then weight j else 0
  have coverage (j : Fin 45) : weight j≤∑ i∈selected,piece j i := by
    obtain ⟨i,hi,present⟩ := cover j
    have paid : piece j i=weight j := by simp [piece,present]
    rw [←paid]
    exact Finset.single_le_sum (fun _ _=>Nat.zero_le _) hi
  have total : mass≤(selected.card-1)*37 := by
    calc mass = ∑ j : Fin 45,weight j := Fin.sum_ofFn weight
      _ ≤ ∑ j : Fin 45,∑ i∈selected,piece j i := Finset.sum_le_sum fun j _=>coverage j
      _ = ∑ i∈selected,∑ j : Fin 45,piece j i := Finset.sum_comm
      _ = ∑ i∈selected,credit (row i).2 := by
        apply Finset.sum_congr rfl
        intro i _
        exact (Fin.sum_ofFn (fun j : Fin 45=>piece j i)).symm
      _ = ∑ i∈selected.erase z,credit (row i).2 := by
        rw [←Finset.add_sum_erase selected (fun i=>credit (row i).2) hz,noCredit,zero_add]
      _ ≤ ∑ _i∈selected.erase z,37 := Finset.sum_le_sum fun i hi=>upper i (mem_of_mem_erase hi)
      _ = (selected.card-1)*37 := by simp [Finset.card_erase_of_mem hz]
  rw [dual_mass] at total
  omega

end Erdos132.MinimalNineCover
#print axioms Erdos132.MinimalNineCover.eleven_necessary
