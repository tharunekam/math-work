prelude
import RamseyPaleyCompression
import RamseyPaleySquare
import Init.Data.List.Nat.Range

namespace Erdos77PaleySquare

open Erdos77PaleyCompression Erdos77PaleyTensor Erdos77PaleyBase

def selected (x y : Nat) : Nat := if code.contains (x,y) then 1 else 0

theorem selected_cap : SquareCap selected := by
  have h : (List.range 10).all (fun i => (List.range 10).all (fun j =>
      decide (mass (fiber i) (fiber j) selected ≤ 1))) = true := by
    decide +kernel
  intro i j hi hj
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))
    j (List.mem_range.mpr hj))

theorem selected_mass : mass outside outside selected = 17 := by decide +kernel

/-- The maximum for the physical cap-one witness-square problem is 17,
both for zero-one selections and when nonnegative integer multiplicity is allowed. -/
theorem exact_square_maximum :
    (∀ f : Nat → Nat → Nat, SquareCap f → mass outside outside f ≤ 17) ∧
    ∃ f : Nat → Nat → Nat, (∀ x y, f x y ≤ 1) ∧ SquareCap f ∧ mass outside outside f = 17 := by
  refine ⟨square_upper, selected, ?_, selected_cap, selected_mass⟩
  intro x y
  unfold selected
  split <;> decide

end Erdos77PaleySquare
#print axioms Erdos77PaleySquare.selected_cap
#print axioms Erdos77PaleySquare.selected_mass
#print axioms Erdos77PaleySquare.exact_square_maximum
