module

public import PositiveModel
public import PositiveFourteen

/-! Exact finite thresholds for the first forced dissociated five-set among
positive reals and arbitrary reals, in Erdős problem 963. -/
@[expose] public section
namespace JSP801
open Finset
open scoped Pointwise

theorem fourteen_positive_reals {A : Finset ℝ} (size : 14 ≤ A.card)
    (positive : ∀ a ∈ A, 0 < a) :
    ∃ B ⊆ A, B.card = 5 ∧ AddDissociated (B : Set ℝ) :=
  positive_real_threshold_of_int 14 5
    (fun _ ↦ PositiveFourteen.at_least_fourteen_positive) size positive

#print axioms fourteen_positive_reals
end JSP801
