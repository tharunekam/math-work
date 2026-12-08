import BinaryResidualFactors
import ExtendedSeed53

namespace BinaryResidualFermat

open BinaryResidualFactors

def residuals : List Nat := [A 2657, B 2657, A 3761, B 3761]

private def fermatCheck (c : Nat) : Bool :=
  decide (3 < c) && (decide (c-1 < 16^941) &&
    decide (ExtendedSeed53.powSteps c 3 941 (c-1) ≠ 1))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem four_checked : residuals.all fermatCheck = true := by decide +kernel

/-- Base 3 witnesses failure of Fermat's congruence for both factors of each residual. -/
theorem four_fermat_failures {c : Nat} (hc : c ∈ residuals) :
    3 < c ∧ 3^(c-1)%c ≠ 1 := by
  have h := (List.all_eq_true.mp four_checked) c hc
  simp only [fermatCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  rw [← ExtendedSeed53.powSteps_spec c 3 941 (c-1) h.2.1]
  exact h.2.2

end BinaryResidualFermat
