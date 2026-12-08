import BinaryResidualFactors
import ExtendedSeed53

namespace BinaryResidualFermat

open BinaryResidualFactors

def residuals : List Nat := [A 2657, B 2657, A 3761, B 3761]

def tripleLower (p : Nat) : Nat :=
  let z := 2^p
  let y := 2^((p+1)/2)
  z^2 + z + 1 - y*(z+1)

def tripleUpper (p : Nat) : Nat :=
  let z := 2^p
  let y := 2^((p+1)/2)
  (z^2 + z + 1 + y*(z+1)) / 13

def tripleResiduals : List Nat :=
  [tripleLower 2657, tripleUpper 2657, tripleLower 3761, tripleUpper 3761]

def allResiduals : List Nat := residuals ++ tripleResiduals

private def fermatCheck (c : Nat) : Bool :=
  decide (3 < c) && (decide (c-1 < 16^1882) &&
    decide (ExtendedSeed53.powSteps c 3 1882 (c-1) ≠ 1))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem eight_checked : allResiduals.all fermatCheck = true := by decide +kernel

/-- Base 3 witnesses failure of Fermat's congruence at all eight ordinary and triple factors. -/
theorem eight_fermat_failures {c : Nat} (hc : c ∈ allResiduals) :
    3 < c ∧ 3^(c-1)%c ≠ 1 := by
  have h := (List.all_eq_true.mp eight_checked) c hc
  simp only [fermatCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  rw [← ExtendedSeed53.powSteps_spec c 3 1882 (c-1) h.2.1]
  exact h.2.2

theorem four_fermat_failures {c : Nat} (hc : c ∈ residuals) :
    3 < c ∧ 3^(c-1)%c ≠ 1 := by
  exact eight_fermat_failures (List.mem_append_left _ hc)

end BinaryResidualFermat
