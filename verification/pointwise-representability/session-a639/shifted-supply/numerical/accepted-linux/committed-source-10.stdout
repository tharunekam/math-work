prelude
import SunPeelingCertificateA639
import Init.Data.Nat.Gcd

/-!
# Gcd capacities for the original finite core

This module connects the exponent-based coordinate weights of
SunPeelingCertificateA639 to the gcd fiber capacities used by the CRT bridge.
Every check uses the original coreRows and axes, including their order and
multiplicity. The source certificate for this interface has Git blob
31e34dbb582fbcb5bdc3c6e7d263b9905ffbdc1f.

The original prime-order peeling argument belongs to
sess-20261208-1450-91c7b2. Session sess-20261210-0037-a639 owns the finite
peeling certificate and the abstract counting results. Session
sess-20261210-0100-a62e contributes this finite arithmetic interface within
its existing actual-axis and CRT scope.
-/

namespace SunCoreDataBridgeA62e

open SunPeelingCertificateA639

/-- The coordinate capacity obtained from a modulus and one original axis. -/
def gcdAxisWeight (m : Nat) (axis : Axis) : Nat :=
  min axis.2.2
    ((axis.1 ^ axis.2.1) / Nat.gcd m (axis.1 ^ axis.2.1))

/-- The product of the five gcd capacities at the actual axis lower bounds. -/
def gcdWeight (row : Row) : Nat :=
  min 44 (81 / Nat.gcd row.2 81) *
    min 18 (25 / Nat.gcd row.2 25) *
    min 6 (7 / Nat.gcd row.2 7) *
    min 8 (11 / Nat.gcd row.2 11) *
    min 13 (13 / Nat.gcd row.2 13)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
/-- Closed check of all 48-by-5 coordinate capacity identities. -/
theorem gcd_axis_weights_checked :
    coreRows.all (fun row =>
      axes.all (fun axis =>
        decide (gcdAxisWeight row.2 axis = axisWeight row.2 axis))) = true := by
  decide +kernel

/-- Each original core coordinate has the same gcd and exponent-based capacity. -/
theorem gcdAxisWeight_eq_axisWeight (row : Row) (hrow : row ∈ coreRows)
    (axis : Axis) (haxis : axis ∈ axes) :
    gcdAxisWeight row.2 axis = axisWeight row.2 axis := by
  have h := List.all_eq_true.mp gcd_axis_weights_checked row hrow
  exact of_decide_eq_true (List.all_eq_true.mp h axis haxis)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
/-- Closed check that the explicit five-factor product preserves every row weight. -/
theorem gcd_weights_checked :
    coreRows.all (fun row => decide (gcdWeight row = mixedWeight row)) = true := by
  decide +kernel

/-- The original mixed weight equals the explicit gcd capacity for every core row. -/
theorem gcdWeight_eq_mixedWeight (row : Row) (hrow : row ∈ coreRows) :
    gcdWeight row = mixedWeight row := by
  exact of_decide_eq_true (List.all_eq_true.mp gcd_weights_checked row hrow)

/-- The pure rows retain their original labels, moduli, order and multiplicity. -/
theorem pure_coreRows :
    coreRows.filter isPure =
      [(7, 3), (11, 5), (19, 9), (23, 11), (67, 11),
       (151, 25), (163, 81), (547, 7), (3851, 11), (8951, 25)] := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
/-- The gcd capacities have the original exact mixed budget on the original filter. -/
theorem gcd_mixed_budget :
    ((coreRows.filter (fun row => !(isPure row))).map gcdWeight).sum = 493473 := by
  decide +kernel

/-- The gcd budget agrees with the named budget of the original certificate. -/
theorem gcd_mixed_budget_eq_mixedBudget :
    ((coreRows.filter (fun row => !(isPure row))).map gcdWeight).sum = mixedBudget := by
  have h := core_budget_identity
  have hg := gcd_mixed_budget
  omega

end SunCoreDataBridgeA62e
