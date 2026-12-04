import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.LogCollision20
import Mathlib

/-! Six explicit inputs from the mixed-circle construction, not a field survey.
The order-41 element is 655594, the order-25 element is 794739, and the
second mixed-circle trace selector gives the Artin–Schreier target 311155.
The three adjacent input pairs below are checked directly through the
existing packed GF(2^20) logarithm certificate. -/

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

def twentyHeldoutPairs : List (ℕ × ℕ × ℕ) :=
  [(16286,369139,964714),(841656,569900,931725),(891802,109486,511336)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem twenty_heldout_rows_checked :
    twentyLogRowCheck (25559,551115,twentyHeldoutPairs)=true ∧
    twentyLogRowCheck (587201,903055,twentyHeldoutPairs)=true ∧
    ((2^6*25559 : ℕ)%1048575)=587201 ∧
    packedPow 20 9 551115 7 64=903055 := by
  decide +kernel

theorem twenty_heldout_six_bounds :
    6≤diffUnif 20 25559 ∧ 6≤diffUnif 20 587201 :=
  ⟨twenty_log_collision_six twenty_heldout_rows_checked.1,
   twenty_log_collision_six twenty_heldout_rows_checked.2.1⟩

end MathFleet.W23.A401119
