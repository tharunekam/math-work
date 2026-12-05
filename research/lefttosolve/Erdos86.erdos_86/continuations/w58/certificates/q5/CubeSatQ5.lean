import CubeSatQ4
import Std.Tactic.BVDecide.LRAT.Parser

/-! Exact fixed-empty optimum in the five-cube. `prepare_q5_lrat.py stage`
expands the checked XZ archive beside this source. The parser is pure. The
kernel checks the resulting LRAT actions against the cube CNF and its
satisfying-extension theorem from `CubeSatQ4`. -/
namespace MathFleet.W58.CubeSat
open Std.Tactic.BVDecide

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def q5Trace : String := include_str "q5_empty56.lrat"

private def proofQ5 : Array LRAT.IntAction :=
  match LRAT.parseLRATProof q5Trace.toUTF8 with
  | .ok actions => actions
  | .error _ => #[]

theorem impossible_56 : (cnf 5 56).Unsat :=
  LRAT.check_sound proofQ5 (cnf 5 56) (by decide +kernel)

theorem q5_fixed_empty_upper (missing : Nat → Bool) (hs : SquareFree 5 missing)
    (he : OriginEmpty 5 missing) : 80 - prefixCount missing 80 ≤ 55 := by
  have h := retained_lt_of_unsat 5 56 (by decide) (by decide +kernel) impossible_56 missing hs he
  change 80 - prefixCount missing 80 < 56 at h
  omega

/-- Axis-major retained-edge mask for a five-cube witness with 55 edges. -/
def q5WitnessMissing (e : Nat) : Bool := !(0xbddee77b53cf6ff8f69c : Nat).testBit e

theorem q5_fixed_empty_attained : ∃ missing, SquareFree 5 missing ∧ OriginEmpty 5 missing ∧
    80 - prefixCount missing 80 = 55 := by
  refine ⟨q5WitnessMissing, squareFree_of_scan (by decide +kernel), ?_, by decide +kernel⟩
  exact List.all_eq_true.mp (show (face 5 0 1 0).all q5WitnessMissing = true by decide +kernel)

#print axioms impossible_56
#print axioms q5_fixed_empty_upper
#print axioms q5_fixed_empty_attained
end MathFleet.W58.CubeSat
