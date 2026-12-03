import ThreeData
import EndpointRepresentation
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open Finset

theorem representation_14 : Full.checkRepresentation 14 (denominator 14) (weights 14) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro i hi j hj
    have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
    have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
    interval_cases i <;> interval_cases j <;> decide +kernel

#print axioms representation_14
end MO121687.ThreeData
