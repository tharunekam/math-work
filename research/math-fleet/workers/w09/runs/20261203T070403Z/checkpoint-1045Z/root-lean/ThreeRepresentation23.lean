import ThreeData
import EndpointRepresentation
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open Finset

private theorem denominators_23 :
    ∀ s ∈ range 23, CertifiedChoose.choose 23 (Full.singletons 23 s) *
      (denominator 23 / CertifiedChoose.choose 23 (Full.singletons 23 s)) = denominator 23 := by
  decide +kernel

private theorem weight_23_0_0 :
    Full.weight (weights 23) 0 0 = Full.computedWeight 23 (denominator 23) 0 0 := by
  decide +kernel

private theorem weight_23_0_1 :
    Full.weight (weights 23) 0 1 = Full.computedWeight 23 (denominator 23) 0 1 := by
  decide +kernel

private theorem weight_23_0_2 :
    Full.weight (weights 23) 0 2 = Full.computedWeight 23 (denominator 23) 0 2 := by
  decide +kernel

private theorem weight_23_0_3 :
    Full.weight (weights 23) 0 3 = Full.computedWeight 23 (denominator 23) 0 3 := by
  decide +kernel

private theorem weight_23_0_4 :
    Full.weight (weights 23) 0 4 = Full.computedWeight 23 (denominator 23) 0 4 := by
  decide +kernel

private theorem weight_23_1_0 :
    Full.weight (weights 23) 1 0 = Full.computedWeight 23 (denominator 23) 1 0 := by
  decide +kernel

private theorem weight_23_1_1 :
    Full.weight (weights 23) 1 1 = Full.computedWeight 23 (denominator 23) 1 1 := by
  decide +kernel

private theorem weight_23_1_2 :
    Full.weight (weights 23) 1 2 = Full.computedWeight 23 (denominator 23) 1 2 := by
  decide +kernel

private theorem weight_23_1_3 :
    Full.weight (weights 23) 1 3 = Full.computedWeight 23 (denominator 23) 1 3 := by
  decide +kernel

private theorem weight_23_1_4 :
    Full.weight (weights 23) 1 4 = Full.computedWeight 23 (denominator 23) 1 4 := by
  decide +kernel

private theorem weight_23_2_0 :
    Full.weight (weights 23) 2 0 = Full.computedWeight 23 (denominator 23) 2 0 := by
  decide +kernel

private theorem weight_23_2_1 :
    Full.weight (weights 23) 2 1 = Full.computedWeight 23 (denominator 23) 2 1 := by
  decide +kernel

private theorem weight_23_2_2 :
    Full.weight (weights 23) 2 2 = Full.computedWeight 23 (denominator 23) 2 2 := by
  decide +kernel

private theorem weight_23_2_3 :
    Full.weight (weights 23) 2 3 = Full.computedWeight 23 (denominator 23) 2 3 := by
  decide +kernel

private theorem weight_23_2_4 :
    Full.weight (weights 23) 2 4 = Full.computedWeight 23 (denominator 23) 2 4 := by
  decide +kernel

private theorem weight_23_3_0 :
    Full.weight (weights 23) 3 0 = Full.computedWeight 23 (denominator 23) 3 0 := by
  decide +kernel

private theorem weight_23_3_1 :
    Full.weight (weights 23) 3 1 = Full.computedWeight 23 (denominator 23) 3 1 := by
  decide +kernel

private theorem weight_23_3_2 :
    Full.weight (weights 23) 3 2 = Full.computedWeight 23 (denominator 23) 3 2 := by
  decide +kernel

private theorem weight_23_3_3 :
    Full.weight (weights 23) 3 3 = Full.computedWeight 23 (denominator 23) 3 3 := by
  decide +kernel

private theorem weight_23_3_4 :
    Full.weight (weights 23) 3 4 = Full.computedWeight 23 (denominator 23) 3 4 := by
  decide +kernel

private theorem weight_23_4_0 :
    Full.weight (weights 23) 4 0 = Full.computedWeight 23 (denominator 23) 4 0 := by
  decide +kernel

private theorem weight_23_4_1 :
    Full.weight (weights 23) 4 1 = Full.computedWeight 23 (denominator 23) 4 1 := by
  decide +kernel

private theorem weight_23_4_2 :
    Full.weight (weights 23) 4 2 = Full.computedWeight 23 (denominator 23) 4 2 := by
  decide +kernel

private theorem weight_23_4_3 :
    Full.weight (weights 23) 4 3 = Full.computedWeight 23 (denominator 23) 4 3 := by
  decide +kernel

private theorem weight_23_4_4 :
    Full.weight (weights 23) 4 4 = Full.computedWeight 23 (denominator 23) 4 4 := by
  decide +kernel

theorem representation_23 : Full.checkRepresentation 23 (denominator 23) (weights 23) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, denominators_23, ?_⟩
  intro i hi j hj
  have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
  have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
  interval_cases i <;> interval_cases j
  · exact weight_23_0_0
  · exact weight_23_0_1
  · exact weight_23_0_2
  · exact weight_23_0_3
  · exact weight_23_0_4
  · exact weight_23_1_0
  · exact weight_23_1_1
  · exact weight_23_1_2
  · exact weight_23_1_3
  · exact weight_23_1_4
  · exact weight_23_2_0
  · exact weight_23_2_1
  · exact weight_23_2_2
  · exact weight_23_2_3
  · exact weight_23_2_4
  · exact weight_23_3_0
  · exact weight_23_3_1
  · exact weight_23_3_2
  · exact weight_23_3_3
  · exact weight_23_3_4
  · exact weight_23_4_0
  · exact weight_23_4_1
  · exact weight_23_4_2
  · exact weight_23_4_3
  · exact weight_23_4_4

#print axioms representation_23
end MO121687.ThreeData
