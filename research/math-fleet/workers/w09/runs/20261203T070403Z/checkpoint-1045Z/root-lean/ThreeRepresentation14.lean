import ThreeData
import EndpointRepresentation
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open Finset

private theorem denominators_14 :
    ∀ s ∈ range 14, CertifiedChoose.choose 14 (Full.singletons 14 s) *
      (denominator 14 / CertifiedChoose.choose 14 (Full.singletons 14 s)) = denominator 14 := by
  decide +kernel

private theorem weight_14_0_0 :
    Full.weight (weights 14) 0 0 = Full.computedWeight 14 (denominator 14) 0 0 := by
  decide +kernel

private theorem weight_14_0_1 :
    Full.weight (weights 14) 0 1 = Full.computedWeight 14 (denominator 14) 0 1 := by
  decide +kernel

private theorem weight_14_0_2 :
    Full.weight (weights 14) 0 2 = Full.computedWeight 14 (denominator 14) 0 2 := by
  decide +kernel

private theorem weight_14_0_3 :
    Full.weight (weights 14) 0 3 = Full.computedWeight 14 (denominator 14) 0 3 := by
  decide +kernel

private theorem weight_14_0_4 :
    Full.weight (weights 14) 0 4 = Full.computedWeight 14 (denominator 14) 0 4 := by
  decide +kernel

private theorem weight_14_1_0 :
    Full.weight (weights 14) 1 0 = Full.computedWeight 14 (denominator 14) 1 0 := by
  decide +kernel

private theorem weight_14_1_1 :
    Full.weight (weights 14) 1 1 = Full.computedWeight 14 (denominator 14) 1 1 := by
  decide +kernel

private theorem weight_14_1_2 :
    Full.weight (weights 14) 1 2 = Full.computedWeight 14 (denominator 14) 1 2 := by
  decide +kernel

private theorem weight_14_1_3 :
    Full.weight (weights 14) 1 3 = Full.computedWeight 14 (denominator 14) 1 3 := by
  decide +kernel

private theorem weight_14_1_4 :
    Full.weight (weights 14) 1 4 = Full.computedWeight 14 (denominator 14) 1 4 := by
  decide +kernel

private theorem weight_14_2_0 :
    Full.weight (weights 14) 2 0 = Full.computedWeight 14 (denominator 14) 2 0 := by
  decide +kernel

private theorem weight_14_2_1 :
    Full.weight (weights 14) 2 1 = Full.computedWeight 14 (denominator 14) 2 1 := by
  decide +kernel

private theorem weight_14_2_2 :
    Full.weight (weights 14) 2 2 = Full.computedWeight 14 (denominator 14) 2 2 := by
  decide +kernel

private theorem weight_14_2_3 :
    Full.weight (weights 14) 2 3 = Full.computedWeight 14 (denominator 14) 2 3 := by
  decide +kernel

private theorem weight_14_2_4 :
    Full.weight (weights 14) 2 4 = Full.computedWeight 14 (denominator 14) 2 4 := by
  decide +kernel

private theorem weight_14_3_0 :
    Full.weight (weights 14) 3 0 = Full.computedWeight 14 (denominator 14) 3 0 := by
  decide +kernel

private theorem weight_14_3_1 :
    Full.weight (weights 14) 3 1 = Full.computedWeight 14 (denominator 14) 3 1 := by
  decide +kernel

private theorem weight_14_3_2 :
    Full.weight (weights 14) 3 2 = Full.computedWeight 14 (denominator 14) 3 2 := by
  decide +kernel

private theorem weight_14_3_3 :
    Full.weight (weights 14) 3 3 = Full.computedWeight 14 (denominator 14) 3 3 := by
  decide +kernel

private theorem weight_14_3_4 :
    Full.weight (weights 14) 3 4 = Full.computedWeight 14 (denominator 14) 3 4 := by
  decide +kernel

private theorem weight_14_4_0 :
    Full.weight (weights 14) 4 0 = Full.computedWeight 14 (denominator 14) 4 0 := by
  decide +kernel

private theorem weight_14_4_1 :
    Full.weight (weights 14) 4 1 = Full.computedWeight 14 (denominator 14) 4 1 := by
  decide +kernel

private theorem weight_14_4_2 :
    Full.weight (weights 14) 4 2 = Full.computedWeight 14 (denominator 14) 4 2 := by
  decide +kernel

private theorem weight_14_4_3 :
    Full.weight (weights 14) 4 3 = Full.computedWeight 14 (denominator 14) 4 3 := by
  decide +kernel

private theorem weight_14_4_4 :
    Full.weight (weights 14) 4 4 = Full.computedWeight 14 (denominator 14) 4 4 := by
  decide +kernel

theorem representation_14 : Full.checkRepresentation 14 (denominator 14) (weights 14) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, denominators_14, ?_⟩
  intro i hi j hj
  have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
  have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
  interval_cases i <;> interval_cases j
  · exact weight_14_0_0
  · exact weight_14_0_1
  · exact weight_14_0_2
  · exact weight_14_0_3
  · exact weight_14_0_4
  · exact weight_14_1_0
  · exact weight_14_1_1
  · exact weight_14_1_2
  · exact weight_14_1_3
  · exact weight_14_1_4
  · exact weight_14_2_0
  · exact weight_14_2_1
  · exact weight_14_2_2
  · exact weight_14_2_3
  · exact weight_14_2_4
  · exact weight_14_3_0
  · exact weight_14_3_1
  · exact weight_14_3_2
  · exact weight_14_3_3
  · exact weight_14_3_4
  · exact weight_14_4_0
  · exact weight_14_4_1
  · exact weight_14_4_2
  · exact weight_14_4_3
  · exact weight_14_4_4

#print axioms representation_14
end MO121687.ThreeData
