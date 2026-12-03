import ThreeData
import EndpointRepresentation
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open Finset

private theorem denominators_32 :
    ∀ s ∈ range 32, CertifiedChoose.choose 32 (Full.singletons 32 s) *
      (denominator 32 / CertifiedChoose.choose 32 (Full.singletons 32 s)) = denominator 32 := by
  decide +kernel

private theorem weight_32_0_0 :
    Full.weight (weights 32) 0 0 = Full.computedWeight 32 (denominator 32) 0 0 := by
  decide +kernel

private theorem weight_32_0_1 :
    Full.weight (weights 32) 0 1 = Full.computedWeight 32 (denominator 32) 0 1 := by
  decide +kernel

private theorem weight_32_0_2 :
    Full.weight (weights 32) 0 2 = Full.computedWeight 32 (denominator 32) 0 2 := by
  decide +kernel

private theorem weight_32_0_3 :
    Full.weight (weights 32) 0 3 = Full.computedWeight 32 (denominator 32) 0 3 := by
  decide +kernel

private theorem weight_32_0_4 :
    Full.weight (weights 32) 0 4 = Full.computedWeight 32 (denominator 32) 0 4 := by
  decide +kernel

private theorem weight_32_1_0 :
    Full.weight (weights 32) 1 0 = Full.computedWeight 32 (denominator 32) 1 0 := by
  decide +kernel

private theorem weight_32_1_1 :
    Full.weight (weights 32) 1 1 = Full.computedWeight 32 (denominator 32) 1 1 := by
  decide +kernel

private theorem weight_32_1_2 :
    Full.weight (weights 32) 1 2 = Full.computedWeight 32 (denominator 32) 1 2 := by
  decide +kernel

private theorem weight_32_1_3 :
    Full.weight (weights 32) 1 3 = Full.computedWeight 32 (denominator 32) 1 3 := by
  decide +kernel

private theorem weight_32_1_4 :
    Full.weight (weights 32) 1 4 = Full.computedWeight 32 (denominator 32) 1 4 := by
  decide +kernel

private theorem weight_32_2_0 :
    Full.weight (weights 32) 2 0 = Full.computedWeight 32 (denominator 32) 2 0 := by
  decide +kernel

private theorem weight_32_2_1 :
    Full.weight (weights 32) 2 1 = Full.computedWeight 32 (denominator 32) 2 1 := by
  decide +kernel

private theorem weight_32_2_2 :
    Full.weight (weights 32) 2 2 = Full.computedWeight 32 (denominator 32) 2 2 := by
  decide +kernel

private theorem weight_32_2_3 :
    Full.weight (weights 32) 2 3 = Full.computedWeight 32 (denominator 32) 2 3 := by
  decide +kernel

private theorem weight_32_2_4 :
    Full.weight (weights 32) 2 4 = Full.computedWeight 32 (denominator 32) 2 4 := by
  decide +kernel

private theorem weight_32_3_0 :
    Full.weight (weights 32) 3 0 = Full.computedWeight 32 (denominator 32) 3 0 := by
  decide +kernel

private theorem weight_32_3_1 :
    Full.weight (weights 32) 3 1 = Full.computedWeight 32 (denominator 32) 3 1 := by
  decide +kernel

private theorem weight_32_3_2 :
    Full.weight (weights 32) 3 2 = Full.computedWeight 32 (denominator 32) 3 2 := by
  decide +kernel

private theorem weight_32_3_3 :
    Full.weight (weights 32) 3 3 = Full.computedWeight 32 (denominator 32) 3 3 := by
  decide +kernel

private theorem weight_32_3_4 :
    Full.weight (weights 32) 3 4 = Full.computedWeight 32 (denominator 32) 3 4 := by
  decide +kernel

private theorem weight_32_4_0 :
    Full.weight (weights 32) 4 0 = Full.computedWeight 32 (denominator 32) 4 0 := by
  decide +kernel

private theorem weight_32_4_1 :
    Full.weight (weights 32) 4 1 = Full.computedWeight 32 (denominator 32) 4 1 := by
  decide +kernel

private theorem weight_32_4_2 :
    Full.weight (weights 32) 4 2 = Full.computedWeight 32 (denominator 32) 4 2 := by
  decide +kernel

private theorem weight_32_4_3 :
    Full.weight (weights 32) 4 3 = Full.computedWeight 32 (denominator 32) 4 3 := by
  decide +kernel

private theorem weight_32_4_4 :
    Full.weight (weights 32) 4 4 = Full.computedWeight 32 (denominator 32) 4 4 := by
  decide +kernel

theorem representation_32 : Full.checkRepresentation 32 (denominator 32) (weights 32) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, denominators_32, ?_⟩
  intro i hi j hj
  have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
  have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
  interval_cases i <;> interval_cases j
  · exact weight_32_0_0
  · exact weight_32_0_1
  · exact weight_32_0_2
  · exact weight_32_0_3
  · exact weight_32_0_4
  · exact weight_32_1_0
  · exact weight_32_1_1
  · exact weight_32_1_2
  · exact weight_32_1_3
  · exact weight_32_1_4
  · exact weight_32_2_0
  · exact weight_32_2_1
  · exact weight_32_2_2
  · exact weight_32_2_3
  · exact weight_32_2_4
  · exact weight_32_3_0
  · exact weight_32_3_1
  · exact weight_32_3_2
  · exact weight_32_3_3
  · exact weight_32_3_4
  · exact weight_32_4_0
  · exact weight_32_4_1
  · exact weight_32_4_2
  · exact weight_32_4_3
  · exact weight_32_4_4

#print axioms representation_32
end MO121687.ThreeData
