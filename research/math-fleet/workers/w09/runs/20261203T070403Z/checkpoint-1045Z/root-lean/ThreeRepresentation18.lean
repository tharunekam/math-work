import ThreeData
import EndpointRepresentation
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open Finset

private theorem denominators_18 :
    ∀ s ∈ range 18, CertifiedChoose.choose 18 (Full.singletons 18 s) *
      (denominator 18 / CertifiedChoose.choose 18 (Full.singletons 18 s)) = denominator 18 := by
  decide +kernel

private theorem weight_18_0_0 :
    Full.weight (weights 18) 0 0 = Full.computedWeight 18 (denominator 18) 0 0 := by
  decide +kernel

private theorem weight_18_0_1 :
    Full.weight (weights 18) 0 1 = Full.computedWeight 18 (denominator 18) 0 1 := by
  decide +kernel

private theorem weight_18_0_2 :
    Full.weight (weights 18) 0 2 = Full.computedWeight 18 (denominator 18) 0 2 := by
  decide +kernel

private theorem weight_18_0_3 :
    Full.weight (weights 18) 0 3 = Full.computedWeight 18 (denominator 18) 0 3 := by
  decide +kernel

private theorem weight_18_0_4 :
    Full.weight (weights 18) 0 4 = Full.computedWeight 18 (denominator 18) 0 4 := by
  decide +kernel

private theorem weight_18_1_0 :
    Full.weight (weights 18) 1 0 = Full.computedWeight 18 (denominator 18) 1 0 := by
  decide +kernel

private theorem weight_18_1_1 :
    Full.weight (weights 18) 1 1 = Full.computedWeight 18 (denominator 18) 1 1 := by
  decide +kernel

private theorem weight_18_1_2 :
    Full.weight (weights 18) 1 2 = Full.computedWeight 18 (denominator 18) 1 2 := by
  decide +kernel

private theorem weight_18_1_3 :
    Full.weight (weights 18) 1 3 = Full.computedWeight 18 (denominator 18) 1 3 := by
  decide +kernel

private theorem weight_18_1_4 :
    Full.weight (weights 18) 1 4 = Full.computedWeight 18 (denominator 18) 1 4 := by
  decide +kernel

private theorem weight_18_2_0 :
    Full.weight (weights 18) 2 0 = Full.computedWeight 18 (denominator 18) 2 0 := by
  decide +kernel

private theorem weight_18_2_1 :
    Full.weight (weights 18) 2 1 = Full.computedWeight 18 (denominator 18) 2 1 := by
  decide +kernel

private theorem weight_18_2_2 :
    Full.weight (weights 18) 2 2 = Full.computedWeight 18 (denominator 18) 2 2 := by
  decide +kernel

private theorem weight_18_2_3 :
    Full.weight (weights 18) 2 3 = Full.computedWeight 18 (denominator 18) 2 3 := by
  decide +kernel

private theorem weight_18_2_4 :
    Full.weight (weights 18) 2 4 = Full.computedWeight 18 (denominator 18) 2 4 := by
  decide +kernel

private theorem weight_18_3_0 :
    Full.weight (weights 18) 3 0 = Full.computedWeight 18 (denominator 18) 3 0 := by
  decide +kernel

private theorem weight_18_3_1 :
    Full.weight (weights 18) 3 1 = Full.computedWeight 18 (denominator 18) 3 1 := by
  decide +kernel

private theorem weight_18_3_2 :
    Full.weight (weights 18) 3 2 = Full.computedWeight 18 (denominator 18) 3 2 := by
  decide +kernel

private theorem weight_18_3_3 :
    Full.weight (weights 18) 3 3 = Full.computedWeight 18 (denominator 18) 3 3 := by
  decide +kernel

private theorem weight_18_3_4 :
    Full.weight (weights 18) 3 4 = Full.computedWeight 18 (denominator 18) 3 4 := by
  decide +kernel

private theorem weight_18_4_0 :
    Full.weight (weights 18) 4 0 = Full.computedWeight 18 (denominator 18) 4 0 := by
  decide +kernel

private theorem weight_18_4_1 :
    Full.weight (weights 18) 4 1 = Full.computedWeight 18 (denominator 18) 4 1 := by
  decide +kernel

private theorem weight_18_4_2 :
    Full.weight (weights 18) 4 2 = Full.computedWeight 18 (denominator 18) 4 2 := by
  decide +kernel

private theorem weight_18_4_3 :
    Full.weight (weights 18) 4 3 = Full.computedWeight 18 (denominator 18) 4 3 := by
  decide +kernel

private theorem weight_18_4_4 :
    Full.weight (weights 18) 4 4 = Full.computedWeight 18 (denominator 18) 4 4 := by
  decide +kernel

theorem representation_18 : Full.checkRepresentation 18 (denominator 18) (weights 18) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, denominators_18, ?_⟩
  intro i hi j hj
  have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
  have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
  interval_cases i <;> interval_cases j
  · exact weight_18_0_0
  · exact weight_18_0_1
  · exact weight_18_0_2
  · exact weight_18_0_3
  · exact weight_18_0_4
  · exact weight_18_1_0
  · exact weight_18_1_1
  · exact weight_18_1_2
  · exact weight_18_1_3
  · exact weight_18_1_4
  · exact weight_18_2_0
  · exact weight_18_2_1
  · exact weight_18_2_2
  · exact weight_18_2_3
  · exact weight_18_2_4
  · exact weight_18_3_0
  · exact weight_18_3_1
  · exact weight_18_3_2
  · exact weight_18_3_3
  · exact weight_18_3_4
  · exact weight_18_4_0
  · exact weight_18_4_1
  · exact weight_18_4_2
  · exact weight_18_4_3
  · exact weight_18_4_4

#print axioms representation_18
end MO121687.ThreeData
