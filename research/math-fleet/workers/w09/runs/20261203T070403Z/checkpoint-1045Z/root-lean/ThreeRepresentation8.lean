import ThreeData
import EndpointRepresentation
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open Finset

private theorem denominators_8 :
    ∀ s ∈ range 8, CertifiedChoose.choose 8 (Full.singletons 8 s) *
      (denominator 8 / CertifiedChoose.choose 8 (Full.singletons 8 s)) = denominator 8 := by
  decide +kernel

private theorem weight_8_0_0 :
    Full.weight (weights 8) 0 0 = Full.computedWeight 8 (denominator 8) 0 0 := by
  decide +kernel

private theorem weight_8_0_1 :
    Full.weight (weights 8) 0 1 = Full.computedWeight 8 (denominator 8) 0 1 := by
  decide +kernel

private theorem weight_8_0_2 :
    Full.weight (weights 8) 0 2 = Full.computedWeight 8 (denominator 8) 0 2 := by
  decide +kernel

private theorem weight_8_0_3 :
    Full.weight (weights 8) 0 3 = Full.computedWeight 8 (denominator 8) 0 3 := by
  decide +kernel

private theorem weight_8_0_4 :
    Full.weight (weights 8) 0 4 = Full.computedWeight 8 (denominator 8) 0 4 := by
  decide +kernel

private theorem weight_8_1_0 :
    Full.weight (weights 8) 1 0 = Full.computedWeight 8 (denominator 8) 1 0 := by
  decide +kernel

private theorem weight_8_1_1 :
    Full.weight (weights 8) 1 1 = Full.computedWeight 8 (denominator 8) 1 1 := by
  decide +kernel

private theorem weight_8_1_2 :
    Full.weight (weights 8) 1 2 = Full.computedWeight 8 (denominator 8) 1 2 := by
  decide +kernel

private theorem weight_8_1_3 :
    Full.weight (weights 8) 1 3 = Full.computedWeight 8 (denominator 8) 1 3 := by
  decide +kernel

private theorem weight_8_1_4 :
    Full.weight (weights 8) 1 4 = Full.computedWeight 8 (denominator 8) 1 4 := by
  decide +kernel

private theorem weight_8_2_0 :
    Full.weight (weights 8) 2 0 = Full.computedWeight 8 (denominator 8) 2 0 := by
  decide +kernel

private theorem weight_8_2_1 :
    Full.weight (weights 8) 2 1 = Full.computedWeight 8 (denominator 8) 2 1 := by
  decide +kernel

private theorem weight_8_2_2 :
    Full.weight (weights 8) 2 2 = Full.computedWeight 8 (denominator 8) 2 2 := by
  decide +kernel

private theorem weight_8_2_3 :
    Full.weight (weights 8) 2 3 = Full.computedWeight 8 (denominator 8) 2 3 := by
  decide +kernel

private theorem weight_8_2_4 :
    Full.weight (weights 8) 2 4 = Full.computedWeight 8 (denominator 8) 2 4 := by
  decide +kernel

private theorem weight_8_3_0 :
    Full.weight (weights 8) 3 0 = Full.computedWeight 8 (denominator 8) 3 0 := by
  decide +kernel

private theorem weight_8_3_1 :
    Full.weight (weights 8) 3 1 = Full.computedWeight 8 (denominator 8) 3 1 := by
  decide +kernel

private theorem weight_8_3_2 :
    Full.weight (weights 8) 3 2 = Full.computedWeight 8 (denominator 8) 3 2 := by
  decide +kernel

private theorem weight_8_3_3 :
    Full.weight (weights 8) 3 3 = Full.computedWeight 8 (denominator 8) 3 3 := by
  decide +kernel

private theorem weight_8_3_4 :
    Full.weight (weights 8) 3 4 = Full.computedWeight 8 (denominator 8) 3 4 := by
  decide +kernel

private theorem weight_8_4_0 :
    Full.weight (weights 8) 4 0 = Full.computedWeight 8 (denominator 8) 4 0 := by
  decide +kernel

private theorem weight_8_4_1 :
    Full.weight (weights 8) 4 1 = Full.computedWeight 8 (denominator 8) 4 1 := by
  decide +kernel

private theorem weight_8_4_2 :
    Full.weight (weights 8) 4 2 = Full.computedWeight 8 (denominator 8) 4 2 := by
  decide +kernel

private theorem weight_8_4_3 :
    Full.weight (weights 8) 4 3 = Full.computedWeight 8 (denominator 8) 4 3 := by
  decide +kernel

private theorem weight_8_4_4 :
    Full.weight (weights 8) 4 4 = Full.computedWeight 8 (denominator 8) 4 4 := by
  decide +kernel

theorem representation_8 : Full.checkRepresentation 8 (denominator 8) (weights 8) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, denominators_8, ?_⟩
  intro i hi j hj
  have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
  have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
  interval_cases i <;> interval_cases j
  · exact weight_8_0_0
  · exact weight_8_0_1
  · exact weight_8_0_2
  · exact weight_8_0_3
  · exact weight_8_0_4
  · exact weight_8_1_0
  · exact weight_8_1_1
  · exact weight_8_1_2
  · exact weight_8_1_3
  · exact weight_8_1_4
  · exact weight_8_2_0
  · exact weight_8_2_1
  · exact weight_8_2_2
  · exact weight_8_2_3
  · exact weight_8_2_4
  · exact weight_8_3_0
  · exact weight_8_3_1
  · exact weight_8_3_2
  · exact weight_8_3_3
  · exact weight_8_3_4
  · exact weight_8_4_0
  · exact weight_8_4_1
  · exact weight_8_4_2
  · exact weight_8_4_3
  · exact weight_8_4_4

#print axioms representation_8
end MO121687.ThreeData
