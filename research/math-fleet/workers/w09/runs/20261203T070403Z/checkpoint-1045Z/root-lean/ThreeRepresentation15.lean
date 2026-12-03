import ThreeData
import EndpointRepresentation
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open Finset

private theorem denominators_15 :
    ∀ s ∈ range 15, CertifiedChoose.choose 15 (Full.singletons 15 s) *
      (denominator 15 / CertifiedChoose.choose 15 (Full.singletons 15 s)) = denominator 15 := by
  decide +kernel

private theorem weight_15_0_0 :
    Full.weight (weights 15) 0 0 = Full.computedWeight 15 (denominator 15) 0 0 := by
  decide +kernel

private theorem weight_15_0_1 :
    Full.weight (weights 15) 0 1 = Full.computedWeight 15 (denominator 15) 0 1 := by
  decide +kernel

private theorem weight_15_0_2 :
    Full.weight (weights 15) 0 2 = Full.computedWeight 15 (denominator 15) 0 2 := by
  decide +kernel

private theorem weight_15_0_3 :
    Full.weight (weights 15) 0 3 = Full.computedWeight 15 (denominator 15) 0 3 := by
  decide +kernel

private theorem weight_15_0_4 :
    Full.weight (weights 15) 0 4 = Full.computedWeight 15 (denominator 15) 0 4 := by
  decide +kernel

private theorem weight_15_1_0 :
    Full.weight (weights 15) 1 0 = Full.computedWeight 15 (denominator 15) 1 0 := by
  decide +kernel

private theorem weight_15_1_1 :
    Full.weight (weights 15) 1 1 = Full.computedWeight 15 (denominator 15) 1 1 := by
  decide +kernel

private theorem weight_15_1_2 :
    Full.weight (weights 15) 1 2 = Full.computedWeight 15 (denominator 15) 1 2 := by
  decide +kernel

private theorem weight_15_1_3 :
    Full.weight (weights 15) 1 3 = Full.computedWeight 15 (denominator 15) 1 3 := by
  decide +kernel

private theorem weight_15_1_4 :
    Full.weight (weights 15) 1 4 = Full.computedWeight 15 (denominator 15) 1 4 := by
  decide +kernel

private theorem weight_15_2_0 :
    Full.weight (weights 15) 2 0 = Full.computedWeight 15 (denominator 15) 2 0 := by
  decide +kernel

private theorem weight_15_2_1 :
    Full.weight (weights 15) 2 1 = Full.computedWeight 15 (denominator 15) 2 1 := by
  decide +kernel

private theorem weight_15_2_2 :
    Full.weight (weights 15) 2 2 = Full.computedWeight 15 (denominator 15) 2 2 := by
  decide +kernel

private theorem weight_15_2_3 :
    Full.weight (weights 15) 2 3 = Full.computedWeight 15 (denominator 15) 2 3 := by
  decide +kernel

private theorem weight_15_2_4 :
    Full.weight (weights 15) 2 4 = Full.computedWeight 15 (denominator 15) 2 4 := by
  decide +kernel

private theorem weight_15_3_0 :
    Full.weight (weights 15) 3 0 = Full.computedWeight 15 (denominator 15) 3 0 := by
  decide +kernel

private theorem weight_15_3_1 :
    Full.weight (weights 15) 3 1 = Full.computedWeight 15 (denominator 15) 3 1 := by
  decide +kernel

private theorem weight_15_3_2 :
    Full.weight (weights 15) 3 2 = Full.computedWeight 15 (denominator 15) 3 2 := by
  decide +kernel

private theorem weight_15_3_3 :
    Full.weight (weights 15) 3 3 = Full.computedWeight 15 (denominator 15) 3 3 := by
  decide +kernel

private theorem weight_15_3_4 :
    Full.weight (weights 15) 3 4 = Full.computedWeight 15 (denominator 15) 3 4 := by
  decide +kernel

private theorem weight_15_4_0 :
    Full.weight (weights 15) 4 0 = Full.computedWeight 15 (denominator 15) 4 0 := by
  decide +kernel

private theorem weight_15_4_1 :
    Full.weight (weights 15) 4 1 = Full.computedWeight 15 (denominator 15) 4 1 := by
  decide +kernel

private theorem weight_15_4_2 :
    Full.weight (weights 15) 4 2 = Full.computedWeight 15 (denominator 15) 4 2 := by
  decide +kernel

private theorem weight_15_4_3 :
    Full.weight (weights 15) 4 3 = Full.computedWeight 15 (denominator 15) 4 3 := by
  decide +kernel

private theorem weight_15_4_4 :
    Full.weight (weights 15) 4 4 = Full.computedWeight 15 (denominator 15) 4 4 := by
  decide +kernel

theorem representation_15 : Full.checkRepresentation 15 (denominator 15) (weights 15) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, denominators_15, ?_⟩
  intro i hi j hj
  have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
  have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
  interval_cases i <;> interval_cases j
  · exact weight_15_0_0
  · exact weight_15_0_1
  · exact weight_15_0_2
  · exact weight_15_0_3
  · exact weight_15_0_4
  · exact weight_15_1_0
  · exact weight_15_1_1
  · exact weight_15_1_2
  · exact weight_15_1_3
  · exact weight_15_1_4
  · exact weight_15_2_0
  · exact weight_15_2_1
  · exact weight_15_2_2
  · exact weight_15_2_3
  · exact weight_15_2_4
  · exact weight_15_3_0
  · exact weight_15_3_1
  · exact weight_15_3_2
  · exact weight_15_3_3
  · exact weight_15_3_4
  · exact weight_15_4_0
  · exact weight_15_4_1
  · exact weight_15_4_2
  · exact weight_15_4_3
  · exact weight_15_4_4

#print axioms representation_15
end MO121687.ThreeData
