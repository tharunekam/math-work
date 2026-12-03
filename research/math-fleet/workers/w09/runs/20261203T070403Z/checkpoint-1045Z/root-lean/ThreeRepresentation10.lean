import ThreeData
import EndpointRepresentation
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open Finset

private theorem denominators_10 :
    ∀ s ∈ range 10, CertifiedChoose.choose 10 (Full.singletons 10 s) *
      (denominator 10 / CertifiedChoose.choose 10 (Full.singletons 10 s)) = denominator 10 := by
  decide +kernel

private theorem weight_10_0_0 :
    Full.weight (weights 10) 0 0 = Full.computedWeight 10 (denominator 10) 0 0 := by
  decide +kernel

private theorem weight_10_0_1 :
    Full.weight (weights 10) 0 1 = Full.computedWeight 10 (denominator 10) 0 1 := by
  decide +kernel

private theorem weight_10_0_2 :
    Full.weight (weights 10) 0 2 = Full.computedWeight 10 (denominator 10) 0 2 := by
  decide +kernel

private theorem weight_10_0_3 :
    Full.weight (weights 10) 0 3 = Full.computedWeight 10 (denominator 10) 0 3 := by
  decide +kernel

private theorem weight_10_0_4 :
    Full.weight (weights 10) 0 4 = Full.computedWeight 10 (denominator 10) 0 4 := by
  decide +kernel

private theorem weight_10_1_0 :
    Full.weight (weights 10) 1 0 = Full.computedWeight 10 (denominator 10) 1 0 := by
  decide +kernel

private theorem weight_10_1_1 :
    Full.weight (weights 10) 1 1 = Full.computedWeight 10 (denominator 10) 1 1 := by
  decide +kernel

private theorem weight_10_1_2 :
    Full.weight (weights 10) 1 2 = Full.computedWeight 10 (denominator 10) 1 2 := by
  decide +kernel

private theorem weight_10_1_3 :
    Full.weight (weights 10) 1 3 = Full.computedWeight 10 (denominator 10) 1 3 := by
  decide +kernel

private theorem weight_10_1_4 :
    Full.weight (weights 10) 1 4 = Full.computedWeight 10 (denominator 10) 1 4 := by
  decide +kernel

private theorem weight_10_2_0 :
    Full.weight (weights 10) 2 0 = Full.computedWeight 10 (denominator 10) 2 0 := by
  decide +kernel

private theorem weight_10_2_1 :
    Full.weight (weights 10) 2 1 = Full.computedWeight 10 (denominator 10) 2 1 := by
  decide +kernel

private theorem weight_10_2_2 :
    Full.weight (weights 10) 2 2 = Full.computedWeight 10 (denominator 10) 2 2 := by
  decide +kernel

private theorem weight_10_2_3 :
    Full.weight (weights 10) 2 3 = Full.computedWeight 10 (denominator 10) 2 3 := by
  decide +kernel

private theorem weight_10_2_4 :
    Full.weight (weights 10) 2 4 = Full.computedWeight 10 (denominator 10) 2 4 := by
  decide +kernel

private theorem weight_10_3_0 :
    Full.weight (weights 10) 3 0 = Full.computedWeight 10 (denominator 10) 3 0 := by
  decide +kernel

private theorem weight_10_3_1 :
    Full.weight (weights 10) 3 1 = Full.computedWeight 10 (denominator 10) 3 1 := by
  decide +kernel

private theorem weight_10_3_2 :
    Full.weight (weights 10) 3 2 = Full.computedWeight 10 (denominator 10) 3 2 := by
  decide +kernel

private theorem weight_10_3_3 :
    Full.weight (weights 10) 3 3 = Full.computedWeight 10 (denominator 10) 3 3 := by
  decide +kernel

private theorem weight_10_3_4 :
    Full.weight (weights 10) 3 4 = Full.computedWeight 10 (denominator 10) 3 4 := by
  decide +kernel

private theorem weight_10_4_0 :
    Full.weight (weights 10) 4 0 = Full.computedWeight 10 (denominator 10) 4 0 := by
  decide +kernel

private theorem weight_10_4_1 :
    Full.weight (weights 10) 4 1 = Full.computedWeight 10 (denominator 10) 4 1 := by
  decide +kernel

private theorem weight_10_4_2 :
    Full.weight (weights 10) 4 2 = Full.computedWeight 10 (denominator 10) 4 2 := by
  decide +kernel

private theorem weight_10_4_3 :
    Full.weight (weights 10) 4 3 = Full.computedWeight 10 (denominator 10) 4 3 := by
  decide +kernel

private theorem weight_10_4_4 :
    Full.weight (weights 10) 4 4 = Full.computedWeight 10 (denominator 10) 4 4 := by
  decide +kernel

theorem representation_10 : Full.checkRepresentation 10 (denominator 10) (weights 10) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, denominators_10, ?_⟩
  intro i hi j hj
  have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
  have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
  interval_cases i <;> interval_cases j
  · exact weight_10_0_0
  · exact weight_10_0_1
  · exact weight_10_0_2
  · exact weight_10_0_3
  · exact weight_10_0_4
  · exact weight_10_1_0
  · exact weight_10_1_1
  · exact weight_10_1_2
  · exact weight_10_1_3
  · exact weight_10_1_4
  · exact weight_10_2_0
  · exact weight_10_2_1
  · exact weight_10_2_2
  · exact weight_10_2_3
  · exact weight_10_2_4
  · exact weight_10_3_0
  · exact weight_10_3_1
  · exact weight_10_3_2
  · exact weight_10_3_3
  · exact weight_10_3_4
  · exact weight_10_4_0
  · exact weight_10_4_1
  · exact weight_10_4_2
  · exact weight_10_4_3
  · exact weight_10_4_4

#print axioms representation_10
end MO121687.ThreeData
