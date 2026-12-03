import ThreeData
import EndpointRepresentation
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open Finset

private theorem denominators_35 :
    ∀ s ∈ range 35, CertifiedChoose.choose 35 (Full.singletons 35 s) *
      (denominator 35 / CertifiedChoose.choose 35 (Full.singletons 35 s)) = denominator 35 := by
  decide +kernel

private theorem weight_35_0_0 :
    Full.weight (weights 35) 0 0 = Full.computedWeight 35 (denominator 35) 0 0 := by
  decide +kernel

private theorem weight_35_0_1 :
    Full.weight (weights 35) 0 1 = Full.computedWeight 35 (denominator 35) 0 1 := by
  decide +kernel

private theorem weight_35_0_2 :
    Full.weight (weights 35) 0 2 = Full.computedWeight 35 (denominator 35) 0 2 := by
  decide +kernel

private theorem weight_35_0_3 :
    Full.weight (weights 35) 0 3 = Full.computedWeight 35 (denominator 35) 0 3 := by
  decide +kernel

private theorem weight_35_0_4 :
    Full.weight (weights 35) 0 4 = Full.computedWeight 35 (denominator 35) 0 4 := by
  decide +kernel

private theorem weight_35_1_0 :
    Full.weight (weights 35) 1 0 = Full.computedWeight 35 (denominator 35) 1 0 := by
  decide +kernel

private theorem weight_35_1_1 :
    Full.weight (weights 35) 1 1 = Full.computedWeight 35 (denominator 35) 1 1 := by
  decide +kernel

private theorem weight_35_1_2 :
    Full.weight (weights 35) 1 2 = Full.computedWeight 35 (denominator 35) 1 2 := by
  decide +kernel

private theorem weight_35_1_3 :
    Full.weight (weights 35) 1 3 = Full.computedWeight 35 (denominator 35) 1 3 := by
  decide +kernel

private theorem weight_35_1_4 :
    Full.weight (weights 35) 1 4 = Full.computedWeight 35 (denominator 35) 1 4 := by
  decide +kernel

private theorem weight_35_2_0 :
    Full.weight (weights 35) 2 0 = Full.computedWeight 35 (denominator 35) 2 0 := by
  decide +kernel

private theorem weight_35_2_1 :
    Full.weight (weights 35) 2 1 = Full.computedWeight 35 (denominator 35) 2 1 := by
  decide +kernel

private theorem weight_35_2_2 :
    Full.weight (weights 35) 2 2 = Full.computedWeight 35 (denominator 35) 2 2 := by
  decide +kernel

private theorem weight_35_2_3 :
    Full.weight (weights 35) 2 3 = Full.computedWeight 35 (denominator 35) 2 3 := by
  decide +kernel

private theorem weight_35_2_4 :
    Full.weight (weights 35) 2 4 = Full.computedWeight 35 (denominator 35) 2 4 := by
  decide +kernel

private theorem weight_35_3_0 :
    Full.weight (weights 35) 3 0 = Full.computedWeight 35 (denominator 35) 3 0 := by
  decide +kernel

private theorem weight_35_3_1 :
    Full.weight (weights 35) 3 1 = Full.computedWeight 35 (denominator 35) 3 1 := by
  decide +kernel

private theorem weight_35_3_2 :
    Full.weight (weights 35) 3 2 = Full.computedWeight 35 (denominator 35) 3 2 := by
  decide +kernel

private theorem weight_35_3_3 :
    Full.weight (weights 35) 3 3 = Full.computedWeight 35 (denominator 35) 3 3 := by
  decide +kernel

private theorem weight_35_3_4 :
    Full.weight (weights 35) 3 4 = Full.computedWeight 35 (denominator 35) 3 4 := by
  decide +kernel

private theorem weight_35_4_0 :
    Full.weight (weights 35) 4 0 = Full.computedWeight 35 (denominator 35) 4 0 := by
  decide +kernel

private theorem weight_35_4_1 :
    Full.weight (weights 35) 4 1 = Full.computedWeight 35 (denominator 35) 4 1 := by
  decide +kernel

private theorem weight_35_4_2 :
    Full.weight (weights 35) 4 2 = Full.computedWeight 35 (denominator 35) 4 2 := by
  decide +kernel

private theorem weight_35_4_3 :
    Full.weight (weights 35) 4 3 = Full.computedWeight 35 (denominator 35) 4 3 := by
  decide +kernel

private theorem weight_35_4_4 :
    Full.weight (weights 35) 4 4 = Full.computedWeight 35 (denominator 35) 4 4 := by
  decide +kernel

theorem representation_35 : Full.checkRepresentation 35 (denominator 35) (weights 35) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, denominators_35, ?_⟩
  intro i hi j hj
  have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
  have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
  interval_cases i <;> interval_cases j
  · exact weight_35_0_0
  · exact weight_35_0_1
  · exact weight_35_0_2
  · exact weight_35_0_3
  · exact weight_35_0_4
  · exact weight_35_1_0
  · exact weight_35_1_1
  · exact weight_35_1_2
  · exact weight_35_1_3
  · exact weight_35_1_4
  · exact weight_35_2_0
  · exact weight_35_2_1
  · exact weight_35_2_2
  · exact weight_35_2_3
  · exact weight_35_2_4
  · exact weight_35_3_0
  · exact weight_35_3_1
  · exact weight_35_3_2
  · exact weight_35_3_3
  · exact weight_35_3_4
  · exact weight_35_4_0
  · exact weight_35_4_1
  · exact weight_35_4_2
  · exact weight_35_4_3
  · exact weight_35_4_4

#print axioms representation_35
end MO121687.ThreeData
