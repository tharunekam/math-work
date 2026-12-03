import ThreeData
import EndpointRepresentation
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open Finset

private theorem denominators_33 :
    ∀ s ∈ range 33, CertifiedChoose.choose 33 (Full.singletons 33 s) *
      (denominator 33 / CertifiedChoose.choose 33 (Full.singletons 33 s)) = denominator 33 := by
  decide +kernel

private theorem weight_33_0_0 :
    Full.weight (weights 33) 0 0 = Full.computedWeight 33 (denominator 33) 0 0 := by
  decide +kernel

private theorem weight_33_0_1 :
    Full.weight (weights 33) 0 1 = Full.computedWeight 33 (denominator 33) 0 1 := by
  decide +kernel

private theorem weight_33_0_2 :
    Full.weight (weights 33) 0 2 = Full.computedWeight 33 (denominator 33) 0 2 := by
  decide +kernel

private theorem weight_33_0_3 :
    Full.weight (weights 33) 0 3 = Full.computedWeight 33 (denominator 33) 0 3 := by
  decide +kernel

private theorem weight_33_0_4 :
    Full.weight (weights 33) 0 4 = Full.computedWeight 33 (denominator 33) 0 4 := by
  decide +kernel

private theorem weight_33_1_0 :
    Full.weight (weights 33) 1 0 = Full.computedWeight 33 (denominator 33) 1 0 := by
  decide +kernel

private theorem weight_33_1_1 :
    Full.weight (weights 33) 1 1 = Full.computedWeight 33 (denominator 33) 1 1 := by
  decide +kernel

private theorem weight_33_1_2 :
    Full.weight (weights 33) 1 2 = Full.computedWeight 33 (denominator 33) 1 2 := by
  decide +kernel

private theorem weight_33_1_3 :
    Full.weight (weights 33) 1 3 = Full.computedWeight 33 (denominator 33) 1 3 := by
  decide +kernel

private theorem weight_33_1_4 :
    Full.weight (weights 33) 1 4 = Full.computedWeight 33 (denominator 33) 1 4 := by
  decide +kernel

private theorem weight_33_2_0 :
    Full.weight (weights 33) 2 0 = Full.computedWeight 33 (denominator 33) 2 0 := by
  decide +kernel

private theorem weight_33_2_1 :
    Full.weight (weights 33) 2 1 = Full.computedWeight 33 (denominator 33) 2 1 := by
  decide +kernel

private theorem weight_33_2_2 :
    Full.weight (weights 33) 2 2 = Full.computedWeight 33 (denominator 33) 2 2 := by
  decide +kernel

private theorem weight_33_2_3 :
    Full.weight (weights 33) 2 3 = Full.computedWeight 33 (denominator 33) 2 3 := by
  decide +kernel

private theorem weight_33_2_4 :
    Full.weight (weights 33) 2 4 = Full.computedWeight 33 (denominator 33) 2 4 := by
  decide +kernel

private theorem weight_33_3_0 :
    Full.weight (weights 33) 3 0 = Full.computedWeight 33 (denominator 33) 3 0 := by
  decide +kernel

private theorem weight_33_3_1 :
    Full.weight (weights 33) 3 1 = Full.computedWeight 33 (denominator 33) 3 1 := by
  decide +kernel

private theorem weight_33_3_2 :
    Full.weight (weights 33) 3 2 = Full.computedWeight 33 (denominator 33) 3 2 := by
  decide +kernel

private theorem weight_33_3_3 :
    Full.weight (weights 33) 3 3 = Full.computedWeight 33 (denominator 33) 3 3 := by
  decide +kernel

private theorem weight_33_3_4 :
    Full.weight (weights 33) 3 4 = Full.computedWeight 33 (denominator 33) 3 4 := by
  decide +kernel

private theorem weight_33_4_0 :
    Full.weight (weights 33) 4 0 = Full.computedWeight 33 (denominator 33) 4 0 := by
  decide +kernel

private theorem weight_33_4_1 :
    Full.weight (weights 33) 4 1 = Full.computedWeight 33 (denominator 33) 4 1 := by
  decide +kernel

private theorem weight_33_4_2 :
    Full.weight (weights 33) 4 2 = Full.computedWeight 33 (denominator 33) 4 2 := by
  decide +kernel

private theorem weight_33_4_3 :
    Full.weight (weights 33) 4 3 = Full.computedWeight 33 (denominator 33) 4 3 := by
  decide +kernel

private theorem weight_33_4_4 :
    Full.weight (weights 33) 4 4 = Full.computedWeight 33 (denominator 33) 4 4 := by
  decide +kernel

theorem representation_33 : Full.checkRepresentation 33 (denominator 33) (weights 33) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, denominators_33, ?_⟩
  intro i hi j hj
  have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
  have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
  interval_cases i <;> interval_cases j
  · exact weight_33_0_0
  · exact weight_33_0_1
  · exact weight_33_0_2
  · exact weight_33_0_3
  · exact weight_33_0_4
  · exact weight_33_1_0
  · exact weight_33_1_1
  · exact weight_33_1_2
  · exact weight_33_1_3
  · exact weight_33_1_4
  · exact weight_33_2_0
  · exact weight_33_2_1
  · exact weight_33_2_2
  · exact weight_33_2_3
  · exact weight_33_2_4
  · exact weight_33_3_0
  · exact weight_33_3_1
  · exact weight_33_3_2
  · exact weight_33_3_3
  · exact weight_33_3_4
  · exact weight_33_4_0
  · exact weight_33_4_1
  · exact weight_33_4_2
  · exact weight_33_4_3
  · exact weight_33_4_4

#print axioms representation_33
end MO121687.ThreeData
