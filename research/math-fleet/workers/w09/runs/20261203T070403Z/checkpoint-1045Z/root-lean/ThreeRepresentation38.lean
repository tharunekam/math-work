import ThreeData
import EndpointRepresentation
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open Finset

private theorem denominators_38 :
    ∀ s ∈ range 38, CertifiedChoose.choose 38 (Full.singletons 38 s) *
      (denominator 38 / CertifiedChoose.choose 38 (Full.singletons 38 s)) = denominator 38 := by
  decide +kernel

private theorem weight_38_0_0 :
    Full.weight (weights 38) 0 0 = Full.computedWeight 38 (denominator 38) 0 0 := by
  decide +kernel

private theorem weight_38_0_1 :
    Full.weight (weights 38) 0 1 = Full.computedWeight 38 (denominator 38) 0 1 := by
  decide +kernel

private theorem weight_38_0_2 :
    Full.weight (weights 38) 0 2 = Full.computedWeight 38 (denominator 38) 0 2 := by
  decide +kernel

private theorem weight_38_0_3 :
    Full.weight (weights 38) 0 3 = Full.computedWeight 38 (denominator 38) 0 3 := by
  decide +kernel

private theorem weight_38_0_4 :
    Full.weight (weights 38) 0 4 = Full.computedWeight 38 (denominator 38) 0 4 := by
  decide +kernel

private theorem weight_38_1_0 :
    Full.weight (weights 38) 1 0 = Full.computedWeight 38 (denominator 38) 1 0 := by
  decide +kernel

private theorem weight_38_1_1 :
    Full.weight (weights 38) 1 1 = Full.computedWeight 38 (denominator 38) 1 1 := by
  decide +kernel

private theorem weight_38_1_2 :
    Full.weight (weights 38) 1 2 = Full.computedWeight 38 (denominator 38) 1 2 := by
  decide +kernel

private theorem weight_38_1_3 :
    Full.weight (weights 38) 1 3 = Full.computedWeight 38 (denominator 38) 1 3 := by
  decide +kernel

private theorem weight_38_1_4 :
    Full.weight (weights 38) 1 4 = Full.computedWeight 38 (denominator 38) 1 4 := by
  decide +kernel

private theorem weight_38_2_0 :
    Full.weight (weights 38) 2 0 = Full.computedWeight 38 (denominator 38) 2 0 := by
  decide +kernel

private theorem weight_38_2_1 :
    Full.weight (weights 38) 2 1 = Full.computedWeight 38 (denominator 38) 2 1 := by
  decide +kernel

private theorem weight_38_2_2 :
    Full.weight (weights 38) 2 2 = Full.computedWeight 38 (denominator 38) 2 2 := by
  decide +kernel

private theorem weight_38_2_3 :
    Full.weight (weights 38) 2 3 = Full.computedWeight 38 (denominator 38) 2 3 := by
  decide +kernel

private theorem weight_38_2_4 :
    Full.weight (weights 38) 2 4 = Full.computedWeight 38 (denominator 38) 2 4 := by
  decide +kernel

private theorem weight_38_3_0 :
    Full.weight (weights 38) 3 0 = Full.computedWeight 38 (denominator 38) 3 0 := by
  decide +kernel

private theorem weight_38_3_1 :
    Full.weight (weights 38) 3 1 = Full.computedWeight 38 (denominator 38) 3 1 := by
  decide +kernel

private theorem weight_38_3_2 :
    Full.weight (weights 38) 3 2 = Full.computedWeight 38 (denominator 38) 3 2 := by
  decide +kernel

private theorem weight_38_3_3 :
    Full.weight (weights 38) 3 3 = Full.computedWeight 38 (denominator 38) 3 3 := by
  decide +kernel

private theorem weight_38_3_4 :
    Full.weight (weights 38) 3 4 = Full.computedWeight 38 (denominator 38) 3 4 := by
  decide +kernel

private theorem weight_38_4_0 :
    Full.weight (weights 38) 4 0 = Full.computedWeight 38 (denominator 38) 4 0 := by
  decide +kernel

private theorem weight_38_4_1 :
    Full.weight (weights 38) 4 1 = Full.computedWeight 38 (denominator 38) 4 1 := by
  decide +kernel

private theorem weight_38_4_2 :
    Full.weight (weights 38) 4 2 = Full.computedWeight 38 (denominator 38) 4 2 := by
  decide +kernel

private theorem weight_38_4_3 :
    Full.weight (weights 38) 4 3 = Full.computedWeight 38 (denominator 38) 4 3 := by
  decide +kernel

private theorem weight_38_4_4 :
    Full.weight (weights 38) 4 4 = Full.computedWeight 38 (denominator 38) 4 4 := by
  decide +kernel

theorem representation_38 : Full.checkRepresentation 38 (denominator 38) (weights 38) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, denominators_38, ?_⟩
  intro i hi j hj
  have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
  have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
  interval_cases i <;> interval_cases j
  · exact weight_38_0_0
  · exact weight_38_0_1
  · exact weight_38_0_2
  · exact weight_38_0_3
  · exact weight_38_0_4
  · exact weight_38_1_0
  · exact weight_38_1_1
  · exact weight_38_1_2
  · exact weight_38_1_3
  · exact weight_38_1_4
  · exact weight_38_2_0
  · exact weight_38_2_1
  · exact weight_38_2_2
  · exact weight_38_2_3
  · exact weight_38_2_4
  · exact weight_38_3_0
  · exact weight_38_3_1
  · exact weight_38_3_2
  · exact weight_38_3_3
  · exact weight_38_3_4
  · exact weight_38_4_0
  · exact weight_38_4_1
  · exact weight_38_4_2
  · exact weight_38_4_3
  · exact weight_38_4_4

#print axioms representation_38
end MO121687.ThreeData
