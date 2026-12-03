import ThreeData
import EndpointRepresentation
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open Finset

private theorem denominators_34 :
    ∀ s ∈ range 34, CertifiedChoose.choose 34 (Full.singletons 34 s) *
      (denominator 34 / CertifiedChoose.choose 34 (Full.singletons 34 s)) = denominator 34 := by
  decide +kernel

private theorem weight_34_0_0 :
    Full.weight (weights 34) 0 0 = Full.computedWeight 34 (denominator 34) 0 0 := by
  decide +kernel

private theorem weight_34_0_1 :
    Full.weight (weights 34) 0 1 = Full.computedWeight 34 (denominator 34) 0 1 := by
  decide +kernel

private theorem weight_34_0_2 :
    Full.weight (weights 34) 0 2 = Full.computedWeight 34 (denominator 34) 0 2 := by
  decide +kernel

private theorem weight_34_0_3 :
    Full.weight (weights 34) 0 3 = Full.computedWeight 34 (denominator 34) 0 3 := by
  decide +kernel

private theorem weight_34_0_4 :
    Full.weight (weights 34) 0 4 = Full.computedWeight 34 (denominator 34) 0 4 := by
  decide +kernel

private theorem weight_34_1_0 :
    Full.weight (weights 34) 1 0 = Full.computedWeight 34 (denominator 34) 1 0 := by
  decide +kernel

private theorem weight_34_1_1 :
    Full.weight (weights 34) 1 1 = Full.computedWeight 34 (denominator 34) 1 1 := by
  decide +kernel

private theorem weight_34_1_2 :
    Full.weight (weights 34) 1 2 = Full.computedWeight 34 (denominator 34) 1 2 := by
  decide +kernel

private theorem weight_34_1_3 :
    Full.weight (weights 34) 1 3 = Full.computedWeight 34 (denominator 34) 1 3 := by
  decide +kernel

private theorem weight_34_1_4 :
    Full.weight (weights 34) 1 4 = Full.computedWeight 34 (denominator 34) 1 4 := by
  decide +kernel

private theorem weight_34_2_0 :
    Full.weight (weights 34) 2 0 = Full.computedWeight 34 (denominator 34) 2 0 := by
  decide +kernel

private theorem weight_34_2_1 :
    Full.weight (weights 34) 2 1 = Full.computedWeight 34 (denominator 34) 2 1 := by
  decide +kernel

private theorem weight_34_2_2 :
    Full.weight (weights 34) 2 2 = Full.computedWeight 34 (denominator 34) 2 2 := by
  decide +kernel

private theorem weight_34_2_3 :
    Full.weight (weights 34) 2 3 = Full.computedWeight 34 (denominator 34) 2 3 := by
  decide +kernel

private theorem weight_34_2_4 :
    Full.weight (weights 34) 2 4 = Full.computedWeight 34 (denominator 34) 2 4 := by
  decide +kernel

private theorem weight_34_3_0 :
    Full.weight (weights 34) 3 0 = Full.computedWeight 34 (denominator 34) 3 0 := by
  decide +kernel

private theorem weight_34_3_1 :
    Full.weight (weights 34) 3 1 = Full.computedWeight 34 (denominator 34) 3 1 := by
  decide +kernel

private theorem weight_34_3_2 :
    Full.weight (weights 34) 3 2 = Full.computedWeight 34 (denominator 34) 3 2 := by
  decide +kernel

private theorem weight_34_3_3 :
    Full.weight (weights 34) 3 3 = Full.computedWeight 34 (denominator 34) 3 3 := by
  decide +kernel

private theorem weight_34_3_4 :
    Full.weight (weights 34) 3 4 = Full.computedWeight 34 (denominator 34) 3 4 := by
  decide +kernel

private theorem weight_34_4_0 :
    Full.weight (weights 34) 4 0 = Full.computedWeight 34 (denominator 34) 4 0 := by
  decide +kernel

private theorem weight_34_4_1 :
    Full.weight (weights 34) 4 1 = Full.computedWeight 34 (denominator 34) 4 1 := by
  decide +kernel

private theorem weight_34_4_2 :
    Full.weight (weights 34) 4 2 = Full.computedWeight 34 (denominator 34) 4 2 := by
  decide +kernel

private theorem weight_34_4_3 :
    Full.weight (weights 34) 4 3 = Full.computedWeight 34 (denominator 34) 4 3 := by
  decide +kernel

private theorem weight_34_4_4 :
    Full.weight (weights 34) 4 4 = Full.computedWeight 34 (denominator 34) 4 4 := by
  decide +kernel

theorem representation_34 : Full.checkRepresentation 34 (denominator 34) (weights 34) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, denominators_34, ?_⟩
  intro i hi j hj
  have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
  have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
  interval_cases i <;> interval_cases j
  · exact weight_34_0_0
  · exact weight_34_0_1
  · exact weight_34_0_2
  · exact weight_34_0_3
  · exact weight_34_0_4
  · exact weight_34_1_0
  · exact weight_34_1_1
  · exact weight_34_1_2
  · exact weight_34_1_3
  · exact weight_34_1_4
  · exact weight_34_2_0
  · exact weight_34_2_1
  · exact weight_34_2_2
  · exact weight_34_2_3
  · exact weight_34_2_4
  · exact weight_34_3_0
  · exact weight_34_3_1
  · exact weight_34_3_2
  · exact weight_34_3_3
  · exact weight_34_3_4
  · exact weight_34_4_0
  · exact weight_34_4_1
  · exact weight_34_4_2
  · exact weight_34_4_3
  · exact weight_34_4_4

#print axioms representation_34
end MO121687.ThreeData
