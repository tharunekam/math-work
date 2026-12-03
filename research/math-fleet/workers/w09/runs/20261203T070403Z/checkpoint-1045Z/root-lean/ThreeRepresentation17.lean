import ThreeData
import EndpointRepresentation
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open Finset

private theorem denominators_17 :
    ∀ s ∈ range 17, CertifiedChoose.choose 17 (Full.singletons 17 s) *
      (denominator 17 / CertifiedChoose.choose 17 (Full.singletons 17 s)) = denominator 17 := by
  decide +kernel

private theorem weight_17_0_0 :
    Full.weight (weights 17) 0 0 = Full.computedWeight 17 (denominator 17) 0 0 := by
  decide +kernel

private theorem weight_17_0_1 :
    Full.weight (weights 17) 0 1 = Full.computedWeight 17 (denominator 17) 0 1 := by
  decide +kernel

private theorem weight_17_0_2 :
    Full.weight (weights 17) 0 2 = Full.computedWeight 17 (denominator 17) 0 2 := by
  decide +kernel

private theorem weight_17_0_3 :
    Full.weight (weights 17) 0 3 = Full.computedWeight 17 (denominator 17) 0 3 := by
  decide +kernel

private theorem weight_17_0_4 :
    Full.weight (weights 17) 0 4 = Full.computedWeight 17 (denominator 17) 0 4 := by
  decide +kernel

private theorem weight_17_1_0 :
    Full.weight (weights 17) 1 0 = Full.computedWeight 17 (denominator 17) 1 0 := by
  decide +kernel

private theorem weight_17_1_1 :
    Full.weight (weights 17) 1 1 = Full.computedWeight 17 (denominator 17) 1 1 := by
  decide +kernel

private theorem weight_17_1_2 :
    Full.weight (weights 17) 1 2 = Full.computedWeight 17 (denominator 17) 1 2 := by
  decide +kernel

private theorem weight_17_1_3 :
    Full.weight (weights 17) 1 3 = Full.computedWeight 17 (denominator 17) 1 3 := by
  decide +kernel

private theorem weight_17_1_4 :
    Full.weight (weights 17) 1 4 = Full.computedWeight 17 (denominator 17) 1 4 := by
  decide +kernel

private theorem weight_17_2_0 :
    Full.weight (weights 17) 2 0 = Full.computedWeight 17 (denominator 17) 2 0 := by
  decide +kernel

private theorem weight_17_2_1 :
    Full.weight (weights 17) 2 1 = Full.computedWeight 17 (denominator 17) 2 1 := by
  decide +kernel

private theorem weight_17_2_2 :
    Full.weight (weights 17) 2 2 = Full.computedWeight 17 (denominator 17) 2 2 := by
  decide +kernel

private theorem weight_17_2_3 :
    Full.weight (weights 17) 2 3 = Full.computedWeight 17 (denominator 17) 2 3 := by
  decide +kernel

private theorem weight_17_2_4 :
    Full.weight (weights 17) 2 4 = Full.computedWeight 17 (denominator 17) 2 4 := by
  decide +kernel

private theorem weight_17_3_0 :
    Full.weight (weights 17) 3 0 = Full.computedWeight 17 (denominator 17) 3 0 := by
  decide +kernel

private theorem weight_17_3_1 :
    Full.weight (weights 17) 3 1 = Full.computedWeight 17 (denominator 17) 3 1 := by
  decide +kernel

private theorem weight_17_3_2 :
    Full.weight (weights 17) 3 2 = Full.computedWeight 17 (denominator 17) 3 2 := by
  decide +kernel

private theorem weight_17_3_3 :
    Full.weight (weights 17) 3 3 = Full.computedWeight 17 (denominator 17) 3 3 := by
  decide +kernel

private theorem weight_17_3_4 :
    Full.weight (weights 17) 3 4 = Full.computedWeight 17 (denominator 17) 3 4 := by
  decide +kernel

private theorem weight_17_4_0 :
    Full.weight (weights 17) 4 0 = Full.computedWeight 17 (denominator 17) 4 0 := by
  decide +kernel

private theorem weight_17_4_1 :
    Full.weight (weights 17) 4 1 = Full.computedWeight 17 (denominator 17) 4 1 := by
  decide +kernel

private theorem weight_17_4_2 :
    Full.weight (weights 17) 4 2 = Full.computedWeight 17 (denominator 17) 4 2 := by
  decide +kernel

private theorem weight_17_4_3 :
    Full.weight (weights 17) 4 3 = Full.computedWeight 17 (denominator 17) 4 3 := by
  decide +kernel

private theorem weight_17_4_4 :
    Full.weight (weights 17) 4 4 = Full.computedWeight 17 (denominator 17) 4 4 := by
  decide +kernel

theorem representation_17 : Full.checkRepresentation 17 (denominator 17) (weights 17) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, denominators_17, ?_⟩
  intro i hi j hj
  have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
  have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
  interval_cases i <;> interval_cases j
  · exact weight_17_0_0
  · exact weight_17_0_1
  · exact weight_17_0_2
  · exact weight_17_0_3
  · exact weight_17_0_4
  · exact weight_17_1_0
  · exact weight_17_1_1
  · exact weight_17_1_2
  · exact weight_17_1_3
  · exact weight_17_1_4
  · exact weight_17_2_0
  · exact weight_17_2_1
  · exact weight_17_2_2
  · exact weight_17_2_3
  · exact weight_17_2_4
  · exact weight_17_3_0
  · exact weight_17_3_1
  · exact weight_17_3_2
  · exact weight_17_3_3
  · exact weight_17_3_4
  · exact weight_17_4_0
  · exact weight_17_4_1
  · exact weight_17_4_2
  · exact weight_17_4_3
  · exact weight_17_4_4

#print axioms representation_17
end MO121687.ThreeData
