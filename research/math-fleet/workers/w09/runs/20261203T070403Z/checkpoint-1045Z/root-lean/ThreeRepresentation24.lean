import ThreeData
import EndpointRepresentation
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open Finset

private theorem denominators_24 :
    ∀ s ∈ range 24, CertifiedChoose.choose 24 (Full.singletons 24 s) *
      (denominator 24 / CertifiedChoose.choose 24 (Full.singletons 24 s)) = denominator 24 := by
  decide +kernel

private theorem weight_24_0_0 :
    Full.weight (weights 24) 0 0 = Full.computedWeight 24 (denominator 24) 0 0 := by
  decide +kernel

private theorem weight_24_0_1 :
    Full.weight (weights 24) 0 1 = Full.computedWeight 24 (denominator 24) 0 1 := by
  decide +kernel

private theorem weight_24_0_2 :
    Full.weight (weights 24) 0 2 = Full.computedWeight 24 (denominator 24) 0 2 := by
  decide +kernel

private theorem weight_24_0_3 :
    Full.weight (weights 24) 0 3 = Full.computedWeight 24 (denominator 24) 0 3 := by
  decide +kernel

private theorem weight_24_0_4 :
    Full.weight (weights 24) 0 4 = Full.computedWeight 24 (denominator 24) 0 4 := by
  decide +kernel

private theorem weight_24_1_0 :
    Full.weight (weights 24) 1 0 = Full.computedWeight 24 (denominator 24) 1 0 := by
  decide +kernel

private theorem weight_24_1_1 :
    Full.weight (weights 24) 1 1 = Full.computedWeight 24 (denominator 24) 1 1 := by
  decide +kernel

private theorem weight_24_1_2 :
    Full.weight (weights 24) 1 2 = Full.computedWeight 24 (denominator 24) 1 2 := by
  decide +kernel

private theorem weight_24_1_3 :
    Full.weight (weights 24) 1 3 = Full.computedWeight 24 (denominator 24) 1 3 := by
  decide +kernel

private theorem weight_24_1_4 :
    Full.weight (weights 24) 1 4 = Full.computedWeight 24 (denominator 24) 1 4 := by
  decide +kernel

private theorem weight_24_2_0 :
    Full.weight (weights 24) 2 0 = Full.computedWeight 24 (denominator 24) 2 0 := by
  decide +kernel

private theorem weight_24_2_1 :
    Full.weight (weights 24) 2 1 = Full.computedWeight 24 (denominator 24) 2 1 := by
  decide +kernel

private theorem weight_24_2_2 :
    Full.weight (weights 24) 2 2 = Full.computedWeight 24 (denominator 24) 2 2 := by
  decide +kernel

private theorem weight_24_2_3 :
    Full.weight (weights 24) 2 3 = Full.computedWeight 24 (denominator 24) 2 3 := by
  decide +kernel

private theorem weight_24_2_4 :
    Full.weight (weights 24) 2 4 = Full.computedWeight 24 (denominator 24) 2 4 := by
  decide +kernel

private theorem weight_24_3_0 :
    Full.weight (weights 24) 3 0 = Full.computedWeight 24 (denominator 24) 3 0 := by
  decide +kernel

private theorem weight_24_3_1 :
    Full.weight (weights 24) 3 1 = Full.computedWeight 24 (denominator 24) 3 1 := by
  decide +kernel

private theorem weight_24_3_2 :
    Full.weight (weights 24) 3 2 = Full.computedWeight 24 (denominator 24) 3 2 := by
  decide +kernel

private theorem weight_24_3_3 :
    Full.weight (weights 24) 3 3 = Full.computedWeight 24 (denominator 24) 3 3 := by
  decide +kernel

private theorem weight_24_3_4 :
    Full.weight (weights 24) 3 4 = Full.computedWeight 24 (denominator 24) 3 4 := by
  decide +kernel

private theorem weight_24_4_0 :
    Full.weight (weights 24) 4 0 = Full.computedWeight 24 (denominator 24) 4 0 := by
  decide +kernel

private theorem weight_24_4_1 :
    Full.weight (weights 24) 4 1 = Full.computedWeight 24 (denominator 24) 4 1 := by
  decide +kernel

private theorem weight_24_4_2 :
    Full.weight (weights 24) 4 2 = Full.computedWeight 24 (denominator 24) 4 2 := by
  decide +kernel

private theorem weight_24_4_3 :
    Full.weight (weights 24) 4 3 = Full.computedWeight 24 (denominator 24) 4 3 := by
  decide +kernel

private theorem weight_24_4_4 :
    Full.weight (weights 24) 4 4 = Full.computedWeight 24 (denominator 24) 4 4 := by
  decide +kernel

theorem representation_24 : Full.checkRepresentation 24 (denominator 24) (weights 24) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, denominators_24, ?_⟩
  intro i hi j hj
  have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
  have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
  interval_cases i <;> interval_cases j
  · exact weight_24_0_0
  · exact weight_24_0_1
  · exact weight_24_0_2
  · exact weight_24_0_3
  · exact weight_24_0_4
  · exact weight_24_1_0
  · exact weight_24_1_1
  · exact weight_24_1_2
  · exact weight_24_1_3
  · exact weight_24_1_4
  · exact weight_24_2_0
  · exact weight_24_2_1
  · exact weight_24_2_2
  · exact weight_24_2_3
  · exact weight_24_2_4
  · exact weight_24_3_0
  · exact weight_24_3_1
  · exact weight_24_3_2
  · exact weight_24_3_3
  · exact weight_24_3_4
  · exact weight_24_4_0
  · exact weight_24_4_1
  · exact weight_24_4_2
  · exact weight_24_4_3
  · exact weight_24_4_4

#print axioms representation_24
end MO121687.ThreeData
