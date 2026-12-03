import ThreeData
import EndpointRepresentation
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open Finset

private theorem denominators_20 :
    ∀ s ∈ range 20, CertifiedChoose.choose 20 (Full.singletons 20 s) *
      (denominator 20 / CertifiedChoose.choose 20 (Full.singletons 20 s)) = denominator 20 := by
  decide +kernel

private theorem weight_20_0_0 :
    Full.weight (weights 20) 0 0 = Full.computedWeight 20 (denominator 20) 0 0 := by
  decide +kernel

private theorem weight_20_0_1 :
    Full.weight (weights 20) 0 1 = Full.computedWeight 20 (denominator 20) 0 1 := by
  decide +kernel

private theorem weight_20_0_2 :
    Full.weight (weights 20) 0 2 = Full.computedWeight 20 (denominator 20) 0 2 := by
  decide +kernel

private theorem weight_20_0_3 :
    Full.weight (weights 20) 0 3 = Full.computedWeight 20 (denominator 20) 0 3 := by
  decide +kernel

private theorem weight_20_0_4 :
    Full.weight (weights 20) 0 4 = Full.computedWeight 20 (denominator 20) 0 4 := by
  decide +kernel

private theorem weight_20_1_0 :
    Full.weight (weights 20) 1 0 = Full.computedWeight 20 (denominator 20) 1 0 := by
  decide +kernel

private theorem weight_20_1_1 :
    Full.weight (weights 20) 1 1 = Full.computedWeight 20 (denominator 20) 1 1 := by
  decide +kernel

private theorem weight_20_1_2 :
    Full.weight (weights 20) 1 2 = Full.computedWeight 20 (denominator 20) 1 2 := by
  decide +kernel

private theorem weight_20_1_3 :
    Full.weight (weights 20) 1 3 = Full.computedWeight 20 (denominator 20) 1 3 := by
  decide +kernel

private theorem weight_20_1_4 :
    Full.weight (weights 20) 1 4 = Full.computedWeight 20 (denominator 20) 1 4 := by
  decide +kernel

private theorem weight_20_2_0 :
    Full.weight (weights 20) 2 0 = Full.computedWeight 20 (denominator 20) 2 0 := by
  decide +kernel

private theorem weight_20_2_1 :
    Full.weight (weights 20) 2 1 = Full.computedWeight 20 (denominator 20) 2 1 := by
  decide +kernel

private theorem weight_20_2_2 :
    Full.weight (weights 20) 2 2 = Full.computedWeight 20 (denominator 20) 2 2 := by
  decide +kernel

private theorem weight_20_2_3 :
    Full.weight (weights 20) 2 3 = Full.computedWeight 20 (denominator 20) 2 3 := by
  decide +kernel

private theorem weight_20_2_4 :
    Full.weight (weights 20) 2 4 = Full.computedWeight 20 (denominator 20) 2 4 := by
  decide +kernel

private theorem weight_20_3_0 :
    Full.weight (weights 20) 3 0 = Full.computedWeight 20 (denominator 20) 3 0 := by
  decide +kernel

private theorem weight_20_3_1 :
    Full.weight (weights 20) 3 1 = Full.computedWeight 20 (denominator 20) 3 1 := by
  decide +kernel

private theorem weight_20_3_2 :
    Full.weight (weights 20) 3 2 = Full.computedWeight 20 (denominator 20) 3 2 := by
  decide +kernel

private theorem weight_20_3_3 :
    Full.weight (weights 20) 3 3 = Full.computedWeight 20 (denominator 20) 3 3 := by
  decide +kernel

private theorem weight_20_3_4 :
    Full.weight (weights 20) 3 4 = Full.computedWeight 20 (denominator 20) 3 4 := by
  decide +kernel

private theorem weight_20_4_0 :
    Full.weight (weights 20) 4 0 = Full.computedWeight 20 (denominator 20) 4 0 := by
  decide +kernel

private theorem weight_20_4_1 :
    Full.weight (weights 20) 4 1 = Full.computedWeight 20 (denominator 20) 4 1 := by
  decide +kernel

private theorem weight_20_4_2 :
    Full.weight (weights 20) 4 2 = Full.computedWeight 20 (denominator 20) 4 2 := by
  decide +kernel

private theorem weight_20_4_3 :
    Full.weight (weights 20) 4 3 = Full.computedWeight 20 (denominator 20) 4 3 := by
  decide +kernel

private theorem weight_20_4_4 :
    Full.weight (weights 20) 4 4 = Full.computedWeight 20 (denominator 20) 4 4 := by
  decide +kernel

theorem representation_20 : Full.checkRepresentation 20 (denominator 20) (weights 20) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, denominators_20, ?_⟩
  intro i hi j hj
  have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
  have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
  interval_cases i <;> interval_cases j
  · exact weight_20_0_0
  · exact weight_20_0_1
  · exact weight_20_0_2
  · exact weight_20_0_3
  · exact weight_20_0_4
  · exact weight_20_1_0
  · exact weight_20_1_1
  · exact weight_20_1_2
  · exact weight_20_1_3
  · exact weight_20_1_4
  · exact weight_20_2_0
  · exact weight_20_2_1
  · exact weight_20_2_2
  · exact weight_20_2_3
  · exact weight_20_2_4
  · exact weight_20_3_0
  · exact weight_20_3_1
  · exact weight_20_3_2
  · exact weight_20_3_3
  · exact weight_20_3_4
  · exact weight_20_4_0
  · exact weight_20_4_1
  · exact weight_20_4_2
  · exact weight_20_4_3
  · exact weight_20_4_4

#print axioms representation_20
end MO121687.ThreeData
