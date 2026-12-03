import ThreeData
import EndpointRepresentation
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open Finset

private theorem denominators_27 :
    ∀ s ∈ range 27, CertifiedChoose.choose 27 (Full.singletons 27 s) *
      (denominator 27 / CertifiedChoose.choose 27 (Full.singletons 27 s)) = denominator 27 := by
  decide +kernel

private theorem weight_27_0_0 :
    Full.weight (weights 27) 0 0 = Full.computedWeight 27 (denominator 27) 0 0 := by
  decide +kernel

private theorem weight_27_0_1 :
    Full.weight (weights 27) 0 1 = Full.computedWeight 27 (denominator 27) 0 1 := by
  decide +kernel

private theorem weight_27_0_2 :
    Full.weight (weights 27) 0 2 = Full.computedWeight 27 (denominator 27) 0 2 := by
  decide +kernel

private theorem weight_27_0_3 :
    Full.weight (weights 27) 0 3 = Full.computedWeight 27 (denominator 27) 0 3 := by
  decide +kernel

private theorem weight_27_0_4 :
    Full.weight (weights 27) 0 4 = Full.computedWeight 27 (denominator 27) 0 4 := by
  decide +kernel

private theorem weight_27_1_0 :
    Full.weight (weights 27) 1 0 = Full.computedWeight 27 (denominator 27) 1 0 := by
  decide +kernel

private theorem weight_27_1_1 :
    Full.weight (weights 27) 1 1 = Full.computedWeight 27 (denominator 27) 1 1 := by
  decide +kernel

private theorem weight_27_1_2 :
    Full.weight (weights 27) 1 2 = Full.computedWeight 27 (denominator 27) 1 2 := by
  decide +kernel

private theorem weight_27_1_3 :
    Full.weight (weights 27) 1 3 = Full.computedWeight 27 (denominator 27) 1 3 := by
  decide +kernel

private theorem weight_27_1_4 :
    Full.weight (weights 27) 1 4 = Full.computedWeight 27 (denominator 27) 1 4 := by
  decide +kernel

private theorem weight_27_2_0 :
    Full.weight (weights 27) 2 0 = Full.computedWeight 27 (denominator 27) 2 0 := by
  decide +kernel

private theorem weight_27_2_1 :
    Full.weight (weights 27) 2 1 = Full.computedWeight 27 (denominator 27) 2 1 := by
  decide +kernel

private theorem weight_27_2_2 :
    Full.weight (weights 27) 2 2 = Full.computedWeight 27 (denominator 27) 2 2 := by
  decide +kernel

private theorem weight_27_2_3 :
    Full.weight (weights 27) 2 3 = Full.computedWeight 27 (denominator 27) 2 3 := by
  decide +kernel

private theorem weight_27_2_4 :
    Full.weight (weights 27) 2 4 = Full.computedWeight 27 (denominator 27) 2 4 := by
  decide +kernel

private theorem weight_27_3_0 :
    Full.weight (weights 27) 3 0 = Full.computedWeight 27 (denominator 27) 3 0 := by
  decide +kernel

private theorem weight_27_3_1 :
    Full.weight (weights 27) 3 1 = Full.computedWeight 27 (denominator 27) 3 1 := by
  decide +kernel

private theorem weight_27_3_2 :
    Full.weight (weights 27) 3 2 = Full.computedWeight 27 (denominator 27) 3 2 := by
  decide +kernel

private theorem weight_27_3_3 :
    Full.weight (weights 27) 3 3 = Full.computedWeight 27 (denominator 27) 3 3 := by
  decide +kernel

private theorem weight_27_3_4 :
    Full.weight (weights 27) 3 4 = Full.computedWeight 27 (denominator 27) 3 4 := by
  decide +kernel

private theorem weight_27_4_0 :
    Full.weight (weights 27) 4 0 = Full.computedWeight 27 (denominator 27) 4 0 := by
  decide +kernel

private theorem weight_27_4_1 :
    Full.weight (weights 27) 4 1 = Full.computedWeight 27 (denominator 27) 4 1 := by
  decide +kernel

private theorem weight_27_4_2 :
    Full.weight (weights 27) 4 2 = Full.computedWeight 27 (denominator 27) 4 2 := by
  decide +kernel

private theorem weight_27_4_3 :
    Full.weight (weights 27) 4 3 = Full.computedWeight 27 (denominator 27) 4 3 := by
  decide +kernel

private theorem weight_27_4_4 :
    Full.weight (weights 27) 4 4 = Full.computedWeight 27 (denominator 27) 4 4 := by
  decide +kernel

theorem representation_27 : Full.checkRepresentation 27 (denominator 27) (weights 27) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, denominators_27, ?_⟩
  intro i hi j hj
  have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
  have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
  interval_cases i <;> interval_cases j
  · exact weight_27_0_0
  · exact weight_27_0_1
  · exact weight_27_0_2
  · exact weight_27_0_3
  · exact weight_27_0_4
  · exact weight_27_1_0
  · exact weight_27_1_1
  · exact weight_27_1_2
  · exact weight_27_1_3
  · exact weight_27_1_4
  · exact weight_27_2_0
  · exact weight_27_2_1
  · exact weight_27_2_2
  · exact weight_27_2_3
  · exact weight_27_2_4
  · exact weight_27_3_0
  · exact weight_27_3_1
  · exact weight_27_3_2
  · exact weight_27_3_3
  · exact weight_27_3_4
  · exact weight_27_4_0
  · exact weight_27_4_1
  · exact weight_27_4_2
  · exact weight_27_4_3
  · exact weight_27_4_4

#print axioms representation_27
end MO121687.ThreeData
