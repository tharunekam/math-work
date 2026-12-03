import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

private theorem row_15_0 :
    checkRow 15 (denominator 15) (weights 15) 0 = true := by
  decide +kernel

private theorem row_15_1 :
    checkRow 15 (denominator 15) (weights 15) 1 = true := by
  decide +kernel

private theorem row_15_2 :
    checkRow 15 (denominator 15) (weights 15) 2 = true := by
  decide +kernel

private theorem row_15_3 :
    checkRow 15 (denominator 15) (weights 15) 3 = true := by
  decide +kernel

private theorem row_15_4 :
    checkRow 15 (denominator 15) (weights 15) 4 = true := by
  decide +kernel

private theorem row_15_5 :
    checkRow 15 (denominator 15) (weights 15) 5 = true := by
  decide +kernel

private theorem row_15_6 :
    checkRow 15 (denominator 15) (weights 15) 6 = true := by
  decide +kernel

private theorem row_15_7 :
    checkRow 15 (denominator 15) (weights 15) 7 = true := by
  decide +kernel

private theorem row_15_8 :
    checkRow 15 (denominator 15) (weights 15) 8 = true := by
  decide +kernel

private theorem row_15_9 :
    checkRow 15 (denominator 15) (weights 15) 9 = true := by
  decide +kernel

private theorem row_15_10 :
    checkRow 15 (denominator 15) (weights 15) 10 = true := by
  decide +kernel

private theorem row_15_11 :
    checkRow 15 (denominator 15) (weights 15) 11 = true := by
  decide +kernel

private theorem row_15_12 :
    checkRow 15 (denominator 15) (weights 15) 12 = true := by
  decide +kernel

private theorem row_15_13 :
    checkRow 15 (denominator 15) (weights 15) 13 = true := by
  decide +kernel

private theorem row_15_14 :
    checkRow 15 (denominator 15) (weights 15) 14 = true := by
  decide +kernel

private theorem row_15_15 :
    checkRow 15 (denominator 15) (weights 15) 15 = true := by
  decide +kernel

private theorem row_15_16 :
    checkRow 15 (denominator 15) (weights 15) 16 = true := by
  decide +kernel

private theorem row_15_17 :
    checkRow 15 (denominator 15) (weights 15) 17 = true := by
  decide +kernel

private theorem row_15_18 :
    checkRow 15 (denominator 15) (weights 15) 18 = true := by
  decide +kernel

private theorem row_15_19 :
    checkRow 15 (denominator 15) (weights 15) 19 = true := by
  decide +kernel

private theorem row_15_20 :
    checkRow 15 (denominator 15) (weights 15) 20 = true := by
  decide +kernel

private theorem row_15_21 :
    checkRow 15 (denominator 15) (weights 15) 21 = true := by
  decide +kernel

private theorem row_15_22 :
    checkRow 15 (denominator 15) (weights 15) 22 = true := by
  decide +kernel

private theorem row_15_23 :
    checkRow 15 (denominator 15) (weights 15) 23 = true := by
  decide +kernel

private theorem row_15_24 :
    checkRow 15 (denominator 15) (weights 15) 24 = true := by
  decide +kernel

private theorem row_15_25 :
    checkRow 15 (denominator 15) (weights 15) 25 = true := by
  decide +kernel

private theorem row_15_26 :
    checkRow 15 (denominator 15) (weights 15) 26 = true := by
  decide +kernel

private theorem row_15_27 :
    checkRow 15 (denominator 15) (weights 15) 27 = true := by
  decide +kernel

private theorem row_15_28 :
    checkRow 15 (denominator 15) (weights 15) 28 = true := by
  decide +kernel

theorem check_15 : check 15 (denominator 15) (weights 15) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 28 := by simpa [degree] using hk
  interval_cases k
  · exact row_15_0
  · exact row_15_1
  · exact row_15_2
  · exact row_15_3
  · exact row_15_4
  · exact row_15_5
  · exact row_15_6
  · exact row_15_7
  · exact row_15_8
  · exact row_15_9
  · exact row_15_10
  · exact row_15_11
  · exact row_15_12
  · exact row_15_13
  · exact row_15_14
  · exact row_15_15
  · exact row_15_16
  · exact row_15_17
  · exact row_15_18
  · exact row_15_19
  · exact row_15_20
  · exact row_15_21
  · exact row_15_22
  · exact row_15_23
  · exact row_15_24
  · exact row_15_25
  · exact row_15_26
  · exact row_15_27
  · exact row_15_28

#print axioms check_15
end MO121687.ThreeData
