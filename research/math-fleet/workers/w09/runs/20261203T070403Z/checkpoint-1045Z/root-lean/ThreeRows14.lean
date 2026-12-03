import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

private theorem row_14_0 :
    checkRow 14 (denominator 14) (weights 14) 0 = true := by
  decide +kernel

private theorem row_14_1 :
    checkRow 14 (denominator 14) (weights 14) 1 = true := by
  decide +kernel

private theorem row_14_2 :
    checkRow 14 (denominator 14) (weights 14) 2 = true := by
  decide +kernel

private theorem row_14_3 :
    checkRow 14 (denominator 14) (weights 14) 3 = true := by
  decide +kernel

private theorem row_14_4 :
    checkRow 14 (denominator 14) (weights 14) 4 = true := by
  decide +kernel

private theorem row_14_5 :
    checkRow 14 (denominator 14) (weights 14) 5 = true := by
  decide +kernel

private theorem row_14_6 :
    checkRow 14 (denominator 14) (weights 14) 6 = true := by
  decide +kernel

private theorem row_14_7 :
    checkRow 14 (denominator 14) (weights 14) 7 = true := by
  decide +kernel

private theorem row_14_8 :
    checkRow 14 (denominator 14) (weights 14) 8 = true := by
  decide +kernel

private theorem row_14_9 :
    checkRow 14 (denominator 14) (weights 14) 9 = true := by
  decide +kernel

private theorem row_14_10 :
    checkRow 14 (denominator 14) (weights 14) 10 = true := by
  decide +kernel

private theorem row_14_11 :
    checkRow 14 (denominator 14) (weights 14) 11 = true := by
  decide +kernel

private theorem row_14_12 :
    checkRow 14 (denominator 14) (weights 14) 12 = true := by
  decide +kernel

private theorem row_14_13 :
    checkRow 14 (denominator 14) (weights 14) 13 = true := by
  decide +kernel

private theorem row_14_14 :
    checkRow 14 (denominator 14) (weights 14) 14 = true := by
  decide +kernel

private theorem row_14_15 :
    checkRow 14 (denominator 14) (weights 14) 15 = true := by
  decide +kernel

private theorem row_14_16 :
    checkRow 14 (denominator 14) (weights 14) 16 = true := by
  decide +kernel

private theorem row_14_17 :
    checkRow 14 (denominator 14) (weights 14) 17 = true := by
  decide +kernel

private theorem row_14_18 :
    checkRow 14 (denominator 14) (weights 14) 18 = true := by
  decide +kernel

private theorem row_14_19 :
    checkRow 14 (denominator 14) (weights 14) 19 = true := by
  decide +kernel

private theorem row_14_20 :
    checkRow 14 (denominator 14) (weights 14) 20 = true := by
  decide +kernel

private theorem row_14_21 :
    checkRow 14 (denominator 14) (weights 14) 21 = true := by
  decide +kernel

private theorem row_14_22 :
    checkRow 14 (denominator 14) (weights 14) 22 = true := by
  decide +kernel

private theorem row_14_23 :
    checkRow 14 (denominator 14) (weights 14) 23 = true := by
  decide +kernel

private theorem row_14_24 :
    checkRow 14 (denominator 14) (weights 14) 24 = true := by
  decide +kernel

private theorem row_14_25 :
    checkRow 14 (denominator 14) (weights 14) 25 = true := by
  decide +kernel

private theorem row_14_26 :
    checkRow 14 (denominator 14) (weights 14) 26 = true := by
  decide +kernel

theorem check_14 : check 14 (denominator 14) (weights 14) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 26 := by simpa [degree] using hk
  interval_cases k
  · exact row_14_0
  · exact row_14_1
  · exact row_14_2
  · exact row_14_3
  · exact row_14_4
  · exact row_14_5
  · exact row_14_6
  · exact row_14_7
  · exact row_14_8
  · exact row_14_9
  · exact row_14_10
  · exact row_14_11
  · exact row_14_12
  · exact row_14_13
  · exact row_14_14
  · exact row_14_15
  · exact row_14_16
  · exact row_14_17
  · exact row_14_18
  · exact row_14_19
  · exact row_14_20
  · exact row_14_21
  · exact row_14_22
  · exact row_14_23
  · exact row_14_24
  · exact row_14_25
  · exact row_14_26

#print axioms check_14
end MO121687.ThreeData
