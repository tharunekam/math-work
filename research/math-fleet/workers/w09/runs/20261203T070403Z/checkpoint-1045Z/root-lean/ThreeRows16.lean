import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

private theorem row_16_0 :
    checkRow 16 (denominator 16) (weights 16) 0 = true := by
  decide +kernel

private theorem row_16_1 :
    checkRow 16 (denominator 16) (weights 16) 1 = true := by
  decide +kernel

private theorem row_16_2 :
    checkRow 16 (denominator 16) (weights 16) 2 = true := by
  decide +kernel

private theorem row_16_3 :
    checkRow 16 (denominator 16) (weights 16) 3 = true := by
  decide +kernel

private theorem row_16_4 :
    checkRow 16 (denominator 16) (weights 16) 4 = true := by
  decide +kernel

private theorem row_16_5 :
    checkRow 16 (denominator 16) (weights 16) 5 = true := by
  decide +kernel

private theorem row_16_6 :
    checkRow 16 (denominator 16) (weights 16) 6 = true := by
  decide +kernel

private theorem row_16_7 :
    checkRow 16 (denominator 16) (weights 16) 7 = true := by
  decide +kernel

private theorem row_16_8 :
    checkRow 16 (denominator 16) (weights 16) 8 = true := by
  decide +kernel

private theorem row_16_9 :
    checkRow 16 (denominator 16) (weights 16) 9 = true := by
  decide +kernel

private theorem row_16_10 :
    checkRow 16 (denominator 16) (weights 16) 10 = true := by
  decide +kernel

private theorem row_16_11 :
    checkRow 16 (denominator 16) (weights 16) 11 = true := by
  decide +kernel

private theorem row_16_12 :
    checkRow 16 (denominator 16) (weights 16) 12 = true := by
  decide +kernel

private theorem row_16_13 :
    checkRow 16 (denominator 16) (weights 16) 13 = true := by
  decide +kernel

private theorem row_16_14 :
    checkRow 16 (denominator 16) (weights 16) 14 = true := by
  decide +kernel

private theorem row_16_15 :
    checkRow 16 (denominator 16) (weights 16) 15 = true := by
  decide +kernel

private theorem row_16_16 :
    checkRow 16 (denominator 16) (weights 16) 16 = true := by
  decide +kernel

private theorem row_16_17 :
    checkRow 16 (denominator 16) (weights 16) 17 = true := by
  decide +kernel

private theorem row_16_18 :
    checkRow 16 (denominator 16) (weights 16) 18 = true := by
  decide +kernel

private theorem row_16_19 :
    checkRow 16 (denominator 16) (weights 16) 19 = true := by
  decide +kernel

private theorem row_16_20 :
    checkRow 16 (denominator 16) (weights 16) 20 = true := by
  decide +kernel

private theorem row_16_21 :
    checkRow 16 (denominator 16) (weights 16) 21 = true := by
  decide +kernel

private theorem row_16_22 :
    checkRow 16 (denominator 16) (weights 16) 22 = true := by
  decide +kernel

private theorem row_16_23 :
    checkRow 16 (denominator 16) (weights 16) 23 = true := by
  decide +kernel

private theorem row_16_24 :
    checkRow 16 (denominator 16) (weights 16) 24 = true := by
  decide +kernel

private theorem row_16_25 :
    checkRow 16 (denominator 16) (weights 16) 25 = true := by
  decide +kernel

private theorem row_16_26 :
    checkRow 16 (denominator 16) (weights 16) 26 = true := by
  decide +kernel

private theorem row_16_27 :
    checkRow 16 (denominator 16) (weights 16) 27 = true := by
  decide +kernel

private theorem row_16_28 :
    checkRow 16 (denominator 16) (weights 16) 28 = true := by
  decide +kernel

private theorem row_16_29 :
    checkRow 16 (denominator 16) (weights 16) 29 = true := by
  decide +kernel

private theorem row_16_30 :
    checkRow 16 (denominator 16) (weights 16) 30 = true := by
  decide +kernel

theorem check_16 : check 16 (denominator 16) (weights 16) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 30 := by simpa [degree] using hk
  interval_cases k
  · exact row_16_0
  · exact row_16_1
  · exact row_16_2
  · exact row_16_3
  · exact row_16_4
  · exact row_16_5
  · exact row_16_6
  · exact row_16_7
  · exact row_16_8
  · exact row_16_9
  · exact row_16_10
  · exact row_16_11
  · exact row_16_12
  · exact row_16_13
  · exact row_16_14
  · exact row_16_15
  · exact row_16_16
  · exact row_16_17
  · exact row_16_18
  · exact row_16_19
  · exact row_16_20
  · exact row_16_21
  · exact row_16_22
  · exact row_16_23
  · exact row_16_24
  · exact row_16_25
  · exact row_16_26
  · exact row_16_27
  · exact row_16_28
  · exact row_16_29
  · exact row_16_30

#print axioms check_16
end MO121687.ThreeData
