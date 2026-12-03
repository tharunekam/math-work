import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

private theorem row_18_0 :
    checkRow 18 (denominator 18) (weights 18) 0 = true := by
  decide +kernel

private theorem row_18_1 :
    checkRow 18 (denominator 18) (weights 18) 1 = true := by
  decide +kernel

private theorem row_18_2 :
    checkRow 18 (denominator 18) (weights 18) 2 = true := by
  decide +kernel

private theorem row_18_3 :
    checkRow 18 (denominator 18) (weights 18) 3 = true := by
  decide +kernel

private theorem row_18_4 :
    checkRow 18 (denominator 18) (weights 18) 4 = true := by
  decide +kernel

private theorem row_18_5 :
    checkRow 18 (denominator 18) (weights 18) 5 = true := by
  decide +kernel

private theorem row_18_6 :
    checkRow 18 (denominator 18) (weights 18) 6 = true := by
  decide +kernel

private theorem row_18_7 :
    checkRow 18 (denominator 18) (weights 18) 7 = true := by
  decide +kernel

private theorem row_18_8 :
    checkRow 18 (denominator 18) (weights 18) 8 = true := by
  decide +kernel

private theorem row_18_9 :
    checkRow 18 (denominator 18) (weights 18) 9 = true := by
  decide +kernel

private theorem row_18_10 :
    checkRow 18 (denominator 18) (weights 18) 10 = true := by
  decide +kernel

private theorem row_18_11 :
    checkRow 18 (denominator 18) (weights 18) 11 = true := by
  decide +kernel

private theorem row_18_12 :
    checkRow 18 (denominator 18) (weights 18) 12 = true := by
  decide +kernel

private theorem row_18_13 :
    checkRow 18 (denominator 18) (weights 18) 13 = true := by
  decide +kernel

private theorem row_18_14 :
    checkRow 18 (denominator 18) (weights 18) 14 = true := by
  decide +kernel

private theorem row_18_15 :
    checkRow 18 (denominator 18) (weights 18) 15 = true := by
  decide +kernel

private theorem row_18_16 :
    checkRow 18 (denominator 18) (weights 18) 16 = true := by
  decide +kernel

private theorem row_18_17 :
    checkRow 18 (denominator 18) (weights 18) 17 = true := by
  decide +kernel

private theorem row_18_18 :
    checkRow 18 (denominator 18) (weights 18) 18 = true := by
  decide +kernel

private theorem row_18_19 :
    checkRow 18 (denominator 18) (weights 18) 19 = true := by
  decide +kernel

private theorem row_18_20 :
    checkRow 18 (denominator 18) (weights 18) 20 = true := by
  decide +kernel

private theorem row_18_21 :
    checkRow 18 (denominator 18) (weights 18) 21 = true := by
  decide +kernel

private theorem row_18_22 :
    checkRow 18 (denominator 18) (weights 18) 22 = true := by
  decide +kernel

private theorem row_18_23 :
    checkRow 18 (denominator 18) (weights 18) 23 = true := by
  decide +kernel

private theorem row_18_24 :
    checkRow 18 (denominator 18) (weights 18) 24 = true := by
  decide +kernel

private theorem row_18_25 :
    checkRow 18 (denominator 18) (weights 18) 25 = true := by
  decide +kernel

private theorem row_18_26 :
    checkRow 18 (denominator 18) (weights 18) 26 = true := by
  decide +kernel

private theorem row_18_27 :
    checkRow 18 (denominator 18) (weights 18) 27 = true := by
  decide +kernel

private theorem row_18_28 :
    checkRow 18 (denominator 18) (weights 18) 28 = true := by
  decide +kernel

private theorem row_18_29 :
    checkRow 18 (denominator 18) (weights 18) 29 = true := by
  decide +kernel

private theorem row_18_30 :
    checkRow 18 (denominator 18) (weights 18) 30 = true := by
  decide +kernel

private theorem row_18_31 :
    checkRow 18 (denominator 18) (weights 18) 31 = true := by
  decide +kernel

private theorem row_18_32 :
    checkRow 18 (denominator 18) (weights 18) 32 = true := by
  decide +kernel

private theorem row_18_33 :
    checkRow 18 (denominator 18) (weights 18) 33 = true := by
  decide +kernel

private theorem row_18_34 :
    checkRow 18 (denominator 18) (weights 18) 34 = true := by
  decide +kernel

theorem check_18 : check 18 (denominator 18) (weights 18) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 34 := by simpa [degree] using hk
  interval_cases k
  · exact row_18_0
  · exact row_18_1
  · exact row_18_2
  · exact row_18_3
  · exact row_18_4
  · exact row_18_5
  · exact row_18_6
  · exact row_18_7
  · exact row_18_8
  · exact row_18_9
  · exact row_18_10
  · exact row_18_11
  · exact row_18_12
  · exact row_18_13
  · exact row_18_14
  · exact row_18_15
  · exact row_18_16
  · exact row_18_17
  · exact row_18_18
  · exact row_18_19
  · exact row_18_20
  · exact row_18_21
  · exact row_18_22
  · exact row_18_23
  · exact row_18_24
  · exact row_18_25
  · exact row_18_26
  · exact row_18_27
  · exact row_18_28
  · exact row_18_29
  · exact row_18_30
  · exact row_18_31
  · exact row_18_32
  · exact row_18_33
  · exact row_18_34

#print axioms check_18
end MO121687.ThreeData
