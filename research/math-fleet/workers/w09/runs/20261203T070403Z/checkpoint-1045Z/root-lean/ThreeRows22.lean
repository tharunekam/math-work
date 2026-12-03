import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

private theorem row_22_0 :
    checkRow 22 (denominator 22) (weights 22) 0 = true := by
  decide +kernel

private theorem row_22_1 :
    checkRow 22 (denominator 22) (weights 22) 1 = true := by
  decide +kernel

private theorem row_22_2 :
    checkRow 22 (denominator 22) (weights 22) 2 = true := by
  decide +kernel

private theorem row_22_3 :
    checkRow 22 (denominator 22) (weights 22) 3 = true := by
  decide +kernel

private theorem row_22_4 :
    checkRow 22 (denominator 22) (weights 22) 4 = true := by
  decide +kernel

private theorem row_22_5 :
    checkRow 22 (denominator 22) (weights 22) 5 = true := by
  decide +kernel

private theorem row_22_6 :
    checkRow 22 (denominator 22) (weights 22) 6 = true := by
  decide +kernel

private theorem row_22_7 :
    checkRow 22 (denominator 22) (weights 22) 7 = true := by
  decide +kernel

private theorem row_22_8 :
    checkRow 22 (denominator 22) (weights 22) 8 = true := by
  decide +kernel

private theorem row_22_9 :
    checkRow 22 (denominator 22) (weights 22) 9 = true := by
  decide +kernel

private theorem row_22_10 :
    checkRow 22 (denominator 22) (weights 22) 10 = true := by
  decide +kernel

private theorem row_22_11 :
    checkRow 22 (denominator 22) (weights 22) 11 = true := by
  decide +kernel

private theorem row_22_12 :
    checkRow 22 (denominator 22) (weights 22) 12 = true := by
  decide +kernel

private theorem row_22_13 :
    checkRow 22 (denominator 22) (weights 22) 13 = true := by
  decide +kernel

private theorem row_22_14 :
    checkRow 22 (denominator 22) (weights 22) 14 = true := by
  decide +kernel

private theorem row_22_15 :
    checkRow 22 (denominator 22) (weights 22) 15 = true := by
  decide +kernel

private theorem row_22_16 :
    checkRow 22 (denominator 22) (weights 22) 16 = true := by
  decide +kernel

private theorem row_22_17 :
    checkRow 22 (denominator 22) (weights 22) 17 = true := by
  decide +kernel

private theorem row_22_18 :
    checkRow 22 (denominator 22) (weights 22) 18 = true := by
  decide +kernel

private theorem row_22_19 :
    checkRow 22 (denominator 22) (weights 22) 19 = true := by
  decide +kernel

private theorem row_22_20 :
    checkRow 22 (denominator 22) (weights 22) 20 = true := by
  decide +kernel

private theorem row_22_21 :
    checkRow 22 (denominator 22) (weights 22) 21 = true := by
  decide +kernel

private theorem row_22_22 :
    checkRow 22 (denominator 22) (weights 22) 22 = true := by
  decide +kernel

private theorem row_22_23 :
    checkRow 22 (denominator 22) (weights 22) 23 = true := by
  decide +kernel

private theorem row_22_24 :
    checkRow 22 (denominator 22) (weights 22) 24 = true := by
  decide +kernel

private theorem row_22_25 :
    checkRow 22 (denominator 22) (weights 22) 25 = true := by
  decide +kernel

private theorem row_22_26 :
    checkRow 22 (denominator 22) (weights 22) 26 = true := by
  decide +kernel

private theorem row_22_27 :
    checkRow 22 (denominator 22) (weights 22) 27 = true := by
  decide +kernel

private theorem row_22_28 :
    checkRow 22 (denominator 22) (weights 22) 28 = true := by
  decide +kernel

private theorem row_22_29 :
    checkRow 22 (denominator 22) (weights 22) 29 = true := by
  decide +kernel

private theorem row_22_30 :
    checkRow 22 (denominator 22) (weights 22) 30 = true := by
  decide +kernel

private theorem row_22_31 :
    checkRow 22 (denominator 22) (weights 22) 31 = true := by
  decide +kernel

private theorem row_22_32 :
    checkRow 22 (denominator 22) (weights 22) 32 = true := by
  decide +kernel

private theorem row_22_33 :
    checkRow 22 (denominator 22) (weights 22) 33 = true := by
  decide +kernel

private theorem row_22_34 :
    checkRow 22 (denominator 22) (weights 22) 34 = true := by
  decide +kernel

private theorem row_22_35 :
    checkRow 22 (denominator 22) (weights 22) 35 = true := by
  decide +kernel

private theorem row_22_36 :
    checkRow 22 (denominator 22) (weights 22) 36 = true := by
  decide +kernel

private theorem row_22_37 :
    checkRow 22 (denominator 22) (weights 22) 37 = true := by
  decide +kernel

private theorem row_22_38 :
    checkRow 22 (denominator 22) (weights 22) 38 = true := by
  decide +kernel

private theorem row_22_39 :
    checkRow 22 (denominator 22) (weights 22) 39 = true := by
  decide +kernel

private theorem row_22_40 :
    checkRow 22 (denominator 22) (weights 22) 40 = true := by
  decide +kernel

private theorem row_22_41 :
    checkRow 22 (denominator 22) (weights 22) 41 = true := by
  decide +kernel

private theorem row_22_42 :
    checkRow 22 (denominator 22) (weights 22) 42 = true := by
  decide +kernel

theorem check_22 : check 22 (denominator 22) (weights 22) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 42 := by simpa [degree] using hk
  interval_cases k
  · exact row_22_0
  · exact row_22_1
  · exact row_22_2
  · exact row_22_3
  · exact row_22_4
  · exact row_22_5
  · exact row_22_6
  · exact row_22_7
  · exact row_22_8
  · exact row_22_9
  · exact row_22_10
  · exact row_22_11
  · exact row_22_12
  · exact row_22_13
  · exact row_22_14
  · exact row_22_15
  · exact row_22_16
  · exact row_22_17
  · exact row_22_18
  · exact row_22_19
  · exact row_22_20
  · exact row_22_21
  · exact row_22_22
  · exact row_22_23
  · exact row_22_24
  · exact row_22_25
  · exact row_22_26
  · exact row_22_27
  · exact row_22_28
  · exact row_22_29
  · exact row_22_30
  · exact row_22_31
  · exact row_22_32
  · exact row_22_33
  · exact row_22_34
  · exact row_22_35
  · exact row_22_36
  · exact row_22_37
  · exact row_22_38
  · exact row_22_39
  · exact row_22_40
  · exact row_22_41
  · exact row_22_42

#print axioms check_22
end MO121687.ThreeData
