import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

private theorem row_21_0 :
    checkRow 21 (denominator 21) (weights 21) 0 = true := by
  decide +kernel

private theorem row_21_1 :
    checkRow 21 (denominator 21) (weights 21) 1 = true := by
  decide +kernel

private theorem row_21_2 :
    checkRow 21 (denominator 21) (weights 21) 2 = true := by
  decide +kernel

private theorem row_21_3 :
    checkRow 21 (denominator 21) (weights 21) 3 = true := by
  decide +kernel

private theorem row_21_4 :
    checkRow 21 (denominator 21) (weights 21) 4 = true := by
  decide +kernel

private theorem row_21_5 :
    checkRow 21 (denominator 21) (weights 21) 5 = true := by
  decide +kernel

private theorem row_21_6 :
    checkRow 21 (denominator 21) (weights 21) 6 = true := by
  decide +kernel

private theorem row_21_7 :
    checkRow 21 (denominator 21) (weights 21) 7 = true := by
  decide +kernel

private theorem row_21_8 :
    checkRow 21 (denominator 21) (weights 21) 8 = true := by
  decide +kernel

private theorem row_21_9 :
    checkRow 21 (denominator 21) (weights 21) 9 = true := by
  decide +kernel

private theorem row_21_10 :
    checkRow 21 (denominator 21) (weights 21) 10 = true := by
  decide +kernel

private theorem row_21_11 :
    checkRow 21 (denominator 21) (weights 21) 11 = true := by
  decide +kernel

private theorem row_21_12 :
    checkRow 21 (denominator 21) (weights 21) 12 = true := by
  decide +kernel

private theorem row_21_13 :
    checkRow 21 (denominator 21) (weights 21) 13 = true := by
  decide +kernel

private theorem row_21_14 :
    checkRow 21 (denominator 21) (weights 21) 14 = true := by
  decide +kernel

private theorem row_21_15 :
    checkRow 21 (denominator 21) (weights 21) 15 = true := by
  decide +kernel

private theorem row_21_16 :
    checkRow 21 (denominator 21) (weights 21) 16 = true := by
  decide +kernel

private theorem row_21_17 :
    checkRow 21 (denominator 21) (weights 21) 17 = true := by
  decide +kernel

private theorem row_21_18 :
    checkRow 21 (denominator 21) (weights 21) 18 = true := by
  decide +kernel

private theorem row_21_19 :
    checkRow 21 (denominator 21) (weights 21) 19 = true := by
  decide +kernel

private theorem row_21_20 :
    checkRow 21 (denominator 21) (weights 21) 20 = true := by
  decide +kernel

private theorem row_21_21 :
    checkRow 21 (denominator 21) (weights 21) 21 = true := by
  decide +kernel

private theorem row_21_22 :
    checkRow 21 (denominator 21) (weights 21) 22 = true := by
  decide +kernel

private theorem row_21_23 :
    checkRow 21 (denominator 21) (weights 21) 23 = true := by
  decide +kernel

private theorem row_21_24 :
    checkRow 21 (denominator 21) (weights 21) 24 = true := by
  decide +kernel

private theorem row_21_25 :
    checkRow 21 (denominator 21) (weights 21) 25 = true := by
  decide +kernel

private theorem row_21_26 :
    checkRow 21 (denominator 21) (weights 21) 26 = true := by
  decide +kernel

private theorem row_21_27 :
    checkRow 21 (denominator 21) (weights 21) 27 = true := by
  decide +kernel

private theorem row_21_28 :
    checkRow 21 (denominator 21) (weights 21) 28 = true := by
  decide +kernel

private theorem row_21_29 :
    checkRow 21 (denominator 21) (weights 21) 29 = true := by
  decide +kernel

private theorem row_21_30 :
    checkRow 21 (denominator 21) (weights 21) 30 = true := by
  decide +kernel

private theorem row_21_31 :
    checkRow 21 (denominator 21) (weights 21) 31 = true := by
  decide +kernel

private theorem row_21_32 :
    checkRow 21 (denominator 21) (weights 21) 32 = true := by
  decide +kernel

private theorem row_21_33 :
    checkRow 21 (denominator 21) (weights 21) 33 = true := by
  decide +kernel

private theorem row_21_34 :
    checkRow 21 (denominator 21) (weights 21) 34 = true := by
  decide +kernel

private theorem row_21_35 :
    checkRow 21 (denominator 21) (weights 21) 35 = true := by
  decide +kernel

private theorem row_21_36 :
    checkRow 21 (denominator 21) (weights 21) 36 = true := by
  decide +kernel

private theorem row_21_37 :
    checkRow 21 (denominator 21) (weights 21) 37 = true := by
  decide +kernel

private theorem row_21_38 :
    checkRow 21 (denominator 21) (weights 21) 38 = true := by
  decide +kernel

private theorem row_21_39 :
    checkRow 21 (denominator 21) (weights 21) 39 = true := by
  decide +kernel

private theorem row_21_40 :
    checkRow 21 (denominator 21) (weights 21) 40 = true := by
  decide +kernel

theorem check_21 : check 21 (denominator 21) (weights 21) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 40 := by simpa [degree] using hk
  interval_cases k
  · exact row_21_0
  · exact row_21_1
  · exact row_21_2
  · exact row_21_3
  · exact row_21_4
  · exact row_21_5
  · exact row_21_6
  · exact row_21_7
  · exact row_21_8
  · exact row_21_9
  · exact row_21_10
  · exact row_21_11
  · exact row_21_12
  · exact row_21_13
  · exact row_21_14
  · exact row_21_15
  · exact row_21_16
  · exact row_21_17
  · exact row_21_18
  · exact row_21_19
  · exact row_21_20
  · exact row_21_21
  · exact row_21_22
  · exact row_21_23
  · exact row_21_24
  · exact row_21_25
  · exact row_21_26
  · exact row_21_27
  · exact row_21_28
  · exact row_21_29
  · exact row_21_30
  · exact row_21_31
  · exact row_21_32
  · exact row_21_33
  · exact row_21_34
  · exact row_21_35
  · exact row_21_36
  · exact row_21_37
  · exact row_21_38
  · exact row_21_39
  · exact row_21_40

#print axioms check_21
end MO121687.ThreeData
