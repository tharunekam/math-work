import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

private theorem row_23_0 :
    checkRow 23 (denominator 23) (weights 23) 0 = true := by
  decide +kernel

private theorem row_23_1 :
    checkRow 23 (denominator 23) (weights 23) 1 = true := by
  decide +kernel

private theorem row_23_2 :
    checkRow 23 (denominator 23) (weights 23) 2 = true := by
  decide +kernel

private theorem row_23_3 :
    checkRow 23 (denominator 23) (weights 23) 3 = true := by
  decide +kernel

private theorem row_23_4 :
    checkRow 23 (denominator 23) (weights 23) 4 = true := by
  decide +kernel

private theorem row_23_5 :
    checkRow 23 (denominator 23) (weights 23) 5 = true := by
  decide +kernel

private theorem row_23_6 :
    checkRow 23 (denominator 23) (weights 23) 6 = true := by
  decide +kernel

private theorem row_23_7 :
    checkRow 23 (denominator 23) (weights 23) 7 = true := by
  decide +kernel

private theorem row_23_8 :
    checkRow 23 (denominator 23) (weights 23) 8 = true := by
  decide +kernel

private theorem row_23_9 :
    checkRow 23 (denominator 23) (weights 23) 9 = true := by
  decide +kernel

private theorem row_23_10 :
    checkRow 23 (denominator 23) (weights 23) 10 = true := by
  decide +kernel

private theorem row_23_11 :
    checkRow 23 (denominator 23) (weights 23) 11 = true := by
  decide +kernel

private theorem row_23_12 :
    checkRow 23 (denominator 23) (weights 23) 12 = true := by
  decide +kernel

private theorem row_23_13 :
    checkRow 23 (denominator 23) (weights 23) 13 = true := by
  decide +kernel

private theorem row_23_14 :
    checkRow 23 (denominator 23) (weights 23) 14 = true := by
  decide +kernel

private theorem row_23_15 :
    checkRow 23 (denominator 23) (weights 23) 15 = true := by
  decide +kernel

private theorem row_23_16 :
    checkRow 23 (denominator 23) (weights 23) 16 = true := by
  decide +kernel

private theorem row_23_17 :
    checkRow 23 (denominator 23) (weights 23) 17 = true := by
  decide +kernel

private theorem row_23_18 :
    checkRow 23 (denominator 23) (weights 23) 18 = true := by
  decide +kernel

private theorem row_23_19 :
    checkRow 23 (denominator 23) (weights 23) 19 = true := by
  decide +kernel

private theorem row_23_20 :
    checkRow 23 (denominator 23) (weights 23) 20 = true := by
  decide +kernel

private theorem row_23_21 :
    checkRow 23 (denominator 23) (weights 23) 21 = true := by
  decide +kernel

private theorem row_23_22 :
    checkRow 23 (denominator 23) (weights 23) 22 = true := by
  decide +kernel

private theorem row_23_23 :
    checkRow 23 (denominator 23) (weights 23) 23 = true := by
  decide +kernel

private theorem row_23_24 :
    checkRow 23 (denominator 23) (weights 23) 24 = true := by
  decide +kernel

private theorem row_23_25 :
    checkRow 23 (denominator 23) (weights 23) 25 = true := by
  decide +kernel

private theorem row_23_26 :
    checkRow 23 (denominator 23) (weights 23) 26 = true := by
  decide +kernel

private theorem row_23_27 :
    checkRow 23 (denominator 23) (weights 23) 27 = true := by
  decide +kernel

private theorem row_23_28 :
    checkRow 23 (denominator 23) (weights 23) 28 = true := by
  decide +kernel

private theorem row_23_29 :
    checkRow 23 (denominator 23) (weights 23) 29 = true := by
  decide +kernel

private theorem row_23_30 :
    checkRow 23 (denominator 23) (weights 23) 30 = true := by
  decide +kernel

private theorem row_23_31 :
    checkRow 23 (denominator 23) (weights 23) 31 = true := by
  decide +kernel

private theorem row_23_32 :
    checkRow 23 (denominator 23) (weights 23) 32 = true := by
  decide +kernel

private theorem row_23_33 :
    checkRow 23 (denominator 23) (weights 23) 33 = true := by
  decide +kernel

private theorem row_23_34 :
    checkRow 23 (denominator 23) (weights 23) 34 = true := by
  decide +kernel

private theorem row_23_35 :
    checkRow 23 (denominator 23) (weights 23) 35 = true := by
  decide +kernel

private theorem row_23_36 :
    checkRow 23 (denominator 23) (weights 23) 36 = true := by
  decide +kernel

private theorem row_23_37 :
    checkRow 23 (denominator 23) (weights 23) 37 = true := by
  decide +kernel

private theorem row_23_38 :
    checkRow 23 (denominator 23) (weights 23) 38 = true := by
  decide +kernel

private theorem row_23_39 :
    checkRow 23 (denominator 23) (weights 23) 39 = true := by
  decide +kernel

private theorem row_23_40 :
    checkRow 23 (denominator 23) (weights 23) 40 = true := by
  decide +kernel

private theorem row_23_41 :
    checkRow 23 (denominator 23) (weights 23) 41 = true := by
  decide +kernel

private theorem row_23_42 :
    checkRow 23 (denominator 23) (weights 23) 42 = true := by
  decide +kernel

private theorem row_23_43 :
    checkRow 23 (denominator 23) (weights 23) 43 = true := by
  decide +kernel

private theorem row_23_44 :
    checkRow 23 (denominator 23) (weights 23) 44 = true := by
  decide +kernel

theorem check_23 : check 23 (denominator 23) (weights 23) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 44 := by simpa [degree] using hk
  interval_cases k
  · exact row_23_0
  · exact row_23_1
  · exact row_23_2
  · exact row_23_3
  · exact row_23_4
  · exact row_23_5
  · exact row_23_6
  · exact row_23_7
  · exact row_23_8
  · exact row_23_9
  · exact row_23_10
  · exact row_23_11
  · exact row_23_12
  · exact row_23_13
  · exact row_23_14
  · exact row_23_15
  · exact row_23_16
  · exact row_23_17
  · exact row_23_18
  · exact row_23_19
  · exact row_23_20
  · exact row_23_21
  · exact row_23_22
  · exact row_23_23
  · exact row_23_24
  · exact row_23_25
  · exact row_23_26
  · exact row_23_27
  · exact row_23_28
  · exact row_23_29
  · exact row_23_30
  · exact row_23_31
  · exact row_23_32
  · exact row_23_33
  · exact row_23_34
  · exact row_23_35
  · exact row_23_36
  · exact row_23_37
  · exact row_23_38
  · exact row_23_39
  · exact row_23_40
  · exact row_23_41
  · exact row_23_42
  · exact row_23_43
  · exact row_23_44

#print axioms check_23
end MO121687.ThreeData
