import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

private theorem row_24_0 :
    checkRow 24 (denominator 24) (weights 24) 0 = true := by
  decide +kernel

private theorem row_24_1 :
    checkRow 24 (denominator 24) (weights 24) 1 = true := by
  decide +kernel

private theorem row_24_2 :
    checkRow 24 (denominator 24) (weights 24) 2 = true := by
  decide +kernel

private theorem row_24_3 :
    checkRow 24 (denominator 24) (weights 24) 3 = true := by
  decide +kernel

private theorem row_24_4 :
    checkRow 24 (denominator 24) (weights 24) 4 = true := by
  decide +kernel

private theorem row_24_5 :
    checkRow 24 (denominator 24) (weights 24) 5 = true := by
  decide +kernel

private theorem row_24_6 :
    checkRow 24 (denominator 24) (weights 24) 6 = true := by
  decide +kernel

private theorem row_24_7 :
    checkRow 24 (denominator 24) (weights 24) 7 = true := by
  decide +kernel

private theorem row_24_8 :
    checkRow 24 (denominator 24) (weights 24) 8 = true := by
  decide +kernel

private theorem row_24_9 :
    checkRow 24 (denominator 24) (weights 24) 9 = true := by
  decide +kernel

private theorem row_24_10 :
    checkRow 24 (denominator 24) (weights 24) 10 = true := by
  decide +kernel

private theorem row_24_11 :
    checkRow 24 (denominator 24) (weights 24) 11 = true := by
  decide +kernel

private theorem row_24_12 :
    checkRow 24 (denominator 24) (weights 24) 12 = true := by
  decide +kernel

private theorem row_24_13 :
    checkRow 24 (denominator 24) (weights 24) 13 = true := by
  decide +kernel

private theorem row_24_14 :
    checkRow 24 (denominator 24) (weights 24) 14 = true := by
  decide +kernel

private theorem row_24_15 :
    checkRow 24 (denominator 24) (weights 24) 15 = true := by
  decide +kernel

private theorem row_24_16 :
    checkRow 24 (denominator 24) (weights 24) 16 = true := by
  decide +kernel

private theorem row_24_17 :
    checkRow 24 (denominator 24) (weights 24) 17 = true := by
  decide +kernel

private theorem row_24_18 :
    checkRow 24 (denominator 24) (weights 24) 18 = true := by
  decide +kernel

private theorem row_24_19 :
    checkRow 24 (denominator 24) (weights 24) 19 = true := by
  decide +kernel

private theorem row_24_20 :
    checkRow 24 (denominator 24) (weights 24) 20 = true := by
  decide +kernel

private theorem row_24_21 :
    checkRow 24 (denominator 24) (weights 24) 21 = true := by
  decide +kernel

private theorem row_24_22 :
    checkRow 24 (denominator 24) (weights 24) 22 = true := by
  decide +kernel

private theorem row_24_23 :
    checkRow 24 (denominator 24) (weights 24) 23 = true := by
  decide +kernel

private theorem row_24_24 :
    checkRow 24 (denominator 24) (weights 24) 24 = true := by
  decide +kernel

private theorem row_24_25 :
    checkRow 24 (denominator 24) (weights 24) 25 = true := by
  decide +kernel

private theorem row_24_26 :
    checkRow 24 (denominator 24) (weights 24) 26 = true := by
  decide +kernel

private theorem row_24_27 :
    checkRow 24 (denominator 24) (weights 24) 27 = true := by
  decide +kernel

private theorem row_24_28 :
    checkRow 24 (denominator 24) (weights 24) 28 = true := by
  decide +kernel

private theorem row_24_29 :
    checkRow 24 (denominator 24) (weights 24) 29 = true := by
  decide +kernel

private theorem row_24_30 :
    checkRow 24 (denominator 24) (weights 24) 30 = true := by
  decide +kernel

private theorem row_24_31 :
    checkRow 24 (denominator 24) (weights 24) 31 = true := by
  decide +kernel

private theorem row_24_32 :
    checkRow 24 (denominator 24) (weights 24) 32 = true := by
  decide +kernel

private theorem row_24_33 :
    checkRow 24 (denominator 24) (weights 24) 33 = true := by
  decide +kernel

private theorem row_24_34 :
    checkRow 24 (denominator 24) (weights 24) 34 = true := by
  decide +kernel

private theorem row_24_35 :
    checkRow 24 (denominator 24) (weights 24) 35 = true := by
  decide +kernel

private theorem row_24_36 :
    checkRow 24 (denominator 24) (weights 24) 36 = true := by
  decide +kernel

private theorem row_24_37 :
    checkRow 24 (denominator 24) (weights 24) 37 = true := by
  decide +kernel

private theorem row_24_38 :
    checkRow 24 (denominator 24) (weights 24) 38 = true := by
  decide +kernel

private theorem row_24_39 :
    checkRow 24 (denominator 24) (weights 24) 39 = true := by
  decide +kernel

private theorem row_24_40 :
    checkRow 24 (denominator 24) (weights 24) 40 = true := by
  decide +kernel

private theorem row_24_41 :
    checkRow 24 (denominator 24) (weights 24) 41 = true := by
  decide +kernel

private theorem row_24_42 :
    checkRow 24 (denominator 24) (weights 24) 42 = true := by
  decide +kernel

private theorem row_24_43 :
    checkRow 24 (denominator 24) (weights 24) 43 = true := by
  decide +kernel

private theorem row_24_44 :
    checkRow 24 (denominator 24) (weights 24) 44 = true := by
  decide +kernel

private theorem row_24_45 :
    checkRow 24 (denominator 24) (weights 24) 45 = true := by
  decide +kernel

private theorem row_24_46 :
    checkRow 24 (denominator 24) (weights 24) 46 = true := by
  decide +kernel

theorem check_24 : check 24 (denominator 24) (weights 24) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 46 := by simpa [degree] using hk
  interval_cases k
  · exact row_24_0
  · exact row_24_1
  · exact row_24_2
  · exact row_24_3
  · exact row_24_4
  · exact row_24_5
  · exact row_24_6
  · exact row_24_7
  · exact row_24_8
  · exact row_24_9
  · exact row_24_10
  · exact row_24_11
  · exact row_24_12
  · exact row_24_13
  · exact row_24_14
  · exact row_24_15
  · exact row_24_16
  · exact row_24_17
  · exact row_24_18
  · exact row_24_19
  · exact row_24_20
  · exact row_24_21
  · exact row_24_22
  · exact row_24_23
  · exact row_24_24
  · exact row_24_25
  · exact row_24_26
  · exact row_24_27
  · exact row_24_28
  · exact row_24_29
  · exact row_24_30
  · exact row_24_31
  · exact row_24_32
  · exact row_24_33
  · exact row_24_34
  · exact row_24_35
  · exact row_24_36
  · exact row_24_37
  · exact row_24_38
  · exact row_24_39
  · exact row_24_40
  · exact row_24_41
  · exact row_24_42
  · exact row_24_43
  · exact row_24_44
  · exact row_24_45
  · exact row_24_46

#print axioms check_24
end MO121687.ThreeData
