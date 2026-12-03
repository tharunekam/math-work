import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

private theorem row_20_0 :
    checkRow 20 (denominator 20) (weights 20) 0 = true := by
  decide +kernel

private theorem row_20_1 :
    checkRow 20 (denominator 20) (weights 20) 1 = true := by
  decide +kernel

private theorem row_20_2 :
    checkRow 20 (denominator 20) (weights 20) 2 = true := by
  decide +kernel

private theorem row_20_3 :
    checkRow 20 (denominator 20) (weights 20) 3 = true := by
  decide +kernel

private theorem row_20_4 :
    checkRow 20 (denominator 20) (weights 20) 4 = true := by
  decide +kernel

private theorem row_20_5 :
    checkRow 20 (denominator 20) (weights 20) 5 = true := by
  decide +kernel

private theorem row_20_6 :
    checkRow 20 (denominator 20) (weights 20) 6 = true := by
  decide +kernel

private theorem row_20_7 :
    checkRow 20 (denominator 20) (weights 20) 7 = true := by
  decide +kernel

private theorem row_20_8 :
    checkRow 20 (denominator 20) (weights 20) 8 = true := by
  decide +kernel

private theorem row_20_9 :
    checkRow 20 (denominator 20) (weights 20) 9 = true := by
  decide +kernel

private theorem row_20_10 :
    checkRow 20 (denominator 20) (weights 20) 10 = true := by
  decide +kernel

private theorem row_20_11 :
    checkRow 20 (denominator 20) (weights 20) 11 = true := by
  decide +kernel

private theorem row_20_12 :
    checkRow 20 (denominator 20) (weights 20) 12 = true := by
  decide +kernel

private theorem row_20_13 :
    checkRow 20 (denominator 20) (weights 20) 13 = true := by
  decide +kernel

private theorem row_20_14 :
    checkRow 20 (denominator 20) (weights 20) 14 = true := by
  decide +kernel

private theorem row_20_15 :
    checkRow 20 (denominator 20) (weights 20) 15 = true := by
  decide +kernel

private theorem row_20_16 :
    checkRow 20 (denominator 20) (weights 20) 16 = true := by
  decide +kernel

private theorem row_20_17 :
    checkRow 20 (denominator 20) (weights 20) 17 = true := by
  decide +kernel

private theorem row_20_18 :
    checkRow 20 (denominator 20) (weights 20) 18 = true := by
  decide +kernel

private theorem row_20_19 :
    checkRow 20 (denominator 20) (weights 20) 19 = true := by
  decide +kernel

private theorem row_20_20 :
    checkRow 20 (denominator 20) (weights 20) 20 = true := by
  decide +kernel

private theorem row_20_21 :
    checkRow 20 (denominator 20) (weights 20) 21 = true := by
  decide +kernel

private theorem row_20_22 :
    checkRow 20 (denominator 20) (weights 20) 22 = true := by
  decide +kernel

private theorem row_20_23 :
    checkRow 20 (denominator 20) (weights 20) 23 = true := by
  decide +kernel

private theorem row_20_24 :
    checkRow 20 (denominator 20) (weights 20) 24 = true := by
  decide +kernel

private theorem row_20_25 :
    checkRow 20 (denominator 20) (weights 20) 25 = true := by
  decide +kernel

private theorem row_20_26 :
    checkRow 20 (denominator 20) (weights 20) 26 = true := by
  decide +kernel

private theorem row_20_27 :
    checkRow 20 (denominator 20) (weights 20) 27 = true := by
  decide +kernel

private theorem row_20_28 :
    checkRow 20 (denominator 20) (weights 20) 28 = true := by
  decide +kernel

private theorem row_20_29 :
    checkRow 20 (denominator 20) (weights 20) 29 = true := by
  decide +kernel

private theorem row_20_30 :
    checkRow 20 (denominator 20) (weights 20) 30 = true := by
  decide +kernel

private theorem row_20_31 :
    checkRow 20 (denominator 20) (weights 20) 31 = true := by
  decide +kernel

private theorem row_20_32 :
    checkRow 20 (denominator 20) (weights 20) 32 = true := by
  decide +kernel

private theorem row_20_33 :
    checkRow 20 (denominator 20) (weights 20) 33 = true := by
  decide +kernel

private theorem row_20_34 :
    checkRow 20 (denominator 20) (weights 20) 34 = true := by
  decide +kernel

private theorem row_20_35 :
    checkRow 20 (denominator 20) (weights 20) 35 = true := by
  decide +kernel

private theorem row_20_36 :
    checkRow 20 (denominator 20) (weights 20) 36 = true := by
  decide +kernel

private theorem row_20_37 :
    checkRow 20 (denominator 20) (weights 20) 37 = true := by
  decide +kernel

private theorem row_20_38 :
    checkRow 20 (denominator 20) (weights 20) 38 = true := by
  decide +kernel

theorem check_20 : check 20 (denominator 20) (weights 20) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 38 := by simpa [degree] using hk
  interval_cases k
  · exact row_20_0
  · exact row_20_1
  · exact row_20_2
  · exact row_20_3
  · exact row_20_4
  · exact row_20_5
  · exact row_20_6
  · exact row_20_7
  · exact row_20_8
  · exact row_20_9
  · exact row_20_10
  · exact row_20_11
  · exact row_20_12
  · exact row_20_13
  · exact row_20_14
  · exact row_20_15
  · exact row_20_16
  · exact row_20_17
  · exact row_20_18
  · exact row_20_19
  · exact row_20_20
  · exact row_20_21
  · exact row_20_22
  · exact row_20_23
  · exact row_20_24
  · exact row_20_25
  · exact row_20_26
  · exact row_20_27
  · exact row_20_28
  · exact row_20_29
  · exact row_20_30
  · exact row_20_31
  · exact row_20_32
  · exact row_20_33
  · exact row_20_34
  · exact row_20_35
  · exact row_20_36
  · exact row_20_37
  · exact row_20_38

#print axioms check_20
end MO121687.ThreeData
