import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

private theorem row_19_0 :
    checkRow 19 (denominator 19) (weights 19) 0 = true := by
  decide +kernel

private theorem row_19_1 :
    checkRow 19 (denominator 19) (weights 19) 1 = true := by
  decide +kernel

private theorem row_19_2 :
    checkRow 19 (denominator 19) (weights 19) 2 = true := by
  decide +kernel

private theorem row_19_3 :
    checkRow 19 (denominator 19) (weights 19) 3 = true := by
  decide +kernel

private theorem row_19_4 :
    checkRow 19 (denominator 19) (weights 19) 4 = true := by
  decide +kernel

private theorem row_19_5 :
    checkRow 19 (denominator 19) (weights 19) 5 = true := by
  decide +kernel

private theorem row_19_6 :
    checkRow 19 (denominator 19) (weights 19) 6 = true := by
  decide +kernel

private theorem row_19_7 :
    checkRow 19 (denominator 19) (weights 19) 7 = true := by
  decide +kernel

private theorem row_19_8 :
    checkRow 19 (denominator 19) (weights 19) 8 = true := by
  decide +kernel

private theorem row_19_9 :
    checkRow 19 (denominator 19) (weights 19) 9 = true := by
  decide +kernel

private theorem row_19_10 :
    checkRow 19 (denominator 19) (weights 19) 10 = true := by
  decide +kernel

private theorem row_19_11 :
    checkRow 19 (denominator 19) (weights 19) 11 = true := by
  decide +kernel

private theorem row_19_12 :
    checkRow 19 (denominator 19) (weights 19) 12 = true := by
  decide +kernel

private theorem row_19_13 :
    checkRow 19 (denominator 19) (weights 19) 13 = true := by
  decide +kernel

private theorem row_19_14 :
    checkRow 19 (denominator 19) (weights 19) 14 = true := by
  decide +kernel

private theorem row_19_15 :
    checkRow 19 (denominator 19) (weights 19) 15 = true := by
  decide +kernel

private theorem row_19_16 :
    checkRow 19 (denominator 19) (weights 19) 16 = true := by
  decide +kernel

private theorem row_19_17 :
    checkRow 19 (denominator 19) (weights 19) 17 = true := by
  decide +kernel

private theorem row_19_18 :
    checkRow 19 (denominator 19) (weights 19) 18 = true := by
  decide +kernel

private theorem row_19_19 :
    checkRow 19 (denominator 19) (weights 19) 19 = true := by
  decide +kernel

private theorem row_19_20 :
    checkRow 19 (denominator 19) (weights 19) 20 = true := by
  decide +kernel

private theorem row_19_21 :
    checkRow 19 (denominator 19) (weights 19) 21 = true := by
  decide +kernel

private theorem row_19_22 :
    checkRow 19 (denominator 19) (weights 19) 22 = true := by
  decide +kernel

private theorem row_19_23 :
    checkRow 19 (denominator 19) (weights 19) 23 = true := by
  decide +kernel

private theorem row_19_24 :
    checkRow 19 (denominator 19) (weights 19) 24 = true := by
  decide +kernel

private theorem row_19_25 :
    checkRow 19 (denominator 19) (weights 19) 25 = true := by
  decide +kernel

private theorem row_19_26 :
    checkRow 19 (denominator 19) (weights 19) 26 = true := by
  decide +kernel

private theorem row_19_27 :
    checkRow 19 (denominator 19) (weights 19) 27 = true := by
  decide +kernel

private theorem row_19_28 :
    checkRow 19 (denominator 19) (weights 19) 28 = true := by
  decide +kernel

private theorem row_19_29 :
    checkRow 19 (denominator 19) (weights 19) 29 = true := by
  decide +kernel

private theorem row_19_30 :
    checkRow 19 (denominator 19) (weights 19) 30 = true := by
  decide +kernel

private theorem row_19_31 :
    checkRow 19 (denominator 19) (weights 19) 31 = true := by
  decide +kernel

private theorem row_19_32 :
    checkRow 19 (denominator 19) (weights 19) 32 = true := by
  decide +kernel

private theorem row_19_33 :
    checkRow 19 (denominator 19) (weights 19) 33 = true := by
  decide +kernel

private theorem row_19_34 :
    checkRow 19 (denominator 19) (weights 19) 34 = true := by
  decide +kernel

private theorem row_19_35 :
    checkRow 19 (denominator 19) (weights 19) 35 = true := by
  decide +kernel

private theorem row_19_36 :
    checkRow 19 (denominator 19) (weights 19) 36 = true := by
  decide +kernel

theorem check_19 : check 19 (denominator 19) (weights 19) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 36 := by simpa [degree] using hk
  interval_cases k
  · exact row_19_0
  · exact row_19_1
  · exact row_19_2
  · exact row_19_3
  · exact row_19_4
  · exact row_19_5
  · exact row_19_6
  · exact row_19_7
  · exact row_19_8
  · exact row_19_9
  · exact row_19_10
  · exact row_19_11
  · exact row_19_12
  · exact row_19_13
  · exact row_19_14
  · exact row_19_15
  · exact row_19_16
  · exact row_19_17
  · exact row_19_18
  · exact row_19_19
  · exact row_19_20
  · exact row_19_21
  · exact row_19_22
  · exact row_19_23
  · exact row_19_24
  · exact row_19_25
  · exact row_19_26
  · exact row_19_27
  · exact row_19_28
  · exact row_19_29
  · exact row_19_30
  · exact row_19_31
  · exact row_19_32
  · exact row_19_33
  · exact row_19_34
  · exact row_19_35
  · exact row_19_36

#print axioms check_19
end MO121687.ThreeData
