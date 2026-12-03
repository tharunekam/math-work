import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

private theorem row_13_0 :
    checkRow 13 (denominator 13) (weights 13) 0 = true := by
  decide +kernel

private theorem row_13_1 :
    checkRow 13 (denominator 13) (weights 13) 1 = true := by
  decide +kernel

private theorem row_13_2 :
    checkRow 13 (denominator 13) (weights 13) 2 = true := by
  decide +kernel

private theorem row_13_3 :
    checkRow 13 (denominator 13) (weights 13) 3 = true := by
  decide +kernel

private theorem row_13_4 :
    checkRow 13 (denominator 13) (weights 13) 4 = true := by
  decide +kernel

private theorem row_13_5 :
    checkRow 13 (denominator 13) (weights 13) 5 = true := by
  decide +kernel

private theorem row_13_6 :
    checkRow 13 (denominator 13) (weights 13) 6 = true := by
  decide +kernel

private theorem row_13_7 :
    checkRow 13 (denominator 13) (weights 13) 7 = true := by
  decide +kernel

private theorem row_13_8 :
    checkRow 13 (denominator 13) (weights 13) 8 = true := by
  decide +kernel

private theorem row_13_9 :
    checkRow 13 (denominator 13) (weights 13) 9 = true := by
  decide +kernel

private theorem row_13_10 :
    checkRow 13 (denominator 13) (weights 13) 10 = true := by
  decide +kernel

private theorem row_13_11 :
    checkRow 13 (denominator 13) (weights 13) 11 = true := by
  decide +kernel

private theorem row_13_12 :
    checkRow 13 (denominator 13) (weights 13) 12 = true := by
  decide +kernel

private theorem row_13_13 :
    checkRow 13 (denominator 13) (weights 13) 13 = true := by
  decide +kernel

private theorem row_13_14 :
    checkRow 13 (denominator 13) (weights 13) 14 = true := by
  decide +kernel

private theorem row_13_15 :
    checkRow 13 (denominator 13) (weights 13) 15 = true := by
  decide +kernel

private theorem row_13_16 :
    checkRow 13 (denominator 13) (weights 13) 16 = true := by
  decide +kernel

private theorem row_13_17 :
    checkRow 13 (denominator 13) (weights 13) 17 = true := by
  decide +kernel

private theorem row_13_18 :
    checkRow 13 (denominator 13) (weights 13) 18 = true := by
  decide +kernel

private theorem row_13_19 :
    checkRow 13 (denominator 13) (weights 13) 19 = true := by
  decide +kernel

private theorem row_13_20 :
    checkRow 13 (denominator 13) (weights 13) 20 = true := by
  decide +kernel

private theorem row_13_21 :
    checkRow 13 (denominator 13) (weights 13) 21 = true := by
  decide +kernel

private theorem row_13_22 :
    checkRow 13 (denominator 13) (weights 13) 22 = true := by
  decide +kernel

private theorem row_13_23 :
    checkRow 13 (denominator 13) (weights 13) 23 = true := by
  decide +kernel

private theorem row_13_24 :
    checkRow 13 (denominator 13) (weights 13) 24 = true := by
  decide +kernel

theorem check_13 : check 13 (denominator 13) (weights 13) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 24 := by simpa [degree] using hk
  interval_cases k
  · exact row_13_0
  · exact row_13_1
  · exact row_13_2
  · exact row_13_3
  · exact row_13_4
  · exact row_13_5
  · exact row_13_6
  · exact row_13_7
  · exact row_13_8
  · exact row_13_9
  · exact row_13_10
  · exact row_13_11
  · exact row_13_12
  · exact row_13_13
  · exact row_13_14
  · exact row_13_15
  · exact row_13_16
  · exact row_13_17
  · exact row_13_18
  · exact row_13_19
  · exact row_13_20
  · exact row_13_21
  · exact row_13_22
  · exact row_13_23
  · exact row_13_24

#print axioms check_13
end MO121687.ThreeData
