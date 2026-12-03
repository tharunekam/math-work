import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

private theorem row_17_0 :
    checkRow 17 (denominator 17) (weights 17) 0 = true := by
  decide +kernel

private theorem row_17_1 :
    checkRow 17 (denominator 17) (weights 17) 1 = true := by
  decide +kernel

private theorem row_17_2 :
    checkRow 17 (denominator 17) (weights 17) 2 = true := by
  decide +kernel

private theorem row_17_3 :
    checkRow 17 (denominator 17) (weights 17) 3 = true := by
  decide +kernel

private theorem row_17_4 :
    checkRow 17 (denominator 17) (weights 17) 4 = true := by
  decide +kernel

private theorem row_17_5 :
    checkRow 17 (denominator 17) (weights 17) 5 = true := by
  decide +kernel

private theorem row_17_6 :
    checkRow 17 (denominator 17) (weights 17) 6 = true := by
  decide +kernel

private theorem row_17_7 :
    checkRow 17 (denominator 17) (weights 17) 7 = true := by
  decide +kernel

private theorem row_17_8 :
    checkRow 17 (denominator 17) (weights 17) 8 = true := by
  decide +kernel

private theorem row_17_9 :
    checkRow 17 (denominator 17) (weights 17) 9 = true := by
  decide +kernel

private theorem row_17_10 :
    checkRow 17 (denominator 17) (weights 17) 10 = true := by
  decide +kernel

private theorem row_17_11 :
    checkRow 17 (denominator 17) (weights 17) 11 = true := by
  decide +kernel

private theorem row_17_12 :
    checkRow 17 (denominator 17) (weights 17) 12 = true := by
  decide +kernel

private theorem row_17_13 :
    checkRow 17 (denominator 17) (weights 17) 13 = true := by
  decide +kernel

private theorem row_17_14 :
    checkRow 17 (denominator 17) (weights 17) 14 = true := by
  decide +kernel

private theorem row_17_15 :
    checkRow 17 (denominator 17) (weights 17) 15 = true := by
  decide +kernel

private theorem row_17_16 :
    checkRow 17 (denominator 17) (weights 17) 16 = true := by
  decide +kernel

private theorem row_17_17 :
    checkRow 17 (denominator 17) (weights 17) 17 = true := by
  decide +kernel

private theorem row_17_18 :
    checkRow 17 (denominator 17) (weights 17) 18 = true := by
  decide +kernel

private theorem row_17_19 :
    checkRow 17 (denominator 17) (weights 17) 19 = true := by
  decide +kernel

private theorem row_17_20 :
    checkRow 17 (denominator 17) (weights 17) 20 = true := by
  decide +kernel

private theorem row_17_21 :
    checkRow 17 (denominator 17) (weights 17) 21 = true := by
  decide +kernel

private theorem row_17_22 :
    checkRow 17 (denominator 17) (weights 17) 22 = true := by
  decide +kernel

private theorem row_17_23 :
    checkRow 17 (denominator 17) (weights 17) 23 = true := by
  decide +kernel

private theorem row_17_24 :
    checkRow 17 (denominator 17) (weights 17) 24 = true := by
  decide +kernel

private theorem row_17_25 :
    checkRow 17 (denominator 17) (weights 17) 25 = true := by
  decide +kernel

private theorem row_17_26 :
    checkRow 17 (denominator 17) (weights 17) 26 = true := by
  decide +kernel

private theorem row_17_27 :
    checkRow 17 (denominator 17) (weights 17) 27 = true := by
  decide +kernel

private theorem row_17_28 :
    checkRow 17 (denominator 17) (weights 17) 28 = true := by
  decide +kernel

private theorem row_17_29 :
    checkRow 17 (denominator 17) (weights 17) 29 = true := by
  decide +kernel

private theorem row_17_30 :
    checkRow 17 (denominator 17) (weights 17) 30 = true := by
  decide +kernel

private theorem row_17_31 :
    checkRow 17 (denominator 17) (weights 17) 31 = true := by
  decide +kernel

private theorem row_17_32 :
    checkRow 17 (denominator 17) (weights 17) 32 = true := by
  decide +kernel

theorem check_17 : check 17 (denominator 17) (weights 17) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 32 := by simpa [degree] using hk
  interval_cases k
  · exact row_17_0
  · exact row_17_1
  · exact row_17_2
  · exact row_17_3
  · exact row_17_4
  · exact row_17_5
  · exact row_17_6
  · exact row_17_7
  · exact row_17_8
  · exact row_17_9
  · exact row_17_10
  · exact row_17_11
  · exact row_17_12
  · exact row_17_13
  · exact row_17_14
  · exact row_17_15
  · exact row_17_16
  · exact row_17_17
  · exact row_17_18
  · exact row_17_19
  · exact row_17_20
  · exact row_17_21
  · exact row_17_22
  · exact row_17_23
  · exact row_17_24
  · exact row_17_25
  · exact row_17_26
  · exact row_17_27
  · exact row_17_28
  · exact row_17_29
  · exact row_17_30
  · exact row_17_31
  · exact row_17_32

#print axioms check_17
end MO121687.ThreeData
