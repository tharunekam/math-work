import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

private theorem row_12_0 :
    checkRow 12 (denominator 12) (weights 12) 0 = true := by
  decide +kernel

private theorem row_12_1 :
    checkRow 12 (denominator 12) (weights 12) 1 = true := by
  decide +kernel

private theorem row_12_2 :
    checkRow 12 (denominator 12) (weights 12) 2 = true := by
  decide +kernel

private theorem row_12_3 :
    checkRow 12 (denominator 12) (weights 12) 3 = true := by
  decide +kernel

private theorem row_12_4 :
    checkRow 12 (denominator 12) (weights 12) 4 = true := by
  decide +kernel

private theorem row_12_5 :
    checkRow 12 (denominator 12) (weights 12) 5 = true := by
  decide +kernel

private theorem row_12_6 :
    checkRow 12 (denominator 12) (weights 12) 6 = true := by
  decide +kernel

private theorem row_12_7 :
    checkRow 12 (denominator 12) (weights 12) 7 = true := by
  decide +kernel

private theorem row_12_8 :
    checkRow 12 (denominator 12) (weights 12) 8 = true := by
  decide +kernel

private theorem row_12_9 :
    checkRow 12 (denominator 12) (weights 12) 9 = true := by
  decide +kernel

private theorem row_12_10 :
    checkRow 12 (denominator 12) (weights 12) 10 = true := by
  decide +kernel

private theorem row_12_11 :
    checkRow 12 (denominator 12) (weights 12) 11 = true := by
  decide +kernel

private theorem row_12_12 :
    checkRow 12 (denominator 12) (weights 12) 12 = true := by
  decide +kernel

private theorem row_12_13 :
    checkRow 12 (denominator 12) (weights 12) 13 = true := by
  decide +kernel

private theorem row_12_14 :
    checkRow 12 (denominator 12) (weights 12) 14 = true := by
  decide +kernel

private theorem row_12_15 :
    checkRow 12 (denominator 12) (weights 12) 15 = true := by
  decide +kernel

private theorem row_12_16 :
    checkRow 12 (denominator 12) (weights 12) 16 = true := by
  decide +kernel

private theorem row_12_17 :
    checkRow 12 (denominator 12) (weights 12) 17 = true := by
  decide +kernel

private theorem row_12_18 :
    checkRow 12 (denominator 12) (weights 12) 18 = true := by
  decide +kernel

private theorem row_12_19 :
    checkRow 12 (denominator 12) (weights 12) 19 = true := by
  decide +kernel

private theorem row_12_20 :
    checkRow 12 (denominator 12) (weights 12) 20 = true := by
  decide +kernel

private theorem row_12_21 :
    checkRow 12 (denominator 12) (weights 12) 21 = true := by
  decide +kernel

private theorem row_12_22 :
    checkRow 12 (denominator 12) (weights 12) 22 = true := by
  decide +kernel

theorem check_12 : check 12 (denominator 12) (weights 12) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 22 := by simpa [degree] using hk
  interval_cases k
  · exact row_12_0
  · exact row_12_1
  · exact row_12_2
  · exact row_12_3
  · exact row_12_4
  · exact row_12_5
  · exact row_12_6
  · exact row_12_7
  · exact row_12_8
  · exact row_12_9
  · exact row_12_10
  · exact row_12_11
  · exact row_12_12
  · exact row_12_13
  · exact row_12_14
  · exact row_12_15
  · exact row_12_16
  · exact row_12_17
  · exact row_12_18
  · exact row_12_19
  · exact row_12_20
  · exact row_12_21
  · exact row_12_22

#print axioms check_12
end MO121687.ThreeData
