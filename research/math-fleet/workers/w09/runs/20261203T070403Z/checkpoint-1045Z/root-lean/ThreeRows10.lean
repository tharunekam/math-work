import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

private theorem row_10_0 :
    checkRow 10 (denominator 10) (weights 10) 0 = true := by
  decide +kernel

private theorem row_10_1 :
    checkRow 10 (denominator 10) (weights 10) 1 = true := by
  decide +kernel

private theorem row_10_2 :
    checkRow 10 (denominator 10) (weights 10) 2 = true := by
  decide +kernel

private theorem row_10_3 :
    checkRow 10 (denominator 10) (weights 10) 3 = true := by
  decide +kernel

private theorem row_10_4 :
    checkRow 10 (denominator 10) (weights 10) 4 = true := by
  decide +kernel

private theorem row_10_5 :
    checkRow 10 (denominator 10) (weights 10) 5 = true := by
  decide +kernel

private theorem row_10_6 :
    checkRow 10 (denominator 10) (weights 10) 6 = true := by
  decide +kernel

private theorem row_10_7 :
    checkRow 10 (denominator 10) (weights 10) 7 = true := by
  decide +kernel

private theorem row_10_8 :
    checkRow 10 (denominator 10) (weights 10) 8 = true := by
  decide +kernel

private theorem row_10_9 :
    checkRow 10 (denominator 10) (weights 10) 9 = true := by
  decide +kernel

private theorem row_10_10 :
    checkRow 10 (denominator 10) (weights 10) 10 = true := by
  decide +kernel

private theorem row_10_11 :
    checkRow 10 (denominator 10) (weights 10) 11 = true := by
  decide +kernel

private theorem row_10_12 :
    checkRow 10 (denominator 10) (weights 10) 12 = true := by
  decide +kernel

private theorem row_10_13 :
    checkRow 10 (denominator 10) (weights 10) 13 = true := by
  decide +kernel

private theorem row_10_14 :
    checkRow 10 (denominator 10) (weights 10) 14 = true := by
  decide +kernel

private theorem row_10_15 :
    checkRow 10 (denominator 10) (weights 10) 15 = true := by
  decide +kernel

private theorem row_10_16 :
    checkRow 10 (denominator 10) (weights 10) 16 = true := by
  decide +kernel

private theorem row_10_17 :
    checkRow 10 (denominator 10) (weights 10) 17 = true := by
  decide +kernel

private theorem row_10_18 :
    checkRow 10 (denominator 10) (weights 10) 18 = true := by
  decide +kernel

theorem check_10 : check 10 (denominator 10) (weights 10) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 18 := by simpa [degree] using hk
  interval_cases k
  · exact row_10_0
  · exact row_10_1
  · exact row_10_2
  · exact row_10_3
  · exact row_10_4
  · exact row_10_5
  · exact row_10_6
  · exact row_10_7
  · exact row_10_8
  · exact row_10_9
  · exact row_10_10
  · exact row_10_11
  · exact row_10_12
  · exact row_10_13
  · exact row_10_14
  · exact row_10_15
  · exact row_10_16
  · exact row_10_17
  · exact row_10_18

#print axioms check_10
end MO121687.ThreeData
