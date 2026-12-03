import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

private theorem row_9_0 :
    checkRow 9 (denominator 9) (weights 9) 0 = true := by
  decide +kernel

private theorem row_9_1 :
    checkRow 9 (denominator 9) (weights 9) 1 = true := by
  decide +kernel

private theorem row_9_2 :
    checkRow 9 (denominator 9) (weights 9) 2 = true := by
  decide +kernel

private theorem row_9_3 :
    checkRow 9 (denominator 9) (weights 9) 3 = true := by
  decide +kernel

private theorem row_9_4 :
    checkRow 9 (denominator 9) (weights 9) 4 = true := by
  decide +kernel

private theorem row_9_5 :
    checkRow 9 (denominator 9) (weights 9) 5 = true := by
  decide +kernel

private theorem row_9_6 :
    checkRow 9 (denominator 9) (weights 9) 6 = true := by
  decide +kernel

private theorem row_9_7 :
    checkRow 9 (denominator 9) (weights 9) 7 = true := by
  decide +kernel

private theorem row_9_8 :
    checkRow 9 (denominator 9) (weights 9) 8 = true := by
  decide +kernel

private theorem row_9_9 :
    checkRow 9 (denominator 9) (weights 9) 9 = true := by
  decide +kernel

private theorem row_9_10 :
    checkRow 9 (denominator 9) (weights 9) 10 = true := by
  decide +kernel

private theorem row_9_11 :
    checkRow 9 (denominator 9) (weights 9) 11 = true := by
  decide +kernel

private theorem row_9_12 :
    checkRow 9 (denominator 9) (weights 9) 12 = true := by
  decide +kernel

private theorem row_9_13 :
    checkRow 9 (denominator 9) (weights 9) 13 = true := by
  decide +kernel

private theorem row_9_14 :
    checkRow 9 (denominator 9) (weights 9) 14 = true := by
  decide +kernel

private theorem row_9_15 :
    checkRow 9 (denominator 9) (weights 9) 15 = true := by
  decide +kernel

private theorem row_9_16 :
    checkRow 9 (denominator 9) (weights 9) 16 = true := by
  decide +kernel

theorem check_9 : check 9 (denominator 9) (weights 9) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 16 := by simpa [degree] using hk
  interval_cases k
  · exact row_9_0
  · exact row_9_1
  · exact row_9_2
  · exact row_9_3
  · exact row_9_4
  · exact row_9_5
  · exact row_9_6
  · exact row_9_7
  · exact row_9_8
  · exact row_9_9
  · exact row_9_10
  · exact row_9_11
  · exact row_9_12
  · exact row_9_13
  · exact row_9_14
  · exact row_9_15
  · exact row_9_16

#print axioms check_9
end MO121687.ThreeData
