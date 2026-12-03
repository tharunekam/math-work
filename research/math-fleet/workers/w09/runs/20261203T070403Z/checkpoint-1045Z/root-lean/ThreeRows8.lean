import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

private theorem row_8_0 :
    checkRow 8 (denominator 8) (weights 8) 0 = true := by
  decide +kernel

private theorem row_8_1 :
    checkRow 8 (denominator 8) (weights 8) 1 = true := by
  decide +kernel

private theorem row_8_2 :
    checkRow 8 (denominator 8) (weights 8) 2 = true := by
  decide +kernel

private theorem row_8_3 :
    checkRow 8 (denominator 8) (weights 8) 3 = true := by
  decide +kernel

private theorem row_8_4 :
    checkRow 8 (denominator 8) (weights 8) 4 = true := by
  decide +kernel

private theorem row_8_5 :
    checkRow 8 (denominator 8) (weights 8) 5 = true := by
  decide +kernel

private theorem row_8_6 :
    checkRow 8 (denominator 8) (weights 8) 6 = true := by
  decide +kernel

private theorem row_8_7 :
    checkRow 8 (denominator 8) (weights 8) 7 = true := by
  decide +kernel

private theorem row_8_8 :
    checkRow 8 (denominator 8) (weights 8) 8 = true := by
  decide +kernel

private theorem row_8_9 :
    checkRow 8 (denominator 8) (weights 8) 9 = true := by
  decide +kernel

private theorem row_8_10 :
    checkRow 8 (denominator 8) (weights 8) 10 = true := by
  decide +kernel

private theorem row_8_11 :
    checkRow 8 (denominator 8) (weights 8) 11 = true := by
  decide +kernel

private theorem row_8_12 :
    checkRow 8 (denominator 8) (weights 8) 12 = true := by
  decide +kernel

private theorem row_8_13 :
    checkRow 8 (denominator 8) (weights 8) 13 = true := by
  decide +kernel

private theorem row_8_14 :
    checkRow 8 (denominator 8) (weights 8) 14 = true := by
  decide +kernel

theorem check_8 : check 8 (denominator 8) (weights 8) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 14 := by simpa [degree] using hk
  interval_cases k
  · exact row_8_0
  · exact row_8_1
  · exact row_8_2
  · exact row_8_3
  · exact row_8_4
  · exact row_8_5
  · exact row_8_6
  · exact row_8_7
  · exact row_8_8
  · exact row_8_9
  · exact row_8_10
  · exact row_8_11
  · exact row_8_12
  · exact row_8_13
  · exact row_8_14

#print axioms check_8
end MO121687.ThreeData
