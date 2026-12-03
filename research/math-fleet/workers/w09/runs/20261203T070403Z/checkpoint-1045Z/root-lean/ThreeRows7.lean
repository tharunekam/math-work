import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

private theorem row_7_0 :
    checkRow 7 (denominator 7) (weights 7) 0 = true := by
  decide +kernel

private theorem row_7_1 :
    checkRow 7 (denominator 7) (weights 7) 1 = true := by
  decide +kernel

private theorem row_7_2 :
    checkRow 7 (denominator 7) (weights 7) 2 = true := by
  decide +kernel

private theorem row_7_3 :
    checkRow 7 (denominator 7) (weights 7) 3 = true := by
  decide +kernel

private theorem row_7_4 :
    checkRow 7 (denominator 7) (weights 7) 4 = true := by
  decide +kernel

private theorem row_7_5 :
    checkRow 7 (denominator 7) (weights 7) 5 = true := by
  decide +kernel

private theorem row_7_6 :
    checkRow 7 (denominator 7) (weights 7) 6 = true := by
  decide +kernel

private theorem row_7_7 :
    checkRow 7 (denominator 7) (weights 7) 7 = true := by
  decide +kernel

private theorem row_7_8 :
    checkRow 7 (denominator 7) (weights 7) 8 = true := by
  decide +kernel

private theorem row_7_9 :
    checkRow 7 (denominator 7) (weights 7) 9 = true := by
  decide +kernel

private theorem row_7_10 :
    checkRow 7 (denominator 7) (weights 7) 10 = true := by
  decide +kernel

private theorem row_7_11 :
    checkRow 7 (denominator 7) (weights 7) 11 = true := by
  decide +kernel

private theorem row_7_12 :
    checkRow 7 (denominator 7) (weights 7) 12 = true := by
  decide +kernel

theorem check_7 : check 7 (denominator 7) (weights 7) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 12 := by simpa [degree] using hk
  interval_cases k
  · exact row_7_0
  · exact row_7_1
  · exact row_7_2
  · exact row_7_3
  · exact row_7_4
  · exact row_7_5
  · exact row_7_6
  · exact row_7_7
  · exact row_7_8
  · exact row_7_9
  · exact row_7_10
  · exact row_7_11
  · exact row_7_12

#print axioms check_7
end MO121687.ThreeData
