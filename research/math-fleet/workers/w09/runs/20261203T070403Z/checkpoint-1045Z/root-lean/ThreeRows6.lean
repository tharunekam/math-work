import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

private theorem row_6_0 :
    checkRow 6 (denominator 6) (weights 6) 0 = true := by
  decide +kernel

private theorem row_6_1 :
    checkRow 6 (denominator 6) (weights 6) 1 = true := by
  decide +kernel

private theorem row_6_2 :
    checkRow 6 (denominator 6) (weights 6) 2 = true := by
  decide +kernel

private theorem row_6_3 :
    checkRow 6 (denominator 6) (weights 6) 3 = true := by
  decide +kernel

private theorem row_6_4 :
    checkRow 6 (denominator 6) (weights 6) 4 = true := by
  decide +kernel

private theorem row_6_5 :
    checkRow 6 (denominator 6) (weights 6) 5 = true := by
  decide +kernel

private theorem row_6_6 :
    checkRow 6 (denominator 6) (weights 6) 6 = true := by
  decide +kernel

private theorem row_6_7 :
    checkRow 6 (denominator 6) (weights 6) 7 = true := by
  decide +kernel

private theorem row_6_8 :
    checkRow 6 (denominator 6) (weights 6) 8 = true := by
  decide +kernel

private theorem row_6_9 :
    checkRow 6 (denominator 6) (weights 6) 9 = true := by
  decide +kernel

private theorem row_6_10 :
    checkRow 6 (denominator 6) (weights 6) 10 = true := by
  decide +kernel

theorem check_6 : check 6 (denominator 6) (weights 6) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 10 := by simpa [degree] using hk
  interval_cases k
  · exact row_6_0
  · exact row_6_1
  · exact row_6_2
  · exact row_6_3
  · exact row_6_4
  · exact row_6_5
  · exact row_6_6
  · exact row_6_7
  · exact row_6_8
  · exact row_6_9
  · exact row_6_10

#print axioms check_6
end MO121687.ThreeData
