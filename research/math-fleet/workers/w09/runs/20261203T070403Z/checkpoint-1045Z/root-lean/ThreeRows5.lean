import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

private theorem row_5_0 :
    checkRow 5 (denominator 5) (weights 5) 0 = true := by
  decide +kernel

private theorem row_5_1 :
    checkRow 5 (denominator 5) (weights 5) 1 = true := by
  decide +kernel

private theorem row_5_2 :
    checkRow 5 (denominator 5) (weights 5) 2 = true := by
  decide +kernel

private theorem row_5_3 :
    checkRow 5 (denominator 5) (weights 5) 3 = true := by
  decide +kernel

private theorem row_5_4 :
    checkRow 5 (denominator 5) (weights 5) 4 = true := by
  decide +kernel

private theorem row_5_5 :
    checkRow 5 (denominator 5) (weights 5) 5 = true := by
  decide +kernel

private theorem row_5_6 :
    checkRow 5 (denominator 5) (weights 5) 6 = true := by
  decide +kernel

private theorem row_5_7 :
    checkRow 5 (denominator 5) (weights 5) 7 = true := by
  decide +kernel

private theorem row_5_8 :
    checkRow 5 (denominator 5) (weights 5) 8 = true := by
  decide +kernel

theorem check_5 : check 5 (denominator 5) (weights 5) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 8 := by simpa [degree] using hk
  interval_cases k
  · exact row_5_0
  · exact row_5_1
  · exact row_5_2
  · exact row_5_3
  · exact row_5_4
  · exact row_5_5
  · exact row_5_6
  · exact row_5_7
  · exact row_5_8

#print axioms check_5
end MO121687.ThreeData
