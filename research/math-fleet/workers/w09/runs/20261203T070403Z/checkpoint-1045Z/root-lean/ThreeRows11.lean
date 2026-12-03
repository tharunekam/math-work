import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

private theorem row_11_0 :
    checkRow 11 (denominator 11) (weights 11) 0 = true := by
  decide +kernel

private theorem row_11_1 :
    checkRow 11 (denominator 11) (weights 11) 1 = true := by
  decide +kernel

private theorem row_11_2 :
    checkRow 11 (denominator 11) (weights 11) 2 = true := by
  decide +kernel

private theorem row_11_3 :
    checkRow 11 (denominator 11) (weights 11) 3 = true := by
  decide +kernel

private theorem row_11_4 :
    checkRow 11 (denominator 11) (weights 11) 4 = true := by
  decide +kernel

private theorem row_11_5 :
    checkRow 11 (denominator 11) (weights 11) 5 = true := by
  decide +kernel

private theorem row_11_6 :
    checkRow 11 (denominator 11) (weights 11) 6 = true := by
  decide +kernel

private theorem row_11_7 :
    checkRow 11 (denominator 11) (weights 11) 7 = true := by
  decide +kernel

private theorem row_11_8 :
    checkRow 11 (denominator 11) (weights 11) 8 = true := by
  decide +kernel

private theorem row_11_9 :
    checkRow 11 (denominator 11) (weights 11) 9 = true := by
  decide +kernel

private theorem row_11_10 :
    checkRow 11 (denominator 11) (weights 11) 10 = true := by
  decide +kernel

private theorem row_11_11 :
    checkRow 11 (denominator 11) (weights 11) 11 = true := by
  decide +kernel

private theorem row_11_12 :
    checkRow 11 (denominator 11) (weights 11) 12 = true := by
  decide +kernel

private theorem row_11_13 :
    checkRow 11 (denominator 11) (weights 11) 13 = true := by
  decide +kernel

private theorem row_11_14 :
    checkRow 11 (denominator 11) (weights 11) 14 = true := by
  decide +kernel

private theorem row_11_15 :
    checkRow 11 (denominator 11) (weights 11) 15 = true := by
  decide +kernel

private theorem row_11_16 :
    checkRow 11 (denominator 11) (weights 11) 16 = true := by
  decide +kernel

private theorem row_11_17 :
    checkRow 11 (denominator 11) (weights 11) 17 = true := by
  decide +kernel

private theorem row_11_18 :
    checkRow 11 (denominator 11) (weights 11) 18 = true := by
  decide +kernel

private theorem row_11_19 :
    checkRow 11 (denominator 11) (weights 11) 19 = true := by
  decide +kernel

private theorem row_11_20 :
    checkRow 11 (denominator 11) (weights 11) 20 = true := by
  decide +kernel

theorem check_11 : check 11 (denominator 11) (weights 11) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 20 := by simpa [degree] using hk
  interval_cases k
  · exact row_11_0
  · exact row_11_1
  · exact row_11_2
  · exact row_11_3
  · exact row_11_4
  · exact row_11_5
  · exact row_11_6
  · exact row_11_7
  · exact row_11_8
  · exact row_11_9
  · exact row_11_10
  · exact row_11_11
  · exact row_11_12
  · exact row_11_13
  · exact row_11_14
  · exact row_11_15
  · exact row_11_16
  · exact row_11_17
  · exact row_11_18
  · exact row_11_19
  · exact row_11_20

#print axioms check_11
end MO121687.ThreeData
