import MathFleet.W114.PositiveCheck

/-! Representative finite rows for the positive-three checker. -/

namespace MathFleet.W114.PositiveSmoke

open PositiveCheck

private def rootFactors : List ℕ := [13,19,31,43,47]
private def rootPrices : Prices :=
  ⟨128,1024,13,16777216,176603,[32801,223697,33894,32801,44740]⟩
private def expectedChildren : List Child :=
  [(61,1,536870912,[13,19,43,47,61]),(103,1,2147483648,[19,31,43,47,103]),
   (113,0,536870912,[13,31,43,47,113]),(127,1,34359738368,[13,19,31,43,47,127])]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem children47 : children 47 1 268435456 rootFactors 128 = expectedChildren := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem row47 : rowCheck 47 1 268435456 rootFactors rootPrices expectedChildren = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem row113 : rowCheck 113 1 33554432 [13,31,43,113]
    ⟨114,912,7,16777216,176603,[36833,36833,36833,36833]⟩ [] = true := by
  decide +kernel

end MathFleet.W114.PositiveSmoke
