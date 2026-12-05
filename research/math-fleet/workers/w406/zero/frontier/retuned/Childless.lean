import MathFleet.W114.ZeroThree

/-! Direct childless proofs for original zero roots using the recalculated covering prices. -/
namespace MathFleet.W406.RetunedFrontier
open MathFleet.W114.ZeroThree

theorem childless {l b D z H M : Nat} {xs a : List Nat}
    (price : nodeTest b D xs z H M a = true)
    (children : successorList b D xs z = []) : Valid (l + 1) b D xs := by
  apply Valid.step price
  intro s hs
  change s ∈ successorList b D xs z at hs
  rw [children] at hs
  cases hs

end MathFleet.W406.RetunedFrontier
