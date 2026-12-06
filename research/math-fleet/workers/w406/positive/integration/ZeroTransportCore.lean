import MathFleet.W114.ZeroThree
import MathFleet.W114.OriginalZeroThree

/-! Transport between the identical original zero-rule definitions in two module graphs. -/
namespace MathFleet.W406.ZeroTransport

theorem nodeTest_agrees (b D : Nat) (xs : List Nat) (z H M : Nat) (a : List Nat) :
    MathFleet.W114.ZeroThree.nodeTest b D xs z H M a =
      MathFleet.W114.OriginalZeroThree.nodeTest b D xs z H M a := by
  rfl

theorem successors_agree (b D : Nat) (xs : List Nat) (z : Nat) :
    MathFleet.W114.ZeroThree.successorList b D xs z =
      MathFleet.W114.OriginalZeroThree.successorList b D xs z := by
  rfl

theorem valid_to_original {l b D : Nat} {xs : List Nat}
    (proof : MathFleet.W114.ZeroThree.Valid l b D xs) :
    MathFleet.W114.OriginalZeroThree.Valid l b D xs := proof

end MathFleet.W406.ZeroTransport
