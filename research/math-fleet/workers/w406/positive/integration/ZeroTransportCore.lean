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
    MathFleet.W114.OriginalZeroThree.Valid l b D xs := by
  induction proof with
  | base bound =>
    exact .base bound
  | @step l b D xs z H M a checked children inductionHypothesis =>
    apply MathFleet.W114.OriginalZeroThree.Valid.step (z := z) (H := H) (M := M) (a := a)
    · change MathFleet.W114.OriginalZeroThree.nodeTest b D xs z H M a = true
      rw [← nodeTest_agrees]
      exact checked
    · intro state member
      apply inductionHypothesis state
      change state ∈ MathFleet.W114.ZeroThree.successorList b D xs z
      rw [successors_agree]
      exact member

end MathFleet.W406.ZeroTransport
