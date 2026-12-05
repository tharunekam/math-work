module
prelude
public import FiftyBase
public import CorePrefix
@[expose] public section
namespace A154258.SquareProgression
theorem fib_model (n : Nat) : FiftyCore.fibPair n = Bits.Core.fibPair n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [FiftyCore.fibPair, Bits.Core.fibPair, ih]
end A154258.SquareProgression
#print axioms A154258.SquareProgression.fib_model
