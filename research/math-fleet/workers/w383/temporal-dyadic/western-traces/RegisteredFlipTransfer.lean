import FormalConjectures.Other.Rule30
import PairTransfer

namespace Rule30

private theorem sharp_flip_law : Rule30SharpFlipTransfer.Law state := by
  intro t z
  rfl

/-- Unconditional finite variation transfer for the time trace of the registered seed. -/
theorem western_flip_transfer (a n : Nat) :
    Rule30SharpFlipTransfer.flips state a (-3) n ≤ 3 * Rule30SharpFlipTransfer.flips state a 0 n + 4 ∧
    Rule30SharpFlipTransfer.flips state a (-6) n ≤ 5 * Rule30SharpFlipTransfer.flips state a 0 n + 8 :=
  ⟨Rule30SharpFlipTransfer.west3 state sharp_flip_law a n 0,
   Rule30SharpFlipTransfer.west6 state sharp_flip_law a n 0⟩

/-- The corresponding counts of two adjacent black cells use only individual rows. -/
theorem western_black_pair_transfer (a n : Nat) :
    Rule30PairTransfer.pairs state a (-3) n ≤ 3 * Rule30PairTransfer.pairs state a 0 n + 3 ∧
    Rule30PairTransfer.pairs state a (-6) n ≤ 5 * Rule30PairTransfer.pairs state a 0 n + 6 :=
  ⟨Rule30PairTransfer.west3 state sharp_flip_law a n 0,
   Rule30PairTransfer.west6 state sharp_flip_law a n 0⟩

end Rule30
#print axioms Rule30.western_flip_transfer
#print axioms Rule30.western_black_pair_transfer
