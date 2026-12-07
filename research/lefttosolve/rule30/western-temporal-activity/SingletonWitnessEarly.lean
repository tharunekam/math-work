prelude
import PackedRowBlock00

namespace Rule30SingletonWitnessEarly
open Rule30Packed (packed)
open Rule30SingletonSegment
open Rule30SharpFlipTransfer (flips)
open Rule30PairTransfer (pairs)
open Rule30VerifiedRow

set_option maxRecDepth 160000 in
set_option maxHeartbeats 12000000 in
theorem three_flip_endpoint :
    flips packedState 666 (-3) 6=4 ∧ flips packedState 666 0 6=0 := by
  rw [flips_at 666 row666 at666 (-3) 6,
      flips_at 666 row666 at666 0 6]
  decide

set_option maxRecDepth 160000 in
set_option maxHeartbeats 12000000 in
theorem three_pair_endpoint :
    pairs packedState 68 (-3) 7=3 ∧ pairs packedState 68 0 7=0 := by
  rw [pairs_at 68 row68 at68 (-3) 7,
      pairs_at 68 row68 at68 0 7]
  decide

end Rule30SingletonWitnessEarly
#print axioms Rule30SingletonWitnessEarly.three_flip_endpoint
#print axioms Rule30SingletonWitnessEarly.three_pair_endpoint
