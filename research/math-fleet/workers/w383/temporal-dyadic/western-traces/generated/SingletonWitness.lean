prelude
import PackedRowBlock09

namespace Rule30SingletonWitness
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

set_option maxRecDepth 160000 in
set_option maxHeartbeats 12000000 in
theorem six_flip_endpoint :
    flips packedState 54703 (-6) 8=8 ∧ flips packedState 54703 0 8=0 := by
  rw [flips_at 54703 row54703 at54703 (-6) 8,
      flips_at 54703 row54703 at54703 0 8]
  decide

set_option maxRecDepth 160000 in
set_option maxHeartbeats 12000000 in
theorem six_five_pair_example :
    pairs packedState 30198 (-6) 12=5 ∧ pairs packedState 30198 0 12=0 := by
  rw [pairs_at 30198 row30198 at30198 (-6) 12,
      pairs_at 30198 row30198 at30198 0 12]
  decide

set_option maxRecDepth 160000 in
set_option maxHeartbeats 12000000 in
theorem joint_one_flip_endpoint :
    flips packedState 54703 (-1) 8=2 ∧ flips packedState 54703 0 8=0 := by
  rw [flips_at 54703 row54703 at54703 (-1) 8,
      flips_at 54703 row54703 at54703 0 8]
  decide

set_option maxRecDepth 160000 in
set_option maxHeartbeats 12000000 in
theorem joint_three_flip_endpoint :
    flips packedState 54703 (-3) 8=4 ∧ flips packedState 54703 0 8=0 := by
  rw [flips_at 54703 row54703 at54703 (-3) 8,
      flips_at 54703 row54703 at54703 0 8]
  decide

end Rule30SingletonWitness
#print axioms Rule30SingletonWitness.three_flip_endpoint
#print axioms Rule30SingletonWitness.three_pair_endpoint
#print axioms Rule30SingletonWitness.six_flip_endpoint
#print axioms Rule30SingletonWitness.six_five_pair_example
#print axioms Rule30SingletonWitness.joint_one_flip_endpoint
#print axioms Rule30SingletonWitness.joint_three_flip_endpoint
