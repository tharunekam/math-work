import FormalConjectures.Other.Rule30
import SingletonWitness

namespace Rule30
open Rule30SharpFlipTransfer (flips)
open Rule30PairTransfer (pairs)

private theorem exact_packed_state : Rule30SingletonSegment.packedState=state :=
  Rule30SingletonSegment.orbit_eq state (fun _=>rfl) (fun _ _=>rfl)

theorem actual_three_flip_endpoint :
    flips state 666 (-3) 6=4 ∧ flips state 666 0 6=0 := by
  rw [←exact_packed_state]
  exact Rule30SingletonWitness.three_flip_endpoint

theorem actual_three_pair_endpoint :
    pairs state 68 (-3) 7=3 ∧ pairs state 68 0 7=0 := by
  rw [←exact_packed_state]
  exact Rule30SingletonWitness.three_pair_endpoint

theorem actual_six_flip_endpoint :
    flips state 54703 (-6) 8=8 ∧ flips state 54703 0 8=0 := by
  rw [←exact_packed_state]
  exact Rule30SingletonWitness.six_flip_endpoint

theorem actual_six_five_pair_example :
    pairs state 30198 (-6) 12=5 ∧ pairs state 30198 0 12=0 := by
  rw [←exact_packed_state]
  exact Rule30SingletonWitness.six_five_pair_example

theorem actual_simultaneous_flip_endpoints :
    flips state 54703 0 8=0 ∧ flips state 54703 (-1) 8=2 ∧
    flips state 54703 (-3) 8=4 ∧ flips state 54703 (-6) 8=8 := by
  rw [←exact_packed_state]
  exact ⟨Rule30SingletonWitness.six_flip_endpoint.2,
    Rule30SingletonWitness.joint_one_flip_endpoint.1,
    Rule30SingletonWitness.joint_three_flip_endpoint.1,
    Rule30SingletonWitness.six_flip_endpoint.1⟩

end Rule30
#print axioms Rule30.actual_three_flip_endpoint
#print axioms Rule30.actual_three_pair_endpoint
#print axioms Rule30.actual_six_flip_endpoint
#print axioms Rule30.actual_six_five_pair_example
#print axioms Rule30.actual_simultaneous_flip_endpoints
