import Init

/-! Calibrate ordinary kernel evaluation of bit-parallel Rule 30 rows.
Each bit position holds one independent initial word. The two closed
identities exercise 65,536 and 4,194,304 simultaneous assignments.
The nine-tick pair-reset theorem is credited to Rule30BlackRuns. -/

namespace W51.PackedCalibration

private def mask (width : Nat) : Nat := 2^(2^width)-1

private def inputPlane : Nat → Nat → Nat
  | 0,_ => 0
  | width+1,bit => if bit=width then mask width <<< (2^width) else
      let previous := inputPlane width bit
      previous ||| (previous <<< (2^width))

private def image (width : Nat) : Nat → Nat → Nat
  | 0,bit => inputPlane width bit
  | time+1,0 => mask width ^^^ (image width time 0 ||| image width time 1)
  | time+1,bit+1 => image width time bit ^^^
      (image width time (bit+1) ||| image width time (bit+2))

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem small_pair : image 16 9 0=0 ∧ image 16 9 1=mask 16 := by
  decide +kernel

theorem large_pair : image 22 9 0=0 ∧ image 22 9 1=mask 22 := by
  decide +kernel

#print axioms small_pair
#print axioms large_pair
end W51.PackedCalibration
