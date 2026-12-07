import W51TriplePlanes

namespace W51.TripleCertificates
open W51.TriplePlanes

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem six_bits : blocksOK 2 2 4 0 1=true := by decide +kernel
theorem twelve_bits : blocksOK 4 4 7 0 1=true := by decide +kernel
theorem twenty_four_bits : blocksOK 6 8 13 0 4=true := by decide +kernel

theorem first_large_block : blocksOK 10 20 28 0 1=true := by decide +kernel

theorem small_physical (n : Nat) (small : n<2^24) :
    ∃ t,t≤40 ∧ W51.TripleEscape.Hit (4*n) t :=
  deadline_of_blocks 6 8 13 4 (by decide) (by decide) twenty_four_bits n small

#print axioms six_bits
#print axioms twelve_bits
#print axioms twenty_four_bits
#print axioms first_large_block
#print axioms small_physical
end W51.TripleCertificates
