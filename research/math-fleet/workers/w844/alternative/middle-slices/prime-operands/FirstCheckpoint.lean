import OMAReductions.W844PrimeOperandKernel

namespace W844MiddleSlice4_1.PrimeOperands

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- The first original signed middle sum with the closed prime operands. -/
theorem first_two_segments : run 32768 2 0 = (-13215863660 : ℤ) := by
  decide +kernel

end W844MiddleSlice4_1.PrimeOperands

#print axioms W844MiddleSlice4_1.PrimeOperands.first_two_segments
