import Mathlib
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem middlePrime : Nat.Prime 260747 := by norm_num1
#print axioms middlePrime
theorem largestPrime : Nat.Prime 258678281 := by norm_num1
#print axioms largestPrime
