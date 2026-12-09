prelude
import Wilson25NumericCore

namespace Wilson25Pilot
set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- The support with 25 fixed prime choices has 58 feasible candidate multiples. -/
theorem first_25_fixed : Wilson25ModularSearch.holds 25 0 2305567963945518424753102147331756070 := by decide +kernel
#print axioms first_25_fixed

/-- The support with 24 fixed prime choices has 3262 feasible candidate multiples. -/
theorem first_24_fixed : Wilson25ModularSearch.holds 24 1 23768741896345550770650537601358310 := by decide +kernel
#print axioms first_24_fixed

/-- The support with 23 fixed prime choices has 53527 feasible candidate multiples. -/
theorem first_23_fixed : Wilson25ModularSearch.holds 23 2 267064515689275851355624017992790 := by decide +kernel
#print axioms first_23_fixed

end Wilson25Pilot
