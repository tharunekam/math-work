import ResidualDyadicSearch6070

/-! Complete small-support cases of the registered stripped balance. -/

namespace ResidualEffectiveBound

/-- Necessary divisibility tests for an odd prime, allowing three and five themselves. -/
def candidateOddFactor (p : Nat) : Bool :=
  p % 2 == 1 && (p == 3 || p % 3 != 0) && (p == 5 || p % 5 != 0)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem four_slots_41 :
    dyadicFactorSearch candidateOddFactor 1 4 41 6 3 = [] := by decide

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem four_slots_53 :
    dyadicFactorSearch candidateOddFactor 1 4 53 6 3 = [] := by decide

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem four_slots_7 :
    dyadicFactorSearch candidateOddFactor 1 4 7 3 3 = [(6, [3,5,13])] := by decide

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem four_slots_31 :
    dyadicFactorSearch candidateOddFactor 1 4 31 5 3 = [] := by decide

end ResidualEffectiveBound
