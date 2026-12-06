import SparseEarlyAnchors

/-! The first fixed-cut pilot and the certified sparse sieve have the same
absolute prime-count target. The sparse proof evaluates two physical segments
using the A247824 sieve of @tushargupta-hy. -/

namespace W854.FixedCut.Pilot

theorem rank_1173174 : Nat.primeCounting 1173174 = 90991 :=
  W854.SparseEarlyAnchors.prime_1173174

end W854.FixedCut.Pilot

#print axioms W854.FixedCut.Pilot.rank_1173174
