import Lean

/- Exact arithmetic for the ECM witness from run 47408989456,
   q7817-L, sigma 1000002. The target does not need primality. -/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem w35_direct_7817 :
    7817 % 2 = 1 ∧
    (2 ^ (2 * 7817) + 1) % 12173340216125135607557957 = 0 ∧
    12173340216125135607557957 % 3 = 2 ∧
    12173340216125135607557957 % 5 ≠ 0 := by
  decide +kernel

#print axioms w35_direct_7817
