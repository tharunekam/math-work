import Lean

/- Exact arithmetic for the ECM witness from run 47408989456,
   q7561-M, sigma 1000009. The target does not need primality. -/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem w35_direct_7561 :
    7561 % 2 = 1 ∧
    (2 ^ (2 * 7561) + 1) % 62316484753152755110085801 = 0 ∧
    62316484753152755110085801 % 3 = 2 ∧
    62316484753152755110085801 % 5 ≠ 0 := by
  decide +kernel

#print axioms w35_direct_7561
