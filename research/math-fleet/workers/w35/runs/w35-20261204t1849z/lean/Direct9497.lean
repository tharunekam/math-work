import Lean

/- Exact arithmetic for the ECM witness from the local GMP-ECM7.0.4 search,
   q9497-M, sigma9521014, B1=500000, B2=50000000. The target does not need primality. -/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem w35_direct_9497 :
    9497 % 2 = 1 ∧
    (2 ^ (2 * 9497) + 1) % 2098781476672189534162571189 = 0 ∧
    2098781476672189534162571189 % 3 = 2 ∧
    2098781476672189534162571189 % 5 ≠ 0 := by
  decide +kernel

theorem w35_direct_9497_elim {m : Nat}
    (hx : ∀ q r : Nat, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 →
      r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ m) : ¬ 9497 ∣ m :=
  hx 9497 2098781476672189534162571189 w35_direct_9497.1 w35_direct_9497.2.1
    w35_direct_9497.2.2.1 w35_direct_9497.2.2.2

#print axioms w35_direct_9497
#print axioms w35_direct_9497_elim
