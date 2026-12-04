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


theorem w35_direct_7561_elim {m : Nat}
    (hx : ∀ q r : Nat, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 →
      r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ m) : ¬ 7561 ∣ m :=
  hx 7561 62316484753152755110085801 w35_direct_7561.1 w35_direct_7561.2.1
    w35_direct_7561.2.2.1 w35_direct_7561.2.2.2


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


theorem w35_direct_7817_elim {m : Nat}
    (hx : ∀ q r : Nat, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 →
      r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ m) : ¬ 7817 ∣ m :=
  hx 7817 12173340216125135607557957 w35_direct_7817.1 w35_direct_7817.2.1
    w35_direct_7817.2.2.1 w35_direct_7817.2.2.2

#print axioms w35_direct_7561
#print axioms w35_direct_7561_elim
#print axioms w35_direct_7817
#print axioms w35_direct_7817_elim
