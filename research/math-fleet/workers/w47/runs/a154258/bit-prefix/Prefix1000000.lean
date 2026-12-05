module

public import BitSieve
public import BitData1000000

public section

namespace A154258.Bits.Cert1000000

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem checked_rows : rows.all validRow = true := by decide +kernel

/-- Every input in this range has a representation satisfying all the upstream conditions. -/
theorem exact_prefix (n : Nat) (hn : 5 ≤ n) (hB : n ≤ 1000000) :
    ∃ p s t : Nat, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
       (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t^2 = n := by
  exact finite_of_bit_certificate (P := P) (qs := 1001) (B := 1000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    checked_factors checked_rows checked_cover hn hB

end A154258.Bits.Cert1000000

#print axioms A154258.Bits.Cert1000000.exact_prefix
