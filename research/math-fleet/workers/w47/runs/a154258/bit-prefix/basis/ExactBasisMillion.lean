module

public import CoreBasisMillion
public import CoreMathlib

public section
namespace A154258.Bits.Cert1000000.Basis

/-- Original witness conditions for every integer from 5 through 1,000,000 inclusive. -/
theorem exact_million (n : Nat) (lo : 5 ≤ n) (hi : n ≤ 1000000) :
    ∃ p s t : Nat, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t^2 = n :=
  (Core.represents_iff_upstream n).mp (core_million n lo hi)

end A154258.Bits.Cert1000000.Basis

#print axioms A154258.Bits.Cert1000000.Basis.exact_million
