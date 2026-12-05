module

public import CoreMathlib
public import Core65535

public section
namespace A154258.Bits.Cert65535

/-- Every input in the stated interval has the original conjecture's witnesses. -/
theorem exact_mathlib_prefix (n : Nat) (hlo : 5 ≤ n) (hhi : n ≤ 65535) :
    ∃ p s t : Nat, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t^2 = n :=
  (Core.represents_iff_upstream n).mp (core_prefix n hlo hhi)

end A154258.Bits.Cert65535

#print axioms A154258.Bits.Cert65535.exact_mathlib_prefix
