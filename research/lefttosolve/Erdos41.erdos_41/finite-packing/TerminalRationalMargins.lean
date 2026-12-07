module
prelude
public import Init.Data.Nat.Basic

@[expose] public section
namespace Erdos41.TerminalRationalMargins

theorem signs :
    1000000000000000 * (1000000 : Nat)^3 < 1544247915653983 * 865156^3 ∧
    6 * (1000000 : Nat)^3 < 2448 * 134844^3 ∧
    10000 * 2448 * (1000000000000000 : Nat) < 6473 * 2449 * 1544247915653983 := by
  decide +kernel

end Erdos41.TerminalRationalMargins
#print axioms Erdos41.TerminalRationalMargins.signs
