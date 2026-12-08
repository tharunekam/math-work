module
prelude
public import Mathlib.Data.Nat.Prime.Defs
public import Extended53RoutePrimeSupport

/-! Transport the kernel-certified divisor condition to Mathlib's natural-number primality. -/
@[expose] public section

namespace Level18MathlibBridge

/-- Convert the divisor certificate of an ordinary path vertex into the exact W154 hypothesis. -/
theorem ordinary {p : Nat} (hp : Extended53RoutePrimeSupport.Ordinary p) :
    Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 53 :=
  ⟨Nat.prime_def.mpr hp.1, hp.2⟩

end Level18MathlibBridge
