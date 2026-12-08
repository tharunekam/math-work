prelude
import L18PatternTransfer
import ExtendedSeed53Orders

/-! The least simultaneous period for all 263 labelled outcomes. -/
namespace ExtendedSeed53Pattern

set_option exponentiation.threshold 1024
set_option maxRecDepth 16000

theorem shift_iff (delta : Nat) :
    (∀ e d q : Nat, (d,q) ∈ ExtendedSeed53.seeds →
       (q ∣ 53^e+1 ↔ q ∣ 53^(e+delta)+1)) ↔ period ∣ delta :=
  shift_of_exponents (fun mem e => ExtendedSeed53Orders.seed_iff_exponent mem e) delta

/-- The 792-digit period is attained and is at most every positive shift preserving all outcomes. -/
theorem least_positive_period : 0 < period ∧
    (∀ e d q : Nat, (d,q) ∈ ExtendedSeed53.seeds →
       (q ∣ 53^e+1 ↔ q ∣ 53^(e+period)+1)) ∧
    ∀ delta : Nat, 0 < delta →
      (∀ e d q : Nat, (d,q) ∈ ExtendedSeed53.seeds →
         (q ∣ 53^e+1 ↔ q ∣ 53^(e+delta)+1)) → period ≤ delta := by
  refine ⟨Nat.lt_of_lt_of_le (by decide : 0 < 10^791) decimal_bounds.1,
    (shift_iff period).mpr (Nat.dvd_refl period), ?_⟩
  intro delta pos fixes
  exact Nat.le_of_dvd pos ((shift_iff delta).mp fixes)

end ExtendedSeed53Pattern
