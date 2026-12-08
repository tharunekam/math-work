module
prelude
public import WitegBoundedPrimeRank
public import Mathlib.Data.Nat.Prime.Defs
public import Init.Data.List.Count
public import Init.Data.List.Nat.Range

public section

/-! Convert the stock bounded-divisor check to the registered Mathlib rank. -/
namespace WitegPrimeMask

theorem prime_iff_gcd {q : ℕ} (lo : 2626 ≤ q) (hi : q ≤ 24989) :
    q.Prime ↔ Nat.gcd q WitegMaskTables.trial = 1 :=
  Nat.prime_def_lt.trans (WitegTrialPrime.gcd_iff_prime_def lo hi).symm

/-- The original registered prime count, using Mathlib's own primality predicate. -/
theorem registered_rank {w : ℕ} (lo : 2626 ≤ w) (hi : w ≤ 24989)
    (residue : w % 4 = 1) (hp : w.Prime) :
    WitegMaskTables.registeredMask.testBit
      ((List.range w).countP (fun q => decide (2626 ≤ q ∧ q % 4 = 1 ∧ q.Prime))) =
      WitegMaskTables.kept w :=
  WitegBoundedPrimeRank.rank_eq (prime := Nat.Prime) (fun _ => Nat.prime_def_lt) lo hi residue hp

theorem at_registered_height {w s : ℕ} (lo : 2626 ≤ w) (hi : w ≤ 24989)
    (hp : w.Prime) (hs : 1 ≤ s) (hd : 2^(s+1) ∣ w-1) :
    WitegMaskTables.registeredMask.testBit
      ((List.range w).countP (fun q => decide (2626 ≤ q ∧ q % 4 = 1 ∧ q.Prime))) =
      WitegMaskTables.kept w :=
  registered_rank lo hi (WitegBoundedPrimeRank.residue_of_height (by omega) hs hd) hp

end WitegPrimeMask
