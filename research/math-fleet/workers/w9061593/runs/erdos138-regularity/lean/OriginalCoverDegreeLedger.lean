import Mathlib

namespace OMA.OriginalChartCover

def degreeLedger (j:ℕ):ℕ:=64*(j+1)^2+256*(j+1)+16*j+24

theorem degree_ledger_cap {j:ℕ} (large:2≤j) : degreeLedger j≤400*2^j := by
  induction j,large using Nat.le_induction with
  | base=>decide
  | succ j lower ih=>
    have doubled:degreeLedger (j+1)≤2*degreeLedger j:=by
      dsimp [degreeLedger];nlinarith only [Nat.zero_le (j*j),lower]
    calc
      _ ≤ _ := doubled
      _ ≤ 2*(400*2^j) := Nat.mul_le_mul_left 2 ih
      _ = _ := by rw [pow_succ];ring

def totalLedger : ℕ→ℕ
  | 0=>0
  | n+1=>totalLedger n+(if 2≤n+1 then degreeLedger (n+1) else 0)

theorem total_ledger_cap (n:ℕ) : totalLedger n+400≤400*2^(n+1) := by
  induction n with
  | zero=>decide
  | succ n ih=>
    have dh:(if 2≤n+1 then degreeLedger (n+1) else 0)≤400*2^(n+1):=by
      by_cases h:2≤n+1
      · rw [if_pos h];exact degree_ledger_cap h
      · rw [if_neg h];exact Nat.zero_le _
    change totalLedger n+(if 2≤n+1 then degreeLedger (n+1) else 0)+400≤400*2^((n+1)+1)
    rw [pow_succ]
    omega

/-- With n original frequency directions the registered inverse uses
d=n+1 and its innermost Chapman power is exactly 2^(n+11). -/
theorem total_ledger_fits_published (n:ℕ) : totalLedger n+2*n+400≤2^(n+11) := by
  have exp (m : ℕ) : m ≤ 2^m := by
    induction m with
    | zero => decide
    | succ m ih =>
      rw [pow_succ]
      have positive : 0 < 2^m := by positivity
      omega
  have room := exp n
  have h := total_ledger_cap n
  rw [pow_succ] at h
  rw [pow_add]
  norm_num
  omega

end OMA.OriginalChartCover
