module
prelude
public import Init.Data.List.Count
public import Init.Data.List.Range
public import Init.ByCases
public import Init.Data.Nat.Bitwise
public import Init.WFTactics
public import Init.Omega

@[expose] public section

/-! Check a mask indexed by the number of eligible integers strictly below
the queried value. Separate contiguous intervals can be certified independently. -/
namespace WitegRankScan

def rank (eligible : Nat → Bool) (w : Nat) : Nat :=
  (List.range w).countP eligible

theorem rank_succ (eligible : Nat → Bool) (a : Nat) :
    rank eligible (a + 1) = rank eligible a + (eligible a).toNat := by
  rw [rank, List.range_succ, List.countP_append]
  cases h : eligible a <;> simp [rank, h]

def scan (eligible kept : Nat → Bool) (mask : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, r => some r
  | n+1, a, r =>
    if eligible a && (mask.testBit r != kept a) then none
    else scan eligible kept mask n (a+1) (r+(eligible a).toNat)

theorem append {eligible kept : Nat → Bool} {mask n m a r middle last : Nat}
    (left : scan eligible kept mask n a r = some middle)
    (right : scan eligible kept mask m (a+n) middle = some last) :
    scan eligible kept mask (n+m) a r = some last := by
  induction n generalizing a r with
  | zero =>
    simp [scan] at left
    subst middle
    simpa using right
  | succ n ih =>
    rw [Nat.succ_add, scan]
    rw [scan] at left
    split at left
    · contradiction
    · rename_i pass
      rw [if_neg pass]
      apply ih left
      simpa only [Nat.add_assoc, Nat.add_comm 1 n] using right

theorem sound {eligible kept : Nat → Bool} {mask n a w last : Nat}
    (checked : scan eligible kept mask n a (rank eligible a) = some last)
    (lo : a ≤ w) (hi : w < a+n) (hw : eligible w = true) :
    mask.testBit (rank eligible w) = kept w := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    rw [scan] at checked
    split at checked
    · contradiction
    · rename_i pass
      by_cases atStart : w = a
      · subst w
        simpa [hw] using pass
      · apply ih (a := a+1)
        · rwa [rank_succ]
        · omega
        · omega

end WitegRankScan
