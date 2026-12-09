
namespace W47.FixedPoint18
open W854.Forward W854.SingleRank18

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Recheck the short composite interval just beyond W854's last strict rank. -/
theorem terminal_rank : Nat.primeCounting' 237571585 = 13035616 := by
  have tail : Nat.count (fun j : ℕ => Nat.Prime (237571549 + j)) 36 = 0 := by decide +kernel
  change Nat.count Nat.Prime (237571549 + 36) = 13035616
  rw [Nat.count_add, tail, Nat.add_zero]
  exact W854.SingleRank18.rank234

theorem fixed : step 18 13035617 = 13035617 := by
  change max 13035617 (min 1748116320732 (Nat.primeCounting' 237571585 + 1)) = 13035617
  rw [terminal_rank] <;> decide

/-- Monotonicity keeps all iterates beneath this fixed point. -/
theorem upper (m : ℕ) : (step 18)^[m] 1 ≤ 13035617 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (step_mono 18 ih).trans fixed.le

/-- The original rank table reaches the fixed point within its own length. -/
theorem reached : 13035617 ≤ (step 18)^[234] 1 := by
  have shape : requirements 18 1 values18 = ranks18 := by decide +kernel
  have counts := allRanks_sound checked18
  rw [← shape] at counts
  exact follow 18 values18 (a := 1) (start := 1) le_rfl
    (fromRanks 18 values18 (by decide +kernel) counts)

/-- The conclusion is exact at every subsequent iteration, including 850. -/
theorem stable {m : ℕ} (hm : 234 ≤ m) : (step 18)^[m] 1 = 13035617 := by
  have later := pad 18 1 234 (m - 234)
  rw [Nat.add_sub_of_le hm] at later
  exact Nat.le_antisymm (upper m) (reached.trans later)

theorem exact_850 : (step 18)^[850] 1 = 13035617 := stable (by decide)

#print axioms terminal_rank
#print axioms fixed
#print axioms stable
#print axioms exact_850
end W47.FixedPoint18
