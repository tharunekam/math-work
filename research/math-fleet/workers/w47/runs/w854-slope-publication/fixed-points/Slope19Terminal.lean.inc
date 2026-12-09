
namespace W47.FixedPoint19
open W854.Forward W854.LastRank19

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Recheck the short composite interval just beyond W854's last strict rank. -/
theorem terminal_rank : Nat.primeCounting' 590237552 = 30841310 := by
  have tail : Nat.count (fun j : ℕ => Nat.Prime (590237533 + j)) 19 = 0 := by decide +kernel
  change Nat.count Nat.Prime (590237533 + 19) = 30841310
  rw [Nat.count_add, tail, Nat.add_zero]
  exact W854.LastRank19.rank231

theorem fixed : step 19 30841311 = 30841311 := by
  change max 30841311 (min 1748116320732 (Nat.primeCounting' 590237552 + 1)) = 30841311
  rw [terminal_rank] <;> decide

/-- Monotonicity keeps all iterates beneath this fixed point. -/
theorem upper (m : ℕ) : (step 19)^[m] 1 ≤ 30841311 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (step_mono 19 ih).trans fixed.le

/-- The original rank table reaches the fixed point within its own length. -/
theorem reached : 30841311 ≤ (step 19)^[231] 1 := by
  have shape : requirements 19 1 values19 = ranks19 := by decide +kernel
  have counts := allRanks_sound checked19
  rw [← shape] at counts
  exact follow 19 values19 (a := 1) (start := 1) le_rfl
    (fromRanks 19 values19 (by decide +kernel) counts)

/-- The conclusion is exact at every subsequent iteration, including 850. -/
theorem stable {m : ℕ} (hm : 231 ≤ m) : (step 19)^[m] 1 = 30841311 := by
  have later := pad 19 1 231 (m - 231)
  rw [Nat.add_sub_of_le hm] at later
  exact Nat.le_antisymm (upper m) (reached.trans later)

theorem exact_850 : (step 19)^[850] 1 = 30841311 := stable (by decide)

#print axioms terminal_rank
#print axioms fixed
#print axioms stable
#print axioms exact_850
end W47.FixedPoint19
