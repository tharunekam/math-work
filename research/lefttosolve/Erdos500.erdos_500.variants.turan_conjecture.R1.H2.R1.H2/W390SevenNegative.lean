import W390SevenStats
import W390FlagPenaltyOrder

namespace W390SevenStats

open W251Six W390FlagPenalty

/-- Each entry genuinely permutes the six base vertices. These six suffice to
eliminate the 53 surviving negative masks outside the five least representatives. -/
private def reductions : List (List ℕ) := [
  [0, 1, 2, 4, 3, 5],
  [0, 2, 3, 1, 4, 5],
  [1, 0, 2, 3, 4, 5],
  [0, 1, 3, 2, 4, 5],
  [0, 2, 1, 3, 4, 5],
  [3, 0, 1, 2, 5, 4]]

private theorem reductions_valid :
    reductions.all (fun p => decide (p.Perm (List.range 6))) = true := by
  decide +kernel

private def negativeCheck (h : ℕ) : Bool :=
  !(nonemptyQuads h) || decide (0 ≤ sixWeight h) || exceptional.contains h ||
    !(reductions.all (fun p => decide (h ≤ relabel h (inducedBits p))))

private def negativeRow (q : ℕ) : Bool :=
  (List.range 1024).all (fun r => negativeCheck (1024*q + r))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem negative_rows : highValues.all negativeRow = true := by
  decide +kernel

theorem least_negative {h : ℕ} (bound : h < 2^20) (nonempty : nonemptyQuads h = true)
    (least : ∀ p : List ℕ, p.Perm (List.range 6) → h ≤ relabel h (inducedBits p))
    (negative : sixWeight h < 0) : h ∈ exceptional := by
  have high := least_high_mem bound nonempty least
  have row := List.all_eq_true.mp negative_rows (h / 1024) high
  have tab := List.all_eq_true.mp row (h % 1024) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have reconstruct : 1024 * (h / 1024) + h % 1024 = h := by omega
  change negativeCheck (1024*(h/1024) + h%1024) = true at tab
  rw [reconstruct] at tab
  have noReduction : reductions.all (fun p => decide (h ≤ relabel h (inducedBits p))) = true := by
    apply List.all_eq_true.mpr
    intro p hp
    exact decide_eq_true (least p (of_decide_eq_true (List.all_eq_true.mp reductions_valid p hp)))
  simpa [negativeCheck, nonempty, not_le.mpr negative, noReduction] using tab

end W390SevenStats
