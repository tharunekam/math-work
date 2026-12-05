import W39FiveRowsData
import W39FiveRowsFactors0

namespace W39FiveRows

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem point7_0 : LiftedRowCover.Point M R B R₀ 10080 2 2024 5 0 divisor0 :=
  ⟨factor0, by decide, by decide⟩

theorem point7_1 : LiftedRowCover.Point M R B R₀ 10080 2 2024 5 1 divisor2 :=
  ⟨factor2, by decide, by decide⟩

theorem hole7 : Closed (2024, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 2024 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 2024 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor0, point7_0⟩
    · exact ⟨divisor2, point7_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem point8_0 : LiftedRowCover.Point M R B R₀ 10080 2 2268 14 0 divisor4 :=
  ⟨factor4, by decide, by decide⟩

theorem point8_1 : LiftedRowCover.Point M R B R₀ 10080 2 2268 14 1 divisor5 :=
  ⟨factor5, by decide, by decide⟩

theorem hole8 : Closed (2268, 14) := by
  intro n p s hn hp hs
  change s % 10080 = 2268 at hs
  change n ≠ p + Nat.fib s + 14
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 2268 14 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor4, point8_0⟩
    · exact ⟨divisor5, point8_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem point9_0 : LiftedRowCover.Point M R B R₀ 10080 2 2844 14 0 divisor4 :=
  ⟨factor4, by decide, by decide⟩

theorem point9_1 : LiftedRowCover.Point M R B R₀ 10080 2 2844 14 1 divisor9 :=
  ⟨factor9, by decide, by decide⟩

theorem hole9 : Closed (2844, 14) := by
  intro n p s hn hp hs
  change s % 10080 = 2844 at hs
  change n ≠ p + Nat.fib s + 14
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 2844 14 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor4, point9_0⟩
    · exact ⟨divisor9, point9_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem point10_0 : LiftedRowCover.Point M R B R₀ 10080 2 3016 5 0 divisor3 :=
  ⟨factor3, by decide, by decide⟩

theorem point10_1 : LiftedRowCover.Point M R B R₀ 10080 2 3016 5 1 divisor0 :=
  ⟨factor0, by decide, by decide⟩

theorem hole10 : Closed (3016, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 3016 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 3016 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor3, point10_0⟩
    · exact ⟨divisor0, point10_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem point11_0 : LiftedRowCover.Point M R B R₀ 10080 2 3112 5 0 divisor0 :=
  ⟨factor0, by decide, by decide⟩

theorem point11_1 : LiftedRowCover.Point M R B R₀ 10080 2 3112 5 1 divisor1 :=
  ⟨factor1, by decide, by decide⟩

theorem hole11 : Closed (3112, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 3112 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 3112 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor0, point11_0⟩
    · exact ⟨divisor1, point11_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem point12_0 : LiftedRowCover.Point M R B R₀ 10080 2 3464 5 0 divisor2 :=
  ⟨factor2, by decide, by decide⟩

theorem point12_1 : LiftedRowCover.Point M R B R₀ 10080 2 3464 5 1 divisor0 :=
  ⟨factor0, by decide, by decide⟩

theorem hole12 : Closed (3464, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 3464 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 3464 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor2, point12_0⟩
    · exact ⟨divisor0, point12_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem point13_0 : LiftedRowCover.Point M R B R₀ 10080 2 3592 5 0 divisor1 :=
  ⟨factor1, by decide, by decide⟩

theorem point13_1 : LiftedRowCover.Point M R B R₀ 10080 2 3592 5 1 divisor0 :=
  ⟨factor0, by decide, by decide⟩

theorem hole13 : Closed (3592, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 3592 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 3592 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor1, point13_0⟩
    · exact ⟨divisor0, point13_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem closedBatch1 : ∀ y ∈ holeList1, Closed y :=
  (closed_cons hole7 (closed_cons hole8 (closed_cons hole9 (closed_cons hole10 (closed_cons hole11 (closed_cons hole12 (closed_cons hole13 closed_empty)))))))

end W39FiveRows
