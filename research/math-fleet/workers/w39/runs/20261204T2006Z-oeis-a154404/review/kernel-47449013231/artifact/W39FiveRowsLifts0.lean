import W39FiveRowsData
import W39FiveRowsFactors0

namespace W39FiveRows

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem point0_0 : LiftedRowCover.Point M R B R₀ 10080 2 232 5 0 divisor0 :=
  ⟨factor0, by decide, by decide⟩

theorem point0_1 : LiftedRowCover.Point M R B R₀ 10080 2 232 5 1 divisor1 :=
  ⟨factor1, by decide, by decide⟩

theorem hole0 : Closed (232, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 232 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 232 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor0, point0_0⟩
    · exact ⟨divisor1, point0_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem point1_0 : LiftedRowCover.Point M R B R₀ 10080 2 392 5 0 divisor1 :=
  ⟨factor1, by decide, by decide⟩

theorem point1_1 : LiftedRowCover.Point M R B R₀ 10080 2 392 5 1 divisor0 :=
  ⟨factor0, by decide, by decide⟩

theorem hole1 : Closed (392, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 392 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 392 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor1, point1_0⟩
    · exact ⟨divisor0, point1_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem point2_0 : LiftedRowCover.Point M R B R₀ 10080 2 828 14 0 divisor5 :=
  ⟨factor5, by decide, by decide⟩

theorem point2_1 : LiftedRowCover.Point M R B R₀ 10080 2 828 14 1 divisor4 :=
  ⟨factor4, by decide, by decide⟩

theorem hole2 : Closed (828, 14) := by
  intro n p s hn hp hs
  change s % 10080 = 828 at hs
  change n ≠ p + Nat.fib s + 14
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 828 14 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor5, point2_0⟩
    · exact ⟨divisor4, point2_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem point3_0 : LiftedRowCover.Point M R B R₀ 10080 2 1404 14 0 divisor6 :=
  ⟨factor6, by decide, by decide⟩

theorem point3_1 : LiftedRowCover.Point M R B R₀ 10080 2 1404 14 1 divisor4 :=
  ⟨factor4, by decide, by decide⟩

theorem hole3 : Closed (1404, 14) := by
  intro n p s hn hp hs
  change s % 10080 = 1404 at hs
  change n ≠ p + Nat.fib s + 14
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 1404 14 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor6, point3_0⟩
    · exact ⟨divisor4, point3_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem point4_0 : LiftedRowCover.Point M R B R₀ 10080 2 1576 5 0 divisor0 :=
  ⟨factor0, by decide, by decide⟩

theorem point4_1 : LiftedRowCover.Point M R B R₀ 10080 2 1576 5 1 divisor3 :=
  ⟨factor3, by decide, by decide⟩

theorem hole4 : Closed (1576, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 1576 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 1576 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor0, point4_0⟩
    · exact ⟨divisor3, point4_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem point5_0 : LiftedRowCover.Point M R B R₀ 10080 2 1672 5 0 divisor1 :=
  ⟨factor1, by decide, by decide⟩

theorem point5_1 : LiftedRowCover.Point M R B R₀ 10080 2 1672 5 1 divisor0 :=
  ⟨factor0, by decide, by decide⟩

theorem hole5 : Closed (1672, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 1672 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 1672 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor1, point5_0⟩
    · exact ⟨divisor0, point5_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem point6_0 : LiftedRowCover.Point M R B R₀ 10080 2 1832 5 0 divisor0 :=
  ⟨factor0, by decide, by decide⟩

theorem point6_1 : LiftedRowCover.Point M R B R₀ 10080 2 1832 5 1 divisor1 :=
  ⟨factor1, by decide, by decide⟩

theorem hole6 : Closed (1832, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 1832 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 1832 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor0, point6_0⟩
    · exact ⟨divisor1, point6_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem closedBatch0 : ∀ y ∈ holeList0, Closed y :=
  (closed_cons hole0 (closed_cons hole1 (closed_cons hole2 (closed_cons hole3 (closed_cons hole4 (closed_cons hole5 (closed_cons hole6 closed_empty)))))))

end W39FiveRows
