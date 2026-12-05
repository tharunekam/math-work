import W39FiveRowsData
import W39FiveRowsFactors0

namespace W39FiveRows

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem point14_0 : LiftedRowCover.Point M R B R₀ 10080 2 3752 5 0 divisor0 :=
  ⟨factor0, by decide, by decide⟩

theorem point14_1 : LiftedRowCover.Point M R B R₀ 10080 2 3752 5 1 divisor1 :=
  ⟨factor1, by decide, by decide⟩

theorem hole14 : Closed (3752, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 3752 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 3752 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor0, point14_0⟩
    · exact ⟨divisor1, point14_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem point15_0 : LiftedRowCover.Point M R B R₀ 10080 2 3976 5 0 divisor3 :=
  ⟨factor3, by decide, by decide⟩

theorem point15_1 : LiftedRowCover.Point M R B R₀ 10080 2 3976 5 1 divisor0 :=
  ⟨factor0, by decide, by decide⟩

theorem hole15 : Closed (3976, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 3976 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 3976 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor3, point15_0⟩
    · exact ⟨divisor0, point15_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem point16_0 : LiftedRowCover.Point M R B R₀ 10080 2 4284 14 0 divisor8 :=
  ⟨factor8, by decide, by decide⟩

theorem point16_1 : LiftedRowCover.Point M R B R₀ 10080 2 4284 14 1 divisor4 :=
  ⟨factor4, by decide, by decide⟩

theorem hole16 : Closed (4284, 14) := by
  intro n p s hn hp hs
  change s % 10080 = 4284 at hs
  change n ≠ p + Nat.fib s + 14
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 4284 14 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor8, point16_0⟩
    · exact ⟨divisor4, point16_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem point17_0 : LiftedRowCover.Point M R B R₀ 10080 2 4424 5 0 divisor2 :=
  ⟨factor2, by decide, by decide⟩

theorem point17_1 : LiftedRowCover.Point M R B R₀ 10080 2 4424 5 1 divisor0 :=
  ⟨factor0, by decide, by decide⟩

theorem hole17 : Closed (4424, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 4424 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 4424 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor2, point17_0⟩
    · exact ⟨divisor0, point17_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem point18_0 : LiftedRowCover.Point M R B R₀ 10080 2 4712 5 0 divisor0 :=
  ⟨factor0, by decide, by decide⟩

theorem point18_1 : LiftedRowCover.Point M R B R₀ 10080 2 4712 5 1 divisor1 :=
  ⟨factor1, by decide, by decide⟩

theorem hole18 : Closed (4712, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 4712 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 4712 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor0, point18_0⟩
    · exact ⟨divisor1, point18_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem point19_0 : LiftedRowCover.Point M R B R₀ 10080 2 5032 5 0 divisor0 :=
  ⟨factor0, by decide, by decide⟩

theorem point19_1 : LiftedRowCover.Point M R B R₀ 10080 2 5032 5 1 divisor1 :=
  ⟨factor1, by decide, by decide⟩

theorem hole19 : Closed (5032, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 5032 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 5032 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor0, point19_0⟩
    · exact ⟨divisor1, point19_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem point20_0 : LiftedRowCover.Point M R B R₀ 10080 2 5480 5 0 divisor0 :=
  ⟨factor0, by decide, by decide⟩

theorem point20_1 : LiftedRowCover.Point M R B R₀ 10080 2 5480 5 1 divisor2 :=
  ⟨factor2, by decide, by decide⟩

theorem hole20 : Closed (5480, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 5480 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 5480 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor0, point20_0⟩
    · exact ⟨divisor2, point20_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem closedBatch2 : ∀ y ∈ holeList2, Closed y :=
  (closed_cons hole14 (closed_cons hole15 (closed_cons hole16 (closed_cons hole17 (closed_cons hole18 (closed_cons hole19 (closed_cons hole20 closed_empty)))))))

end W39FiveRows
