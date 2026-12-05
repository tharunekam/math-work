import W39FiveRowsData
import W39FiveRowsFactors4
import W39FiveRowsFactors5

namespace W39FiveRows

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem point84_0 : LiftedRowCover.Point M R B R₀ 10080 5 1508 1 0 divisor41 :=
  ⟨factor41, by decide, by decide⟩

theorem point84_1 : LiftedRowCover.Point M R B R₀ 10080 5 1508 1 1 divisor44 :=
  ⟨factor44, by decide, by decide⟩

theorem point84_2 : LiftedRowCover.Point M R B R₀ 10080 5 1508 1 2 divisor40 :=
  ⟨factor40, by decide, by decide⟩

theorem point84_3 : LiftedRowCover.Point M R B R₀ 10080 5 1508 1 3 divisor43 :=
  ⟨factor43, by decide, by decide⟩

theorem point84_4 : LiftedRowCover.Point M R B R₀ 10080 5 1508 1 4 divisor42 :=
  ⟨factor42, by decide, by decide⟩

theorem hole84 : Closed (1508, 1) := by
  intro n p s hn hp hs
  change s % 10080 = 1508 at hs
  change n ≠ p + Nat.fib s + 1
  have points : ∀ h < 5, ∃ q, LiftedRowCover.Point M R B R₀ 10080 5 1508 1 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact ⟨divisor41, point84_0⟩
    · exact ⟨divisor44, point84_1⟩
    · exact ⟨divisor40, point84_2⟩
    · exact ⟨divisor43, point84_3⟩
    · exact ⟨divisor42, point84_4⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 5) points hn hp hs

theorem point85_0 : LiftedRowCover.Point M R B R₀ 10080 5 2348 1 0 divisor43 :=
  ⟨factor43, by decide, by decide⟩

theorem point85_1 : LiftedRowCover.Point M R B R₀ 10080 5 2348 1 1 divisor42 :=
  ⟨factor42, by decide, by decide⟩

theorem point85_2 : LiftedRowCover.Point M R B R₀ 10080 5 2348 1 2 divisor41 :=
  ⟨factor41, by decide, by decide⟩

theorem point85_3 : LiftedRowCover.Point M R B R₀ 10080 5 2348 1 3 divisor44 :=
  ⟨factor44, by decide, by decide⟩

theorem point85_4 : LiftedRowCover.Point M R B R₀ 10080 5 2348 1 4 divisor40 :=
  ⟨factor40, by decide, by decide⟩

theorem hole85 : Closed (2348, 1) := by
  intro n p s hn hp hs
  change s % 10080 = 2348 at hs
  change n ≠ p + Nat.fib s + 1
  have points : ∀ h < 5, ∃ q, LiftedRowCover.Point M R B R₀ 10080 5 2348 1 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact ⟨divisor43, point85_0⟩
    · exact ⟨divisor42, point85_1⟩
    · exact ⟨divisor41, point85_2⟩
    · exact ⟨divisor44, point85_3⟩
    · exact ⟨divisor40, point85_4⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 5) points hn hp hs

theorem point86_0 : LiftedRowCover.Point M R B R₀ 10080 5 4868 1 0 divisor40 :=
  ⟨factor40, by decide, by decide⟩

theorem point86_1 : LiftedRowCover.Point M R B R₀ 10080 5 4868 1 1 divisor43 :=
  ⟨factor43, by decide, by decide⟩

theorem point86_2 : LiftedRowCover.Point M R B R₀ 10080 5 4868 1 2 divisor42 :=
  ⟨factor42, by decide, by decide⟩

theorem point86_3 : LiftedRowCover.Point M R B R₀ 10080 5 4868 1 3 divisor41 :=
  ⟨factor41, by decide, by decide⟩

theorem point86_4 : LiftedRowCover.Point M R B R₀ 10080 5 4868 1 4 divisor44 :=
  ⟨factor44, by decide, by decide⟩

theorem hole86 : Closed (4868, 1) := by
  intro n p s hn hp hs
  change s % 10080 = 4868 at hs
  change n ≠ p + Nat.fib s + 1
  have points : ∀ h < 5, ∃ q, LiftedRowCover.Point M R B R₀ 10080 5 4868 1 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact ⟨divisor40, point86_0⟩
    · exact ⟨divisor43, point86_1⟩
    · exact ⟨divisor42, point86_2⟩
    · exact ⟨divisor41, point86_3⟩
    · exact ⟨divisor44, point86_4⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 5) points hn hp hs

theorem point87_0 : LiftedRowCover.Point M R B R₀ 10080 5 6548 1 0 divisor43 :=
  ⟨factor43, by decide, by decide⟩

theorem point87_1 : LiftedRowCover.Point M R B R₀ 10080 5 6548 1 1 divisor42 :=
  ⟨factor42, by decide, by decide⟩

theorem point87_2 : LiftedRowCover.Point M R B R₀ 10080 5 6548 1 2 divisor41 :=
  ⟨factor41, by decide, by decide⟩

theorem point87_3 : LiftedRowCover.Point M R B R₀ 10080 5 6548 1 3 divisor44 :=
  ⟨factor44, by decide, by decide⟩

theorem point87_4 : LiftedRowCover.Point M R B R₀ 10080 5 6548 1 4 divisor40 :=
  ⟨factor40, by decide, by decide⟩

theorem hole87 : Closed (6548, 1) := by
  intro n p s hn hp hs
  change s % 10080 = 6548 at hs
  change n ≠ p + Nat.fib s + 1
  have points : ∀ h < 5, ∃ q, LiftedRowCover.Point M R B R₀ 10080 5 6548 1 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact ⟨divisor43, point87_0⟩
    · exact ⟨divisor42, point87_1⟩
    · exact ⟨divisor41, point87_2⟩
    · exact ⟨divisor44, point87_3⟩
    · exact ⟨divisor40, point87_4⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 5) points hn hp hs

theorem point88_0 : LiftedRowCover.Point M R B R₀ 10080 5 7388 1 0 divisor44 :=
  ⟨factor44, by decide, by decide⟩

theorem point88_1 : LiftedRowCover.Point M R B R₀ 10080 5 7388 1 1 divisor40 :=
  ⟨factor40, by decide, by decide⟩

theorem point88_2 : LiftedRowCover.Point M R B R₀ 10080 5 7388 1 2 divisor43 :=
  ⟨factor43, by decide, by decide⟩

theorem point88_3 : LiftedRowCover.Point M R B R₀ 10080 5 7388 1 3 divisor42 :=
  ⟨factor42, by decide, by decide⟩

theorem point88_4 : LiftedRowCover.Point M R B R₀ 10080 5 7388 1 4 divisor41 :=
  ⟨factor41, by decide, by decide⟩

theorem hole88 : Closed (7388, 1) := by
  intro n p s hn hp hs
  change s % 10080 = 7388 at hs
  change n ≠ p + Nat.fib s + 1
  have points : ∀ h < 5, ∃ q, LiftedRowCover.Point M R B R₀ 10080 5 7388 1 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact ⟨divisor44, point88_0⟩
    · exact ⟨divisor40, point88_1⟩
    · exact ⟨divisor43, point88_2⟩
    · exact ⟨divisor42, point88_3⟩
    · exact ⟨divisor41, point88_4⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 5) points hn hp hs

theorem point89_0 : LiftedRowCover.Point M R B R₀ 10080 5 9140 5 0 divisor53 :=
  ⟨factor53, by decide, by decide⟩

theorem point89_1 : LiftedRowCover.Point M R B R₀ 10080 5 9140 5 1 divisor59 :=
  ⟨factor59, by decide, by decide⟩

theorem point89_2 : LiftedRowCover.Point M R B R₀ 10080 5 9140 5 2 divisor54 :=
  ⟨factor54, by decide, by decide⟩

theorem point89_3 : LiftedRowCover.Point M R B R₀ 10080 5 9140 5 3 divisor58 :=
  ⟨factor58, by decide, by decide⟩

theorem point89_4 : LiftedRowCover.Point M R B R₀ 10080 5 9140 5 4 divisor55 :=
  ⟨factor55, by decide, by decide⟩

theorem hole89 : Closed (9140, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 9140 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 5, ∃ q, LiftedRowCover.Point M R B R₀ 10080 5 9140 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact ⟨divisor53, point89_0⟩
    · exact ⟨divisor59, point89_1⟩
    · exact ⟨divisor54, point89_2⟩
    · exact ⟨divisor58, point89_3⟩
    · exact ⟨divisor55, point89_4⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 5) points hn hp hs

theorem point90_0 : LiftedRowCover.Point M R B R₀ 10080 5 9908 1 0 divisor41 :=
  ⟨factor41, by decide, by decide⟩

theorem point90_1 : LiftedRowCover.Point M R B R₀ 10080 5 9908 1 1 divisor44 :=
  ⟨factor44, by decide, by decide⟩

theorem point90_2 : LiftedRowCover.Point M R B R₀ 10080 5 9908 1 2 divisor40 :=
  ⟨factor40, by decide, by decide⟩

theorem point90_3 : LiftedRowCover.Point M R B R₀ 10080 5 9908 1 3 divisor43 :=
  ⟨factor43, by decide, by decide⟩

theorem point90_4 : LiftedRowCover.Point M R B R₀ 10080 5 9908 1 4 divisor42 :=
  ⟨factor42, by decide, by decide⟩

theorem hole90 : Closed (9908, 1) := by
  intro n p s hn hp hs
  change s % 10080 = 9908 at hs
  change n ≠ p + Nat.fib s + 1
  have points : ∀ h < 5, ∃ q, LiftedRowCover.Point M R B R₀ 10080 5 9908 1 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact ⟨divisor41, point90_0⟩
    · exact ⟨divisor44, point90_1⟩
    · exact ⟨divisor40, point90_2⟩
    · exact ⟨divisor43, point90_3⟩
    · exact ⟨divisor42, point90_4⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 5) points hn hp hs

theorem closedBatch12 : ∀ y ∈ holeList12, Closed y :=
  (closed_cons hole84 (closed_cons hole85 (closed_cons hole86 (closed_cons hole87 (closed_cons hole88 (closed_cons hole89 (closed_cons hole90 closed_empty)))))))

end W39FiveRows
