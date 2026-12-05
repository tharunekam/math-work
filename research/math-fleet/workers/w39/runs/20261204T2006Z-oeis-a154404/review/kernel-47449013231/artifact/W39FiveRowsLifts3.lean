import W39FiveRowsData
import W39FiveRowsFactors0
import W39FiveRowsFactors1

namespace W39FiveRows

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem point21_0 : LiftedRowCover.Point M R B R₀ 10080 2 5864 5 0 divisor0 :=
  ⟨factor0, by decide, by decide⟩

theorem point21_1 : LiftedRowCover.Point M R B R₀ 10080 2 5864 5 1 divisor2 :=
  ⟨factor2, by decide, by decide⟩

theorem hole21 : Closed (5864, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 5864 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 5864 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor0, point21_0⟩
    · exact ⟨divisor2, point21_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem point22_0 : LiftedRowCover.Point M R B R₀ 10080 2 5992 5 0 divisor0 :=
  ⟨factor0, by decide, by decide⟩

theorem point22_1 : LiftedRowCover.Point M R B R₀ 10080 2 5992 5 1 divisor1 :=
  ⟨factor1, by decide, by decide⟩

theorem hole22 : Closed (5992, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 5992 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 5992 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor0, point22_0⟩
    · exact ⟨divisor1, point22_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem point23_0 : LiftedRowCover.Point M R B R₀ 10080 2 6440 5 0 divisor0 :=
  ⟨factor0, by decide, by decide⟩

theorem point23_1 : LiftedRowCover.Point M R B R₀ 10080 2 6440 5 1 divisor2 :=
  ⟨factor2, by decide, by decide⟩

theorem hole23 : Closed (6440, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 6440 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 6440 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor0, point23_0⟩
    · exact ⟨divisor2, point23_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem point24_0 : LiftedRowCover.Point M R B R₀ 10080 2 6472 5 0 divisor1 :=
  ⟨factor1, by decide, by decide⟩

theorem point24_1 : LiftedRowCover.Point M R B R₀ 10080 2 6472 5 1 divisor0 :=
  ⟨factor0, by decide, by decide⟩

theorem hole24 : Closed (6472, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 6472 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 6472 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor1, point24_0⟩
    · exact ⟨divisor0, point24_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem point25_0 : LiftedRowCover.Point M R B R₀ 10080 2 7164 14 0 divisor10 :=
  ⟨factor10, by decide, by decide⟩

theorem point25_1 : LiftedRowCover.Point M R B R₀ 10080 2 7164 14 1 divisor4 :=
  ⟨factor4, by decide, by decide⟩

theorem hole25 : Closed (7164, 14) := by
  intro n p s hn hp hs
  change s % 10080 = 7164 at hs
  change n ≠ p + Nat.fib s + 14
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 7164 14 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor10, point25_0⟩
    · exact ⟨divisor4, point25_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem point26_0 : LiftedRowCover.Point M R B R₀ 10080 2 7336 5 0 divisor0 :=
  ⟨factor0, by decide, by decide⟩

theorem point26_1 : LiftedRowCover.Point M R B R₀ 10080 2 7336 5 1 divisor3 :=
  ⟨factor3, by decide, by decide⟩

theorem hole26 : Closed (7336, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 7336 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 7336 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor0, point26_0⟩
    · exact ⟨divisor3, point26_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem point27_0 : LiftedRowCover.Point M R B R₀ 10080 2 7784 5 0 divisor0 :=
  ⟨factor0, by decide, by decide⟩

theorem point27_1 : LiftedRowCover.Point M R B R₀ 10080 2 7784 5 1 divisor2 :=
  ⟨factor2, by decide, by decide⟩

theorem hole27 : Closed (7784, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 7784 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 7784 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor0, point27_0⟩
    · exact ⟨divisor2, point27_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem closedBatch3 : ∀ y ∈ holeList3, Closed y :=
  (closed_cons hole21 (closed_cons hole22 (closed_cons hole23 (closed_cons hole24 (closed_cons hole25 (closed_cons hole26 (closed_cons hole27 closed_empty)))))))

end W39FiveRows
