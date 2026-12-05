import W39FiveRowsData
import W39FiveRowsFactors1
import W39FiveRowsFactors2

namespace W39FiveRows

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem point42_0 : LiftedRowCover.Point M R B R₀ 10080 3 1278 14 0 divisor11 :=
  ⟨factor11, by decide, by decide⟩

theorem point42_1 : LiftedRowCover.Point M R B R₀ 10080 3 1278 14 1 divisor13 :=
  ⟨factor13, by decide, by decide⟩

theorem point42_2 : LiftedRowCover.Point M R B R₀ 10080 3 1278 14 2 divisor12 :=
  ⟨factor12, by decide, by decide⟩

theorem hole42 : Closed (1278, 14) := by
  intro n p s hn hp hs
  change s % 10080 = 1278 at hs
  change n ≠ p + Nat.fib s + 14
  have points : ∀ h < 3, ∃ q, LiftedRowCover.Point M R B R₀ 10080 3 1278 14 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨divisor11, point42_0⟩
    · exact ⟨divisor13, point42_1⟩
    · exact ⟨divisor12, point42_2⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 3) points hn hp hs

theorem point43_0 : LiftedRowCover.Point M R B R₀ 10080 3 1326 42 0 divisor18 :=
  ⟨factor18, by decide, by decide⟩

theorem point43_1 : LiftedRowCover.Point M R B R₀ 10080 3 1326 42 1 divisor19 :=
  ⟨factor19, by decide, by decide⟩

theorem point43_2 : LiftedRowCover.Point M R B R₀ 10080 3 1326 42 2 divisor17 :=
  ⟨factor17, by decide, by decide⟩

theorem hole43 : Closed (1326, 42) := by
  intro n p s hn hp hs
  change s % 10080 = 1326 at hs
  change n ≠ p + Nat.fib s + 42
  have points : ∀ h < 3, ∃ q, LiftedRowCover.Point M R B R₀ 10080 3 1326 42 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨divisor18, point43_0⟩
    · exact ⟨divisor19, point43_1⟩
    · exact ⟨divisor17, point43_2⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 3) points hn hp hs

theorem point44_0 : LiftedRowCover.Point M R B R₀ 10080 3 1638 14 0 divisor13 :=
  ⟨factor13, by decide, by decide⟩

theorem point44_1 : LiftedRowCover.Point M R B R₀ 10080 3 1638 14 1 divisor12 :=
  ⟨factor12, by decide, by decide⟩

theorem point44_2 : LiftedRowCover.Point M R B R₀ 10080 3 1638 14 2 divisor11 :=
  ⟨factor11, by decide, by decide⟩

theorem hole44 : Closed (1638, 14) := by
  intro n p s hn hp hs
  change s % 10080 = 1638 at hs
  change n ≠ p + Nat.fib s + 14
  have points : ∀ h < 3, ∃ q, LiftedRowCover.Point M R B R₀ 10080 3 1638 14 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨divisor13, point44_0⟩
    · exact ⟨divisor12, point44_1⟩
    · exact ⟨divisor11, point44_2⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 3) points hn hp hs

theorem point45_0 : LiftedRowCover.Point M R B R₀ 10080 3 1908 14 0 divisor14 :=
  ⟨factor14, by decide, by decide⟩

theorem point45_1 : LiftedRowCover.Point M R B R₀ 10080 3 1908 14 1 divisor15 :=
  ⟨factor15, by decide, by decide⟩

theorem point45_2 : LiftedRowCover.Point M R B R₀ 10080 3 1908 14 2 divisor13 :=
  ⟨factor13, by decide, by decide⟩

theorem hole45 : Closed (1908, 14) := by
  intro n p s hn hp hs
  change s % 10080 = 1908 at hs
  change n ≠ p + Nat.fib s + 14
  have points : ∀ h < 3, ∃ q, LiftedRowCover.Point M R B R₀ 10080 3 1908 14 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨divisor14, point45_0⟩
    · exact ⟨divisor15, point45_1⟩
    · exact ⟨divisor13, point45_2⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 3) points hn hp hs

theorem point46_0 : LiftedRowCover.Point M R B R₀ 10080 3 2202 42 0 divisor21 :=
  ⟨factor21, by decide, by decide⟩

theorem point46_1 : LiftedRowCover.Point M R B R₀ 10080 3 2202 42 1 divisor20 :=
  ⟨factor20, by decide, by decide⟩

theorem point46_2 : LiftedRowCover.Point M R B R₀ 10080 3 2202 42 2 divisor28 :=
  ⟨factor28, by decide, by decide⟩

theorem hole46 : Closed (2202, 42) := by
  intro n p s hn hp hs
  change s % 10080 = 2202 at hs
  change n ≠ p + Nat.fib s + 42
  have points : ∀ h < 3, ∃ q, LiftedRowCover.Point M R B R₀ 10080 3 2202 42 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨divisor21, point46_0⟩
    · exact ⟨divisor20, point46_1⟩
    · exact ⟨divisor28, point46_2⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 3) points hn hp hs

theorem point47_0 : LiftedRowCover.Point M R B R₀ 10080 3 2334 42 0 divisor19 :=
  ⟨factor19, by decide, by decide⟩

theorem point47_1 : LiftedRowCover.Point M R B R₀ 10080 3 2334 42 1 divisor17 :=
  ⟨factor17, by decide, by decide⟩

theorem point47_2 : LiftedRowCover.Point M R B R₀ 10080 3 2334 42 2 divisor18 :=
  ⟨factor18, by decide, by decide⟩

theorem hole47 : Closed (2334, 42) := by
  intro n p s hn hp hs
  change s % 10080 = 2334 at hs
  change n ≠ p + Nat.fib s + 42
  have points : ∀ h < 3, ∃ q, LiftedRowCover.Point M R B R₀ 10080 3 2334 42 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨divisor19, point47_0⟩
    · exact ⟨divisor17, point47_1⟩
    · exact ⟨divisor18, point47_2⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 3) points hn hp hs

theorem point48_0 : LiftedRowCover.Point M R B R₀ 10080 3 2358 14 0 divisor11 :=
  ⟨factor11, by decide, by decide⟩

theorem point48_1 : LiftedRowCover.Point M R B R₀ 10080 3 2358 14 1 divisor13 :=
  ⟨factor13, by decide, by decide⟩

theorem point48_2 : LiftedRowCover.Point M R B R₀ 10080 3 2358 14 2 divisor12 :=
  ⟨factor12, by decide, by decide⟩

theorem hole48 : Closed (2358, 14) := by
  intro n p s hn hp hs
  change s % 10080 = 2358 at hs
  change n ≠ p + Nat.fib s + 14
  have points : ∀ h < 3, ∃ q, LiftedRowCover.Point M R B R₀ 10080 3 2358 14 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨divisor11, point48_0⟩
    · exact ⟨divisor13, point48_1⟩
    · exact ⟨divisor12, point48_2⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 3) points hn hp hs

theorem closedBatch6 : ∀ y ∈ holeList6, Closed y :=
  (closed_cons hole42 (closed_cons hole43 (closed_cons hole44 (closed_cons hole45 (closed_cons hole46 (closed_cons hole47 (closed_cons hole48 closed_empty)))))))

end W39FiveRows
