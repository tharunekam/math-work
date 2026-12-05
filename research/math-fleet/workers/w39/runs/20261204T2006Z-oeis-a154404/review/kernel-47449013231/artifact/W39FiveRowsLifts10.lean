import W39FiveRowsData
import W39FiveRowsFactors1
import W39FiveRowsFactors3
import W39FiveRowsFactors2

namespace W39FiveRows

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem point70_0 : LiftedRowCover.Point M R B R₀ 10080 3 9198 14 0 divisor13 :=
  ⟨factor13, by decide, by decide⟩

theorem point70_1 : LiftedRowCover.Point M R B R₀ 10080 3 9198 14 1 divisor12 :=
  ⟨factor12, by decide, by decide⟩

theorem point70_2 : LiftedRowCover.Point M R B R₀ 10080 3 9198 14 2 divisor11 :=
  ⟨factor11, by decide, by decide⟩

theorem hole70 : Closed (9198, 14) := by
  intro n p s hn hp hs
  change s % 10080 = 9198 at hs
  change n ≠ p + Nat.fib s + 14
  have points : ∀ h < 3, ∃ q, LiftedRowCover.Point M R B R₀ 10080 3 9198 14 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨divisor13, point70_0⟩
    · exact ⟨divisor12, point70_1⟩
    · exact ⟨divisor11, point70_2⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 3) points hn hp hs

theorem point71_0 : LiftedRowCover.Point M R B R₀ 10080 3 9390 42 0 divisor17 :=
  ⟨factor17, by decide, by decide⟩

theorem point71_1 : LiftedRowCover.Point M R B R₀ 10080 3 9390 42 1 divisor18 :=
  ⟨factor18, by decide, by decide⟩

theorem point71_2 : LiftedRowCover.Point M R B R₀ 10080 3 9390 42 2 divisor19 :=
  ⟨factor19, by decide, by decide⟩

theorem hole71 : Closed (9390, 42) := by
  intro n p s hn hp hs
  change s % 10080 = 9390 at hs
  change n ≠ p + Nat.fib s + 42
  have points : ∀ h < 3, ∃ q, LiftedRowCover.Point M R B R₀ 10080 3 9390 42 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨divisor17, point71_0⟩
    · exact ⟨divisor18, point71_1⟩
    · exact ⟨divisor19, point71_2⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 3) points hn hp hs

theorem point72_0 : LiftedRowCover.Point M R B R₀ 10080 3 9684 14 0 divisor14 :=
  ⟨factor14, by decide, by decide⟩

theorem point72_1 : LiftedRowCover.Point M R B R₀ 10080 3 9684 14 1 divisor15 :=
  ⟨factor15, by decide, by decide⟩

theorem point72_2 : LiftedRowCover.Point M R B R₀ 10080 3 9684 14 2 divisor13 :=
  ⟨factor13, by decide, by decide⟩

theorem hole72 : Closed (9684, 14) := by
  intro n p s hn hp hs
  change s % 10080 = 9684 at hs
  change n ≠ p + Nat.fib s + 14
  have points : ∀ h < 3, ∃ q, LiftedRowCover.Point M R B R₀ 10080 3 9684 14 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨divisor14, point72_0⟩
    · exact ⟨divisor15, point72_1⟩
    · exact ⟨divisor13, point72_2⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 3) points hn hp hs

theorem point73_0 : LiftedRowCover.Point M R B R₀ 10080 3 9918 14 0 divisor11 :=
  ⟨factor11, by decide, by decide⟩

theorem point73_1 : LiftedRowCover.Point M R B R₀ 10080 3 9918 14 1 divisor13 :=
  ⟨factor13, by decide, by decide⟩

theorem point73_2 : LiftedRowCover.Point M R B R₀ 10080 3 9918 14 2 divisor12 :=
  ⟨factor12, by decide, by decide⟩

theorem hole73 : Closed (9918, 14) := by
  intro n p s hn hp hs
  change s % 10080 = 9918 at hs
  change n ≠ p + Nat.fib s + 14
  have points : ∀ h < 3, ∃ q, LiftedRowCover.Point M R B R₀ 10080 3 9918 14 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨divisor11, point73_0⟩
    · exact ⟨divisor13, point73_1⟩
    · exact ⟨divisor12, point73_2⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 3) points hn hp hs

theorem point74_0 : LiftedRowCover.Point M R B R₀ 10080 4 824 5 0 divisor32 :=
  ⟨factor32, by decide, by decide⟩

theorem point74_1 : LiftedRowCover.Point M R B R₀ 10080 4 824 5 1 divisor29 :=
  ⟨factor29, by decide, by decide⟩

theorem point74_2 : LiftedRowCover.Point M R B R₀ 10080 4 824 5 2 divisor30 :=
  ⟨factor30, by decide, by decide⟩

theorem point74_3 : LiftedRowCover.Point M R B R₀ 10080 4 824 5 3 divisor31 :=
  ⟨factor31, by decide, by decide⟩

theorem hole74 : Closed (824, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 824 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 4, ∃ q, LiftedRowCover.Point M R B R₀ 10080 4 824 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨divisor32, point74_0⟩
    · exact ⟨divisor29, point74_1⟩
    · exact ⟨divisor30, point74_2⟩
    · exact ⟨divisor31, point74_3⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 4) points hn hp hs

theorem point75_0 : LiftedRowCover.Point M R B R₀ 10080 4 2104 5 0 divisor34 :=
  ⟨factor34, by decide, by decide⟩

theorem point75_1 : LiftedRowCover.Point M R B R₀ 10080 4 2104 5 1 divisor29 :=
  ⟨factor29, by decide, by decide⟩

theorem point75_2 : LiftedRowCover.Point M R B R₀ 10080 4 2104 5 2 divisor35 :=
  ⟨factor35, by decide, by decide⟩

theorem point75_3 : LiftedRowCover.Point M R B R₀ 10080 4 2104 5 3 divisor33 :=
  ⟨factor33, by decide, by decide⟩

theorem hole75 : Closed (2104, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 2104 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 4, ∃ q, LiftedRowCover.Point M R B R₀ 10080 4 2104 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨divisor34, point75_0⟩
    · exact ⟨divisor29, point75_1⟩
    · exact ⟨divisor35, point75_2⟩
    · exact ⟨divisor33, point75_3⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 4) points hn hp hs

theorem point76_0 : LiftedRowCover.Point M R B R₀ 10080 4 2840 5 0 divisor29 :=
  ⟨factor29, by decide, by decide⟩

theorem point76_1 : LiftedRowCover.Point M R B R₀ 10080 4 2840 5 1 divisor30 :=
  ⟨factor30, by decide, by decide⟩

theorem point76_2 : LiftedRowCover.Point M R B R₀ 10080 4 2840 5 2 divisor31 :=
  ⟨factor31, by decide, by decide⟩

theorem point76_3 : LiftedRowCover.Point M R B R₀ 10080 4 2840 5 3 divisor32 :=
  ⟨factor32, by decide, by decide⟩

theorem hole76 : Closed (2840, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 2840 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 4, ∃ q, LiftedRowCover.Point M R B R₀ 10080 4 2840 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨divisor29, point76_0⟩
    · exact ⟨divisor30, point76_1⟩
    · exact ⟨divisor31, point76_2⟩
    · exact ⟨divisor32, point76_3⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 4) points hn hp hs

theorem closedBatch10 : ∀ y ∈ holeList10, Closed y :=
  (closed_cons hole70 (closed_cons hole71 (closed_cons hole72 (closed_cons hole73 (closed_cons hole74 (closed_cons hole75 (closed_cons hole76 closed_empty)))))))

end W39FiveRows
