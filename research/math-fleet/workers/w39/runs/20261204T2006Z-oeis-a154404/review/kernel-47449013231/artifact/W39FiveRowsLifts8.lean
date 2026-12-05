import W39FiveRowsData
import W39FiveRowsFactors1
import W39FiveRowsFactors2

namespace W39FiveRows

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem point56_0 : LiftedRowCover.Point M R B R₀ 10080 3 4350 42 0 divisor18 :=
  ⟨factor18, by decide, by decide⟩

theorem point56_1 : LiftedRowCover.Point M R B R₀ 10080 3 4350 42 1 divisor19 :=
  ⟨factor19, by decide, by decide⟩

theorem point56_2 : LiftedRowCover.Point M R B R₀ 10080 3 4350 42 2 divisor17 :=
  ⟨factor17, by decide, by decide⟩

theorem hole56 : Closed (4350, 42) := by
  intro n p s hn hp hs
  change s % 10080 = 4350 at hs
  change n ≠ p + Nat.fib s + 42
  have points : ∀ h < 3, ∃ q, LiftedRowCover.Point M R B R₀ 10080 3 4350 42 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨divisor18, point56_0⟩
    · exact ⟨divisor19, point56_1⟩
    · exact ⟨divisor17, point56_2⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 3) points hn hp hs

theorem point57_0 : LiftedRowCover.Point M R B R₀ 10080 3 4788 14 0 divisor13 :=
  ⟨factor13, by decide, by decide⟩

theorem point57_1 : LiftedRowCover.Point M R B R₀ 10080 3 4788 14 1 divisor14 :=
  ⟨factor14, by decide, by decide⟩

theorem point57_2 : LiftedRowCover.Point M R B R₀ 10080 3 4788 14 2 divisor15 :=
  ⟨factor15, by decide, by decide⟩

theorem hole57 : Closed (4788, 14) := by
  intro n p s hn hp hs
  change s % 10080 = 4788 at hs
  change n ≠ p + Nat.fib s + 14
  have points : ∀ h < 3, ∃ q, LiftedRowCover.Point M R B R₀ 10080 3 4788 14 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨divisor13, point57_0⟩
    · exact ⟨divisor14, point57_1⟩
    · exact ⟨divisor15, point57_2⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 3) points hn hp hs

theorem point58_0 : LiftedRowCover.Point M R B R₀ 10080 3 4878 14 0 divisor13 :=
  ⟨factor13, by decide, by decide⟩

theorem point58_1 : LiftedRowCover.Point M R B R₀ 10080 3 4878 14 1 divisor12 :=
  ⟨factor12, by decide, by decide⟩

theorem point58_2 : LiftedRowCover.Point M R B R₀ 10080 3 4878 14 2 divisor11 :=
  ⟨factor11, by decide, by decide⟩

theorem hole58 : Closed (4878, 14) := by
  intro n p s hn hp hs
  change s % 10080 = 4878 at hs
  change n ≠ p + Nat.fib s + 14
  have points : ∀ h < 3, ∃ q, LiftedRowCover.Point M R B R₀ 10080 3 4878 14 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨divisor13, point58_0⟩
    · exact ⟨divisor12, point58_1⟩
    · exact ⟨divisor11, point58_2⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 3) points hn hp hs

theorem point59_0 : LiftedRowCover.Point M R B R₀ 10080 3 5226 42 0 divisor26 :=
  ⟨factor26, by decide, by decide⟩

theorem point59_1 : LiftedRowCover.Point M R B R₀ 10080 3 5226 42 1 divisor20 :=
  ⟨factor20, by decide, by decide⟩

theorem point59_2 : LiftedRowCover.Point M R B R₀ 10080 3 5226 42 2 divisor23 :=
  ⟨factor23, by decide, by decide⟩

theorem hole59 : Closed (5226, 42) := by
  intro n p s hn hp hs
  change s % 10080 = 5226 at hs
  change n ≠ p + Nat.fib s + 42
  have points : ∀ h < 3, ∃ q, LiftedRowCover.Point M R B R₀ 10080 3 5226 42 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨divisor26, point59_0⟩
    · exact ⟨divisor20, point59_1⟩
    · exact ⟨divisor23, point59_2⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 3) points hn hp hs

theorem point60_0 : LiftedRowCover.Point M R B R₀ 10080 3 5364 14 0 divisor14 :=
  ⟨factor14, by decide, by decide⟩

theorem point60_1 : LiftedRowCover.Point M R B R₀ 10080 3 5364 14 1 divisor15 :=
  ⟨factor15, by decide, by decide⟩

theorem point60_2 : LiftedRowCover.Point M R B R₀ 10080 3 5364 14 2 divisor13 :=
  ⟨factor13, by decide, by decide⟩

theorem hole60 : Closed (5364, 14) := by
  intro n p s hn hp hs
  change s % 10080 = 5364 at hs
  change n ≠ p + Nat.fib s + 14
  have points : ∀ h < 3, ∃ q, LiftedRowCover.Point M R B R₀ 10080 3 5364 14 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨divisor14, point60_0⟩
    · exact ⟨divisor15, point60_1⟩
    · exact ⟨divisor13, point60_2⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 3) points hn hp hs

theorem point61_0 : LiftedRowCover.Point M R B R₀ 10080 3 6234 42 0 divisor20 :=
  ⟨factor20, by decide, by decide⟩

theorem point61_1 : LiftedRowCover.Point M R B R₀ 10080 3 6234 42 1 divisor25 :=
  ⟨factor25, by decide, by decide⟩

theorem point61_2 : LiftedRowCover.Point M R B R₀ 10080 3 6234 42 2 divisor21 :=
  ⟨factor21, by decide, by decide⟩

theorem hole61 : Closed (6234, 42) := by
  intro n p s hn hp hs
  change s % 10080 = 6234 at hs
  change n ≠ p + Nat.fib s + 42
  have points : ∀ h < 3, ∃ q, LiftedRowCover.Point M R B R₀ 10080 3 6234 42 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨divisor20, point61_0⟩
    · exact ⟨divisor25, point61_1⟩
    · exact ⟨divisor21, point61_2⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 3) points hn hp hs

theorem point62_0 : LiftedRowCover.Point M R B R₀ 10080 3 6318 14 0 divisor12 :=
  ⟨factor12, by decide, by decide⟩

theorem point62_1 : LiftedRowCover.Point M R B R₀ 10080 3 6318 14 1 divisor11 :=
  ⟨factor11, by decide, by decide⟩

theorem point62_2 : LiftedRowCover.Point M R B R₀ 10080 3 6318 14 2 divisor13 :=
  ⟨factor13, by decide, by decide⟩

theorem hole62 : Closed (6318, 14) := by
  intro n p s hn hp hs
  change s % 10080 = 6318 at hs
  change n ≠ p + Nat.fib s + 14
  have points : ∀ h < 3, ∃ q, LiftedRowCover.Point M R B R₀ 10080 3 6318 14 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨divisor12, point62_0⟩
    · exact ⟨divisor11, point62_1⟩
    · exact ⟨divisor13, point62_2⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 3) points hn hp hs

theorem closedBatch8 : ∀ y ∈ holeList8, Closed y :=
  (closed_cons hole56 (closed_cons hole57 (closed_cons hole58 (closed_cons hole59 (closed_cons hole60 (closed_cons hole61 (closed_cons hole62 closed_empty)))))))

end W39FiveRows
