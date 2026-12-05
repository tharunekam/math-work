import W39FiveRowsData
import W39FiveRowsFactors0
import W39FiveRowsFactors2
import W39FiveRowsFactors1

namespace W39FiveRows

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem point35_0 : LiftedRowCover.Point M R B R₀ 10080 2 9512 5 0 divisor0 :=
  ⟨factor0, by decide, by decide⟩

theorem point35_1 : LiftedRowCover.Point M R B R₀ 10080 2 9512 5 1 divisor1 :=
  ⟨factor1, by decide, by decide⟩

theorem hole35 : Closed (9512, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 9512 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 9512 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor0, point35_0⟩
    · exact ⟨divisor1, point35_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem point36_0 : LiftedRowCover.Point M R B R₀ 10080 2 9736 5 0 divisor3 :=
  ⟨factor3, by decide, by decide⟩

theorem point36_1 : LiftedRowCover.Point M R B R₀ 10080 2 9736 5 1 divisor0 :=
  ⟨factor0, by decide, by decide⟩

theorem hole36 : Closed (9736, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 9736 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 9736 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor3, point36_0⟩
    · exact ⟨divisor0, point36_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem point37_0 : LiftedRowCover.Point M R B R₀ 10080 2 9800 5 0 divisor2 :=
  ⟨factor2, by decide, by decide⟩

theorem point37_1 : LiftedRowCover.Point M R B R₀ 10080 2 9800 5 1 divisor0 :=
  ⟨factor0, by decide, by decide⟩

theorem hole37 : Closed (9800, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 9800 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 9800 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor2, point37_0⟩
    · exact ⟨divisor0, point37_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem point38_0 : LiftedRowCover.Point M R B R₀ 10080 2 10044 14 0 divisor7 :=
  ⟨factor7, by decide, by decide⟩

theorem point38_1 : LiftedRowCover.Point M R B R₀ 10080 2 10044 14 1 divisor4 :=
  ⟨factor4, by decide, by decide⟩

theorem hole38 : Closed (10044, 14) := by
  intro n p s hn hp hs
  change s % 10080 = 10044 at hs
  change n ≠ p + Nat.fib s + 14
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 10044 14 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor7, point38_0⟩
    · exact ⟨divisor4, point38_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem point39_0 : LiftedRowCover.Point M R B R₀ 10080 3 186 42 0 divisor20 :=
  ⟨factor20, by decide, by decide⟩

theorem point39_1 : LiftedRowCover.Point M R B R₀ 10080 3 186 42 1 divisor23 :=
  ⟨factor23, by decide, by decide⟩

theorem point39_2 : LiftedRowCover.Point M R B R₀ 10080 3 186 42 2 divisor21 :=
  ⟨factor21, by decide, by decide⟩

theorem hole39 : Closed (186, 42) := by
  intro n p s hn hp hs
  change s % 10080 = 186 at hs
  change n ≠ p + Nat.fib s + 42
  have points : ∀ h < 3, ∃ q, LiftedRowCover.Point M R B R₀ 10080 3 186 42 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨divisor20, point39_0⟩
    · exact ⟨divisor23, point39_1⟩
    · exact ⟨divisor21, point39_2⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 3) points hn hp hs

theorem point40_0 : LiftedRowCover.Point M R B R₀ 10080 3 468 14 0 divisor13 :=
  ⟨factor13, by decide, by decide⟩

theorem point40_1 : LiftedRowCover.Point M R B R₀ 10080 3 468 14 1 divisor14 :=
  ⟨factor14, by decide, by decide⟩

theorem point40_2 : LiftedRowCover.Point M R B R₀ 10080 3 468 14 2 divisor15 :=
  ⟨factor15, by decide, by decide⟩

theorem hole40 : Closed (468, 14) := by
  intro n p s hn hp hs
  change s % 10080 = 468 at hs
  change n ≠ p + Nat.fib s + 14
  have points : ∀ h < 3, ∃ q, LiftedRowCover.Point M R B R₀ 10080 3 468 14 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨divisor13, point40_0⟩
    · exact ⟨divisor14, point40_1⟩
    · exact ⟨divisor15, point40_2⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 3) points hn hp hs

theorem point41_0 : LiftedRowCover.Point M R B R₀ 10080 3 1194 42 0 divisor25 :=
  ⟨factor25, by decide, by decide⟩

theorem point41_1 : LiftedRowCover.Point M R B R₀ 10080 3 1194 42 1 divisor27 :=
  ⟨factor27, by decide, by decide⟩

theorem point41_2 : LiftedRowCover.Point M R B R₀ 10080 3 1194 42 2 divisor20 :=
  ⟨factor20, by decide, by decide⟩

theorem hole41 : Closed (1194, 42) := by
  intro n p s hn hp hs
  change s % 10080 = 1194 at hs
  change n ≠ p + Nat.fib s + 42
  have points : ∀ h < 3, ∃ q, LiftedRowCover.Point M R B R₀ 10080 3 1194 42 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨divisor25, point41_0⟩
    · exact ⟨divisor27, point41_1⟩
    · exact ⟨divisor20, point41_2⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 3) points hn hp hs

theorem closedBatch5 : ∀ y ∈ holeList5, Closed y :=
  (closed_cons hole35 (closed_cons hole36 (closed_cons hole37 (closed_cons hole38 (closed_cons hole39 (closed_cons hole40 (closed_cons hole41 closed_empty)))))))

end W39FiveRows
