import W39FiveRowsData
import W39FiveRowsFactors1
import W39FiveRowsFactors2

namespace W39FiveRows

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem point63_0 : LiftedRowCover.Point M R B R₀ 10080 3 6366 42 0 divisor17 :=
  ⟨factor17, by decide, by decide⟩

theorem point63_1 : LiftedRowCover.Point M R B R₀ 10080 3 6366 42 1 divisor18 :=
  ⟨factor18, by decide, by decide⟩

theorem point63_2 : LiftedRowCover.Point M R B R₀ 10080 3 6366 42 2 divisor19 :=
  ⟨factor19, by decide, by decide⟩

theorem hole63 : Closed (6366, 42) := by
  intro n p s hn hp hs
  change s % 10080 = 6366 at hs
  change n ≠ p + Nat.fib s + 42
  have points : ∀ h < 3, ∃ q, LiftedRowCover.Point M R B R₀ 10080 3 6366 42 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨divisor17, point63_0⟩
    · exact ⟨divisor18, point63_1⟩
    · exact ⟨divisor19, point63_2⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 3) points hn hp hs

theorem point64_0 : LiftedRowCover.Point M R B R₀ 10080 3 6678 14 0 divisor11 :=
  ⟨factor11, by decide, by decide⟩

theorem point64_1 : LiftedRowCover.Point M R B R₀ 10080 3 6678 14 1 divisor13 :=
  ⟨factor13, by decide, by decide⟩

theorem point64_2 : LiftedRowCover.Point M R B R₀ 10080 3 6678 14 2 divisor12 :=
  ⟨factor12, by decide, by decide⟩

theorem hole64 : Closed (6678, 14) := by
  intro n p s hn hp hs
  change s % 10080 = 6678 at hs
  change n ≠ p + Nat.fib s + 14
  have points : ∀ h < 3, ∃ q, LiftedRowCover.Point M R B R₀ 10080 3 6678 14 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨divisor11, point64_0⟩
    · exact ⟨divisor13, point64_1⟩
    · exact ⟨divisor12, point64_2⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 3) points hn hp hs

theorem point65_0 : LiftedRowCover.Point M R B R₀ 10080 3 6804 14 0 divisor15 :=
  ⟨factor15, by decide, by decide⟩

theorem point65_1 : LiftedRowCover.Point M R B R₀ 10080 3 6804 14 1 divisor13 :=
  ⟨factor13, by decide, by decide⟩

theorem point65_2 : LiftedRowCover.Point M R B R₀ 10080 3 6804 14 2 divisor14 :=
  ⟨factor14, by decide, by decide⟩

theorem hole65 : Closed (6804, 14) := by
  intro n p s hn hp hs
  change s % 10080 = 6804 at hs
  change n ≠ p + Nat.fib s + 14
  have points : ∀ h < 3, ∃ q, LiftedRowCover.Point M R B R₀ 10080 3 6804 14 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨divisor15, point65_0⟩
    · exact ⟨divisor13, point65_1⟩
    · exact ⟨divisor14, point65_2⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 3) points hn hp hs

theorem point66_0 : LiftedRowCover.Point M R B R₀ 10080 3 7374 42 0 divisor18 :=
  ⟨factor18, by decide, by decide⟩

theorem point66_1 : LiftedRowCover.Point M R B R₀ 10080 3 7374 42 1 divisor19 :=
  ⟨factor19, by decide, by decide⟩

theorem point66_2 : LiftedRowCover.Point M R B R₀ 10080 3 7374 42 2 divisor17 :=
  ⟨factor17, by decide, by decide⟩

theorem hole66 : Closed (7374, 42) := by
  intro n p s hn hp hs
  change s % 10080 = 7374 at hs
  change n ≠ p + Nat.fib s + 42
  have points : ∀ h < 3, ∃ q, LiftedRowCover.Point M R B R₀ 10080 3 7374 42 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨divisor18, point66_0⟩
    · exact ⟨divisor19, point66_1⟩
    · exact ⟨divisor17, point66_2⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 3) points hn hp hs

theorem point67_0 : LiftedRowCover.Point M R B R₀ 10080 3 8250 42 0 divisor21 :=
  ⟨factor21, by decide, by decide⟩

theorem point67_1 : LiftedRowCover.Point M R B R₀ 10080 3 8250 42 1 divisor20 :=
  ⟨factor20, by decide, by decide⟩

theorem point67_2 : LiftedRowCover.Point M R B R₀ 10080 3 8250 42 2 divisor22 :=
  ⟨factor22, by decide, by decide⟩

theorem hole67 : Closed (8250, 42) := by
  intro n p s hn hp hs
  change s % 10080 = 8250 at hs
  change n ≠ p + Nat.fib s + 42
  have points : ∀ h < 3, ∃ q, LiftedRowCover.Point M R B R₀ 10080 3 8250 42 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨divisor21, point67_0⟩
    · exact ⟨divisor20, point67_1⟩
    · exact ⟨divisor22, point67_2⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 3) points hn hp hs

theorem point68_0 : LiftedRowCover.Point M R B R₀ 10080 3 8382 42 0 divisor19 :=
  ⟨factor19, by decide, by decide⟩

theorem point68_1 : LiftedRowCover.Point M R B R₀ 10080 3 8382 42 1 divisor17 :=
  ⟨factor17, by decide, by decide⟩

theorem point68_2 : LiftedRowCover.Point M R B R₀ 10080 3 8382 42 2 divisor18 :=
  ⟨factor18, by decide, by decide⟩

theorem hole68 : Closed (8382, 42) := by
  intro n p s hn hp hs
  change s % 10080 = 8382 at hs
  change n ≠ p + Nat.fib s + 42
  have points : ∀ h < 3, ∃ q, LiftedRowCover.Point M R B R₀ 10080 3 8382 42 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨divisor19, point68_0⟩
    · exact ⟨divisor17, point68_1⟩
    · exact ⟨divisor18, point68_2⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 3) points hn hp hs

theorem point69_0 : LiftedRowCover.Point M R B R₀ 10080 3 8838 14 0 divisor11 :=
  ⟨factor11, by decide, by decide⟩

theorem point69_1 : LiftedRowCover.Point M R B R₀ 10080 3 8838 14 1 divisor13 :=
  ⟨factor13, by decide, by decide⟩

theorem point69_2 : LiftedRowCover.Point M R B R₀ 10080 3 8838 14 2 divisor12 :=
  ⟨factor12, by decide, by decide⟩

theorem hole69 : Closed (8838, 14) := by
  intro n p s hn hp hs
  change s % 10080 = 8838 at hs
  change n ≠ p + Nat.fib s + 14
  have points : ∀ h < 3, ∃ q, LiftedRowCover.Point M R B R₀ 10080 3 8838 14 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨divisor11, point69_0⟩
    · exact ⟨divisor13, point69_1⟩
    · exact ⟨divisor12, point69_2⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 3) points hn hp hs

theorem closedBatch9 : ∀ y ∈ holeList9, Closed y :=
  (closed_cons hole63 (closed_cons hole64 (closed_cons hole65 (closed_cons hole66 (closed_cons hole67 (closed_cons hole68 (closed_cons hole69 closed_empty)))))))

end W39FiveRows
