import W39FiveRowsData
import W39FiveRowsFactors1
import W39FiveRowsFactors2

namespace W39FiveRows

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem point49_0 : LiftedRowCover.Point M R B R₀ 10080 3 2484 14 0 divisor15 :=
  ⟨factor15, by decide, by decide⟩

theorem point49_1 : LiftedRowCover.Point M R B R₀ 10080 3 2484 14 1 divisor13 :=
  ⟨factor13, by decide, by decide⟩

theorem point49_2 : LiftedRowCover.Point M R B R₀ 10080 3 2484 14 2 divisor14 :=
  ⟨factor14, by decide, by decide⟩

theorem hole49 : Closed (2484, 14) := by
  intro n p s hn hp hs
  change s % 10080 = 2484 at hs
  change n ≠ p + Nat.fib s + 14
  have points : ∀ h < 3, ∃ q, LiftedRowCover.Point M R B R₀ 10080 3 2484 14 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨divisor15, point49_0⟩
    · exact ⟨divisor13, point49_1⟩
    · exact ⟨divisor14, point49_2⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 3) points hn hp hs

theorem point50_0 : LiftedRowCover.Point M R B R₀ 10080 3 3210 42 0 divisor20 :=
  ⟨factor20, by decide, by decide⟩

theorem point50_1 : LiftedRowCover.Point M R B R₀ 10080 3 3210 42 1 divisor22 :=
  ⟨factor22, by decide, by decide⟩

theorem point50_2 : LiftedRowCover.Point M R B R₀ 10080 3 3210 42 2 divisor24 :=
  ⟨factor24, by decide, by decide⟩

theorem hole50 : Closed (3210, 42) := by
  intro n p s hn hp hs
  change s % 10080 = 3210 at hs
  change n ≠ p + Nat.fib s + 42
  have points : ∀ h < 3, ∃ q, LiftedRowCover.Point M R B R₀ 10080 3 3210 42 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨divisor20, point50_0⟩
    · exact ⟨divisor22, point50_1⟩
    · exact ⟨divisor24, point50_2⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 3) points hn hp hs

theorem point51_0 : LiftedRowCover.Point M R B R₀ 10080 3 3342 42 0 divisor17 :=
  ⟨factor17, by decide, by decide⟩

theorem point51_1 : LiftedRowCover.Point M R B R₀ 10080 3 3342 42 1 divisor18 :=
  ⟨factor18, by decide, by decide⟩

theorem point51_2 : LiftedRowCover.Point M R B R₀ 10080 3 3342 42 2 divisor19 :=
  ⟨factor19, by decide, by decide⟩

theorem hole51 : Closed (3342, 42) := by
  intro n p s hn hp hs
  change s % 10080 = 3342 at hs
  change n ≠ p + Nat.fib s + 42
  have points : ∀ h < 3, ∃ q, LiftedRowCover.Point M R B R₀ 10080 3 3342 42 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨divisor17, point51_0⟩
    · exact ⟨divisor18, point51_1⟩
    · exact ⟨divisor19, point51_2⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 3) points hn hp hs

theorem point52_0 : LiftedRowCover.Point M R B R₀ 10080 3 3348 14 0 divisor15 :=
  ⟨factor15, by decide, by decide⟩

theorem point52_1 : LiftedRowCover.Point M R B R₀ 10080 3 3348 14 1 divisor13 :=
  ⟨factor13, by decide, by decide⟩

theorem point52_2 : LiftedRowCover.Point M R B R₀ 10080 3 3348 14 2 divisor14 :=
  ⟨factor14, by decide, by decide⟩

theorem hole52 : Closed (3348, 14) := by
  intro n p s hn hp hs
  change s % 10080 = 3348 at hs
  change n ≠ p + Nat.fib s + 14
  have points : ∀ h < 3, ∃ q, LiftedRowCover.Point M R B R₀ 10080 3 3348 14 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨divisor15, point52_0⟩
    · exact ⟨divisor13, point52_1⟩
    · exact ⟨divisor14, point52_2⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 3) points hn hp hs

theorem point53_0 : LiftedRowCover.Point M R B R₀ 10080 3 3798 14 0 divisor13 :=
  ⟨factor13, by decide, by decide⟩

theorem point53_1 : LiftedRowCover.Point M R B R₀ 10080 3 3798 14 1 divisor12 :=
  ⟨factor12, by decide, by decide⟩

theorem point53_2 : LiftedRowCover.Point M R B R₀ 10080 3 3798 14 2 divisor11 :=
  ⟨factor11, by decide, by decide⟩

theorem hole53 : Closed (3798, 14) := by
  intro n p s hn hp hs
  change s % 10080 = 3798 at hs
  change n ≠ p + Nat.fib s + 14
  have points : ∀ h < 3, ∃ q, LiftedRowCover.Point M R B R₀ 10080 3 3798 14 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨divisor13, point53_0⟩
    · exact ⟨divisor12, point53_1⟩
    · exact ⟨divisor11, point53_2⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 3) points hn hp hs

theorem point54_0 : LiftedRowCover.Point M R B R₀ 10080 3 3924 14 0 divisor13 :=
  ⟨factor13, by decide, by decide⟩

theorem point54_1 : LiftedRowCover.Point M R B R₀ 10080 3 3924 14 1 divisor14 :=
  ⟨factor14, by decide, by decide⟩

theorem point54_2 : LiftedRowCover.Point M R B R₀ 10080 3 3924 14 2 divisor15 :=
  ⟨factor15, by decide, by decide⟩

theorem hole54 : Closed (3924, 14) := by
  intro n p s hn hp hs
  change s % 10080 = 3924 at hs
  change n ≠ p + Nat.fib s + 14
  have points : ∀ h < 3, ∃ q, LiftedRowCover.Point M R B R₀ 10080 3 3924 14 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨divisor13, point54_0⟩
    · exact ⟨divisor14, point54_1⟩
    · exact ⟨divisor15, point54_2⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 3) points hn hp hs

theorem point55_0 : LiftedRowCover.Point M R B R₀ 10080 3 4158 14 0 divisor12 :=
  ⟨factor12, by decide, by decide⟩

theorem point55_1 : LiftedRowCover.Point M R B R₀ 10080 3 4158 14 1 divisor11 :=
  ⟨factor11, by decide, by decide⟩

theorem point55_2 : LiftedRowCover.Point M R B R₀ 10080 3 4158 14 2 divisor13 :=
  ⟨factor13, by decide, by decide⟩

theorem hole55 : Closed (4158, 14) := by
  intro n p s hn hp hs
  change s % 10080 = 4158 at hs
  change n ≠ p + Nat.fib s + 14
  have points : ∀ h < 3, ∃ q, LiftedRowCover.Point M R B R₀ 10080 3 4158 14 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨divisor12, point55_0⟩
    · exact ⟨divisor11, point55_1⟩
    · exact ⟨divisor13, point55_2⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 3) points hn hp hs

theorem closedBatch7 : ∀ y ∈ holeList7, Closed y :=
  (closed_cons hole49 (closed_cons hole50 (closed_cons hole51 (closed_cons hole52 (closed_cons hole53 (closed_cons hole54 (closed_cons hole55 closed_empty)))))))

end W39FiveRows
