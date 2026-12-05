import W39FiveRowsData
import W39FiveRowsFactors3
import W39FiveRowsFactors2
import W39FiveRowsFactors4
import W39FiveRowsFactors5

namespace W39FiveRows

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem point77_0 : LiftedRowCover.Point M R B R₀ 10080 4 3556 5 0 divisor38 :=
  ⟨factor38, by decide, by decide⟩

theorem point77_1 : LiftedRowCover.Point M R B R₀ 10080 4 3556 5 1 divisor37 :=
  ⟨factor37, by decide, by decide⟩

theorem point77_2 : LiftedRowCover.Point M R B R₀ 10080 4 3556 5 2 divisor36 :=
  ⟨factor36, by decide, by decide⟩

theorem point77_3 : LiftedRowCover.Point M R B R₀ 10080 4 3556 5 3 divisor39 :=
  ⟨factor39, by decide, by decide⟩

theorem hole77 : Closed (3556, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 3556 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 4, ∃ q, LiftedRowCover.Point M R B R₀ 10080 4 3556 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨divisor38, point77_0⟩
    · exact ⟨divisor37, point77_1⟩
    · exact ⟨divisor36, point77_2⟩
    · exact ⟨divisor39, point77_3⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 4) points hn hp hs

theorem point78_0 : LiftedRowCover.Point M R B R₀ 10080 4 4856 5 0 divisor30 :=
  ⟨factor30, by decide, by decide⟩

theorem point78_1 : LiftedRowCover.Point M R B R₀ 10080 4 4856 5 1 divisor31 :=
  ⟨factor31, by decide, by decide⟩

theorem point78_2 : LiftedRowCover.Point M R B R₀ 10080 4 4856 5 2 divisor32 :=
  ⟨factor32, by decide, by decide⟩

theorem point78_3 : LiftedRowCover.Point M R B R₀ 10080 4 4856 5 3 divisor29 :=
  ⟨factor29, by decide, by decide⟩

theorem hole78 : Closed (4856, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 4856 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 4, ∃ q, LiftedRowCover.Point M R B R₀ 10080 4 4856 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨divisor30, point78_0⟩
    · exact ⟨divisor31, point78_1⟩
    · exact ⟨divisor32, point78_2⟩
    · exact ⟨divisor29, point78_3⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 4) points hn hp hs

theorem point79_0 : LiftedRowCover.Point M R B R₀ 10080 4 5464 5 0 divisor33 :=
  ⟨factor33, by decide, by decide⟩

theorem point79_1 : LiftedRowCover.Point M R B R₀ 10080 4 5464 5 1 divisor34 :=
  ⟨factor34, by decide, by decide⟩

theorem point79_2 : LiftedRowCover.Point M R B R₀ 10080 4 5464 5 2 divisor29 :=
  ⟨factor29, by decide, by decide⟩

theorem point79_3 : LiftedRowCover.Point M R B R₀ 10080 4 5464 5 3 divisor35 :=
  ⟨factor35, by decide, by decide⟩

theorem hole79 : Closed (5464, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 5464 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 4, ∃ q, LiftedRowCover.Point M R B R₀ 10080 4 5464 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨divisor33, point79_0⟩
    · exact ⟨divisor34, point79_1⟩
    · exact ⟨divisor29, point79_2⟩
    · exact ⟨divisor35, point79_3⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 4) points hn hp hs

theorem point80_0 : LiftedRowCover.Point M R B R₀ 10080 4 6872 5 0 divisor31 :=
  ⟨factor31, by decide, by decide⟩

theorem point80_1 : LiftedRowCover.Point M R B R₀ 10080 4 6872 5 1 divisor32 :=
  ⟨factor32, by decide, by decide⟩

theorem point80_2 : LiftedRowCover.Point M R B R₀ 10080 4 6872 5 2 divisor29 :=
  ⟨factor29, by decide, by decide⟩

theorem point80_3 : LiftedRowCover.Point M R B R₀ 10080 4 6872 5 3 divisor30 :=
  ⟨factor30, by decide, by decide⟩

theorem hole80 : Closed (6872, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 6872 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 4, ∃ q, LiftedRowCover.Point M R B R₀ 10080 4 6872 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨divisor31, point80_0⟩
    · exact ⟨divisor32, point80_1⟩
    · exact ⟨divisor29, point80_2⟩
    · exact ⟨divisor30, point80_3⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 4) points hn hp hs

theorem point81_0 : LiftedRowCover.Point M R B R₀ 10080 5 196 5 0 divisor46 :=
  ⟨factor46, by decide, by decide⟩

theorem point81_1 : LiftedRowCover.Point M R B R₀ 10080 5 196 5 1 divisor47 :=
  ⟨factor47, by decide, by decide⟩

theorem point81_2 : LiftedRowCover.Point M R B R₀ 10080 5 196 5 2 divisor48 :=
  ⟨factor48, by decide, by decide⟩

theorem point81_3 : LiftedRowCover.Point M R B R₀ 10080 5 196 5 3 divisor49 :=
  ⟨factor49, by decide, by decide⟩

theorem point81_4 : LiftedRowCover.Point M R B R₀ 10080 5 196 5 4 divisor45 :=
  ⟨factor45, by decide, by decide⟩

theorem hole81 : Closed (196, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 196 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 5, ∃ q, LiftedRowCover.Point M R B R₀ 10080 5 196 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact ⟨divisor46, point81_0⟩
    · exact ⟨divisor47, point81_1⟩
    · exact ⟨divisor48, point81_2⟩
    · exact ⟨divisor49, point81_3⟩
    · exact ⟨divisor45, point81_4⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 5) points hn hp hs

theorem point82_0 : LiftedRowCover.Point M R B R₀ 10080 5 980 5 0 divisor56 :=
  ⟨factor56, by decide, by decide⟩

theorem point82_1 : LiftedRowCover.Point M R B R₀ 10080 5 980 5 1 divisor55 :=
  ⟨factor55, by decide, by decide⟩

theorem point82_2 : LiftedRowCover.Point M R B R₀ 10080 5 980 5 2 divisor53 :=
  ⟨factor53, by decide, by decide⟩

theorem point82_3 : LiftedRowCover.Point M R B R₀ 10080 5 980 5 3 divisor57 :=
  ⟨factor57, by decide, by decide⟩

theorem point82_4 : LiftedRowCover.Point M R B R₀ 10080 5 980 5 4 divisor54 :=
  ⟨factor54, by decide, by decide⟩

theorem hole82 : Closed (980, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 980 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 5, ∃ q, LiftedRowCover.Point M R B R₀ 10080 5 980 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact ⟨divisor56, point82_0⟩
    · exact ⟨divisor55, point82_1⟩
    · exact ⟨divisor53, point82_2⟩
    · exact ⟨divisor57, point82_3⟩
    · exact ⟨divisor54, point82_4⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 5) points hn hp hs

theorem point83_0 : LiftedRowCover.Point M R B R₀ 10080 5 1076 5 0 divisor50 :=
  ⟨factor50, by decide, by decide⟩

theorem point83_1 : LiftedRowCover.Point M R B R₀ 10080 5 1076 5 1 divisor52 :=
  ⟨factor52, by decide, by decide⟩

theorem point83_2 : LiftedRowCover.Point M R B R₀ 10080 5 1076 5 2 divisor51 :=
  ⟨factor51, by decide, by decide⟩

theorem point83_3 : LiftedRowCover.Point M R B R₀ 10080 5 1076 5 3 divisor45 :=
  ⟨factor45, by decide, by decide⟩

theorem point83_4 : LiftedRowCover.Point M R B R₀ 10080 5 1076 5 4 divisor46 :=
  ⟨factor46, by decide, by decide⟩

theorem hole83 : Closed (1076, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 1076 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 5, ∃ q, LiftedRowCover.Point M R B R₀ 10080 5 1076 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact ⟨divisor50, point83_0⟩
    · exact ⟨divisor52, point83_1⟩
    · exact ⟨divisor51, point83_2⟩
    · exact ⟨divisor45, point83_3⟩
    · exact ⟨divisor46, point83_4⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 5) points hn hp hs

theorem closedBatch11 : ∀ y ∈ holeList11, Closed y :=
  (closed_cons hole77 (closed_cons hole78 (closed_cons hole79 (closed_cons hole80 (closed_cons hole81 (closed_cons hole82 (closed_cons hole83 closed_empty)))))))

end W39FiveRows
