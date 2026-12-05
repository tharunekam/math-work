import W39FiveRowsData
import W39FiveRowsFactors0

namespace W39FiveRows

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem point28_0 : LiftedRowCover.Point M R B R₀ 10080 2 7880 5 0 divisor2 :=
  ⟨factor2, by decide, by decide⟩

theorem point28_1 : LiftedRowCover.Point M R B R₀ 10080 2 7880 5 1 divisor0 :=
  ⟨factor0, by decide, by decide⟩

theorem hole28 : Closed (7880, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 7880 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 7880 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor2, point28_0⟩
    · exact ⟨divisor0, point28_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem point29_0 : LiftedRowCover.Point M R B R₀ 10080 2 8028 14 0 divisor4 :=
  ⟨factor4, by decide, by decide⟩

theorem point29_1 : LiftedRowCover.Point M R B R₀ 10080 2 8028 14 1 divisor5 :=
  ⟨factor5, by decide, by decide⟩

theorem hole29 : Closed (8028, 14) := by
  intro n p s hn hp hs
  change s % 10080 = 8028 at hs
  change n ≠ p + Nat.fib s + 14
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 8028 14 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor4, point29_0⟩
    · exact ⟨divisor5, point29_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem point30_0 : LiftedRowCover.Point M R B R₀ 10080 2 8072 5 0 divisor1 :=
  ⟨factor1, by decide, by decide⟩

theorem point30_1 : LiftedRowCover.Point M R B R₀ 10080 2 8072 5 1 divisor0 :=
  ⟨factor0, by decide, by decide⟩

theorem hole30 : Closed (8072, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 8072 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 8072 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor1, point30_0⟩
    · exact ⟨divisor0, point30_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem point31_0 : LiftedRowCover.Point M R B R₀ 10080 2 8296 5 0 divisor0 :=
  ⟨factor0, by decide, by decide⟩

theorem point31_1 : LiftedRowCover.Point M R B R₀ 10080 2 8296 5 1 divisor3 :=
  ⟨factor3, by decide, by decide⟩

theorem hole31 : Closed (8296, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 8296 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 8296 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor0, point31_0⟩
    · exact ⟨divisor3, point31_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem point32_0 : LiftedRowCover.Point M R B R₀ 10080 2 8744 5 0 divisor0 :=
  ⟨factor0, by decide, by decide⟩

theorem point32_1 : LiftedRowCover.Point M R B R₀ 10080 2 8744 5 1 divisor2 :=
  ⟨factor2, by decide, by decide⟩

theorem hole32 : Closed (8744, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 8744 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 8744 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor0, point32_0⟩
    · exact ⟨divisor2, point32_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem point33_0 : LiftedRowCover.Point M R B R₀ 10080 2 9352 5 0 divisor1 :=
  ⟨factor1, by decide, by decide⟩

theorem point33_1 : LiftedRowCover.Point M R B R₀ 10080 2 9352 5 1 divisor0 :=
  ⟨factor0, by decide, by decide⟩

theorem hole33 : Closed (9352, 5) := by
  intro n p s hn hp hs
  change s % 10080 = 9352 at hs
  change n ≠ p + Nat.fib s + 5
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 9352 5 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor1, point33_0⟩
    · exact ⟨divisor0, point33_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem point34_0 : LiftedRowCover.Point M R B R₀ 10080 2 9468 14 0 divisor5 :=
  ⟨factor5, by decide, by decide⟩

theorem point34_1 : LiftedRowCover.Point M R B R₀ 10080 2 9468 14 1 divisor4 :=
  ⟨factor4, by decide, by decide⟩

theorem hole34 : Closed (9468, 14) := by
  intro n p s hn hp hs
  change s % 10080 = 9468 at hs
  change n ≠ p + Nat.fib s + 14
  have points : ∀ h < 2, ∃ q, LiftedRowCover.Point M R B R₀ 10080 2 9468 14 h q := by
    intro h hh
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨divisor5, point34_0⟩
    · exact ⟨divisor4, point34_1⟩
  exact LiftedRowCover.reject_hole coarse (by decide : 0 < 2) points hn hp hs

theorem closedBatch4 : ∀ y ∈ holeList4, Closed y :=
  (closed_cons hole28 (closed_cons hole29 (closed_cons hole30 (closed_cons hole31 (closed_cons hole32 (closed_cons hole33 (closed_cons hole34 closed_empty)))))))

end W39FiveRows
