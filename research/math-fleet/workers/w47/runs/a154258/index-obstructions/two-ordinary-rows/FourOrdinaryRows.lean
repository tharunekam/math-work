import ThreeOrdinaryRows
import FirstSquareIndex

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace A154258.TwoOrdinaryRows

private theorem evenFourCycle : state 112009781730 720 = state 112009781730 0 := by
  change (Nat.fib 720 % 112009781730, Nat.fib 721 % 112009781730) = (0, 1)
  rw [← Nat.fastFib_eq 720, ← Nat.fastFib_eq 721]
  decide +kernel

theorem even_four_rows_impossible (p t : Nat) (hp : p.Prime) :
    (p + Nat.fib 2 + Nat.fib t ^ 2) % 112009781730 ≠ 83196174252 ∧
    (p + Nat.fib 3 + Nat.fib t ^ 2) % 112009781730 ≠ 83196174252 ∧
    (p + Nat.fib 4 + Nat.fib t ^ 2) % 112009781730 ≠ 83196174252 ∧
    (p + Nat.fib 5 + Nat.fib t ^ 2) % 112009781730 ≠ 83196174252 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact omitted (v := 1) (by decide) (by decide) [2,3,5,7,11,17,19,23,61,107] evenFourCycle
      (by decide +kernel) p t hp
  · exact omitted (v := 2) (by decide) (by decide) [2,3,5,7,11,17,19,23,61,107] evenFourCycle
      (by decide +kernel) p t hp
  · exact omitted (v := 3) (by decide) (by decide) [2,3,5,7,11,17,19,23,61,107] evenFourCycle
      (by decide +kernel) p t hp
  · exact omitted (v := 5) (by decide) (by decide) [2,3,5,7,11,17,19,23,61,107] evenFourCycle
      (by decide +kernel) p t hp

theorem even_next_ordinary_row (B : Nat) : ∃ p > B, p.Prime ∧ Odd p ∧
    (p + Nat.fib 6 + Nat.fib 8 ^ 2) % 112009781730 = 83196174252 :=
  genuine_at (r := 83196173803) (by decide) (by decide) (by decide +kernel) B

private theorem oddFourCycle : state 5246726770511988169187010 480 = state 5246726770511988169187010 0 := by
  change (Nat.fib 480 % 5246726770511988169187010, Nat.fib 481 % 5246726770511988169187010) = (0, 1)
  rw [← Nat.fastFib_eq 480, ← Nat.fastFib_eq 481]
  decide +kernel

theorem odd_four_rows_impossible (p t : Nat) (hp : p.Prime) :
    (p + Nat.fib 2 + Nat.fib t ^ 2) % 5246726770511988169187010 ≠ 3109993802059079597369987 ∧
    (p + Nat.fib 4 + Nat.fib t ^ 2) % 5246726770511988169187010 ≠ 3109993802059079597369987 ∧
    (p + Nat.fib 5 + Nat.fib t ^ 2) % 5246726770511988169187010 ≠ 3109993802059079597369987 ∧
    (p + Nat.fib 7 + Nat.fib t ^ 2) % 5246726770511988169187010 ≠ 3109993802059079597369987 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact omitted (v := 1) (by decide) (by decide) [2,3,5,7,11,23,31,41,47,61,241,2161,2521,20641] oddFourCycle
      (by decide +kernel) p t hp
  · exact omitted (v := 3) (by decide) (by decide) [2,3,5,7,11,23,31,41,47,61,241,2161,2521,20641] oddFourCycle
      (by decide +kernel) p t hp
  · exact omitted (v := 5) (by decide) (by decide) [2,3,5,7,11,23,31,41,47,61,241,2161,2521,20641] oddFourCycle
      (by decide +kernel) p t hp
  · exact omitted (v := 13) (by decide) (by decide) [2,3,5,7,11,23,31,41,47,61,241,2161,2521,20641] oddFourCycle
      (by decide +kernel) p t hp

theorem odd_next_ordinary_row (B : Nat) : ∃ p > B, p.Prime ∧ Odd p ∧
    (p + Nat.fib 8 + Nat.fib 5 ^ 2) % 5246726770511988169187010 = 3109993802059079597369987 :=
  genuine_at (r := 3109993802059079597369941) (by decide) (by decide) (by decide +kernel) B

theorem even_four_rows_sharp_112 : A154258.FirstSquareIndex.Occurs [2,3,4,5] 0 112 := by
  apply A154258.FirstSquareIndex.certify (M := 531990690) (r := 412011973) (h := 13009524150526903293374455885852406643805823963) (s := 3) <;> decide +kernel

theorem odd_four_rows_sharp_77 : A154258.FirstSquareIndex.Occurs [2,4,5,7] 1 77 := by
  apply A154258.FirstSquareIndex.certify (M := 1077179893295622270) (r := 824768867999955533) (h := 30558117336617856691088594949054) (s := 5) <;> decide +kernel

theorem odd_twelve_can_require_181 : A154258.FirstSquareIndex.Occurs [2,4,5,7] 1 181 := by
  apply A154258.FirstSquareIndex.certify (M := 1170894544012341407490) (r := 887206969723234715531) (h := 900649404401694760513051199037964600232248758761118315800919332476681394166) (s := 5) <;> decide +kernel

end A154258.TwoOrdinaryRows
#print axioms A154258.TwoOrdinaryRows.even_four_rows_impossible
#print axioms A154258.TwoOrdinaryRows.even_next_ordinary_row
#print axioms A154258.TwoOrdinaryRows.odd_four_rows_impossible
#print axioms A154258.TwoOrdinaryRows.odd_next_ordinary_row
#print axioms A154258.TwoOrdinaryRows.even_four_rows_sharp_112
#print axioms A154258.TwoOrdinaryRows.odd_four_rows_sharp_77
#print axioms A154258.TwoOrdinaryRows.odd_twelve_can_require_181
