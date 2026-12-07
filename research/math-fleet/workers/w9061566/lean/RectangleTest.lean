import RectangleBound
namespace Erdos28.Rectangle.Test
private def pair : Block 4 where
  accepts d := d = 1 ∨ d = 2
  size := 2
  peak := 2
  sum := 3
  left i := if i = 0 then 1 else 2
  right i := if i = 0 then 2 else 1
  peak_pos := by decide
  localCount := by decide
  twoChoices := by decide
  fiber i _ := by by_cases h : i = 0 <;> simp [h]
  distinct i j hi hj h := by
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0 <;> simp_all <;> omega
private def rectangle := [pair, pair, pair]
#guard peak rectangle = 8
#guard active rectangle = 3
#guard size rectangle = 8
#guard target rectangle = 63
private def words := ([1,2] : List Nat).flatMap fun a =>
  [1,2].flatMap fun b => [1,2].map fun c => a + 4*b + 16*c
#guard ((words.flatMap fun x => words.map fun y => x+y).count 63) = 8
end Erdos28.Rectangle.Test
