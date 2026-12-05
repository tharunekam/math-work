import UpperPart0
import UpperPart1
import UpperPart2
import UpperPart3
import UpperPart4
import UpperPart5
import UpperPart6
import UpperPart7
import UpperPart8
import UpperPart9
import UpperPart10
import UpperPart11
import UpperPart12
import UpperPart13

namespace Green17Upper

private theorem empty14 : search 9 14 0 10 = false := short _ _ _ _ (by decide)
private theorem empty13 : search 10 13 0 10 = false :=
  close 9 13 0 9 empty14 first13
private theorem empty12 : search 11 12 0 10 = false :=
  close 10 12 0 9 empty13 first12
private theorem empty11 : search 12 11 0 10 = false :=
  close 11 11 0 9 empty12 first11
private theorem empty10 : search 13 10 0 10 = false :=
  close 12 10 0 9 empty11 first10
private theorem empty9 : search 14 9 0 10 = false :=
  close 13 9 0 9 empty10 first9
private theorem empty8 : search 15 8 0 10 = false :=
  close 14 8 0 9 empty9 first8
private theorem empty7 : search 16 7 0 10 = false :=
  close 15 7 0 9 empty8 first7
private theorem empty6 : search 17 6 0 10 = false :=
  close 16 6 0 9 empty7 first6
private theorem empty5 : search 18 5 0 10 = false :=
  close 17 5 0 9 empty6 first5
private theorem empty4 : search 19 4 0 10 = false :=
  close 18 4 0 9 empty5 first4
private theorem empty3 : search 20 3 0 10 = false :=
  close 19 3 0 9 empty4 first3
private theorem empty2 : search 21 2 0 10 = false :=
  close 20 2 0 9 empty3 first2
private theorem empty1 : search 22 1 0 10 = false :=
  close 21 1 0 9 empty2 first1
private theorem empty0 : search 23 0 0 10 = false :=
  close 22 0 0 9 empty1 first0

theorem nine_in_23 (f : Nat → Bool) (free : NoAP f 23) : tally f 0 23 ≤ 9 := by
  apply Classical.byContradiction
  intro h
  have ok := complete f 23 free 23 0 0 10 (by decide) (by simp) (by omega)
  rw [empty0] at ok
  contradiction

#print axioms nine_in_23
end Green17Upper
