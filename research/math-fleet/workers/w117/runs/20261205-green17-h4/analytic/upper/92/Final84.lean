import Final96
import Triple92
import TripleCase7913
import TripleCase8813
import TripleCase9713
import TripleCase6914
import TripleCase7814
import TripleCase8714
import TripleCase9614

namespace Green17Upper.Quota92

theorem three_16_13 : RejectsThree 16 13 := by
  intro p hi leftover
  have small : p=7 ∨ p=8 ∨ p=9 := by omega
  rcases small with rfl | rfl | rfl
  · exact triple_7_9_13
  · exact triple_8_8_13
  · exact triple_9_7_13

theorem three_15_14 : RejectsThree 15 14 := by
  intro p hi leftover
  have small : p=6 ∨ p=7 ∨ p=8 ∨ p=9 := by omega
  rcases small with rfl | rfl | rfl | rfl
  · exact triple_6_9_14
  · exact triple_7_8_14
  · exact triple_8_7_14
  · exact triple_9_6_14

theorem twenty_eight_in_92 : Segments.WindowBound 92 28 :=
  Segments.twenty_eight Pair.sharp46 (crossing_three nine_in_23 16 13 three_16_13)
    (crossing_three nine_in_23 15 14 three_15_14)

theorem eighty_four (r : Fin 278 → Bool) (hr : RedFree r)
    (last : r (Fin.ofNat 278 277) = false) (penult : r (Fin.ofNat 278 276) = false) :
    tally (color r) 0 278 ≤ 84 :=
  Segments.blue_tail_upper 28 twenty_eight_in_92 r hr last penult

#print axioms twenty_eight_in_92
#print axioms eighty_four
end Green17Upper.Quota92
