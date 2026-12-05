prelude
import Init.Omega
import WeightCase00
import WeightCase01
import WeightCase02
import WeightCase03
import WeightCase04
import WeightCase10
import WeightCase11
import WeightCase12
import WeightCase13
import WeightCase14
import WeightCase20
import WeightCase21
import WeightCase22
import WeightCase23
import WeightCase24

namespace WheelWeighted73

private theorem classify3 (n : Nat) : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega

private theorem classify5 (n : Nat) : n%5=0 ∨ n%5=1 ∨ n%5=2 ∨ n%5=3 ∨ n%5=4 := by omega

private theorem classify7 (n : Nat) : n%7=0 ∨ n%7=1 ∨ n%7=2 ∨ n%7=3 ∨ n%7=4 ∨ n%7=5 ∨ n%7=6 := by omega

private theorem classify11 (n : Nat) : n%11=0 ∨ n%11=1 ∨ n%11=2 ∨ n%11=3 ∨ n%11=4 ∨ n%11=5 ∨ n%11=6 ∨ n%11=7 ∨ n%11=8 ∨ n%11=9 ∨ n%11=10 := by omega

theorem no_odd_cover (a : Nat → Nat) : ¬Covered a := by
  rcases classify3 (a 3) with h3 | h3 | h3
  · rcases classify5 (a 5) with h5 | h5 | h5 | h5 | h5
    · rcases classify7 (a 7) with h7 | h7 | h7 | h7 | h7 | h7 | h7
      · exact case_0_0_0 a h3 h5 h7
      · exact case_0_0_1 a h3 h5 h7
      · exact case_0_0_2 a h3 h5 h7
      · exact case_0_0_3 a h3 h5 h7
      · exact case_0_0_4 a h3 h5 h7
      · exact case_0_0_5 a h3 h5 h7
      · exact case_0_0_6 a h3 h5 h7
    · rcases classify7 (a 7) with h7 | h7 | h7 | h7 | h7 | h7 | h7
      · exact case_0_1_0 a h3 h5 h7
      · exact case_0_1_1 a h3 h5 h7
      · exact case_0_1_2 a h3 h5 h7
      · exact case_0_1_3 a h3 h5 h7
      · exact case_0_1_4 a h3 h5 h7
      · exact case_0_1_5 a h3 h5 h7
      · exact case_0_1_6 a h3 h5 h7
    · rcases classify7 (a 7) with h7 | h7 | h7 | h7 | h7 | h7 | h7
      · exact case_0_2_0 a h3 h5 h7
      · exact case_0_2_1 a h3 h5 h7
      · exact case_0_2_2 a h3 h5 h7
      · exact case_0_2_3 a h3 h5 h7
      · exact case_0_2_4 a h3 h5 h7
      · exact case_0_2_5 a h3 h5 h7
      · exact case_0_2_6 a h3 h5 h7
    · rcases classify7 (a 7) with h7 | h7 | h7 | h7 | h7 | h7 | h7
      · exact case_0_3_0 a h3 h5 h7
      · exact case_0_3_1 a h3 h5 h7
      · exact case_0_3_2 a h3 h5 h7
      · exact case_0_3_3 a h3 h5 h7
      · exact case_0_3_4 a h3 h5 h7
      · exact case_0_3_5 a h3 h5 h7
      · exact case_0_3_6 a h3 h5 h7
    · rcases classify7 (a 7) with h7 | h7 | h7 | h7 | h7 | h7 | h7
      · exact case_0_4_0 a h3 h5 h7
      · exact case_0_4_1 a h3 h5 h7
      · exact case_0_4_2 a h3 h5 h7
      · exact case_0_4_3 a h3 h5 h7
      · exact case_0_4_4 a h3 h5 h7
      · exact case_0_4_5 a h3 h5 h7
      · exact case_0_4_6 a h3 h5 h7
  · rcases classify5 (a 5) with h5 | h5 | h5 | h5 | h5
    · rcases classify7 (a 7) with h7 | h7 | h7 | h7 | h7 | h7 | h7
      · exact case_1_0_0 a h3 h5 h7
      · exact case_1_0_1 a h3 h5 h7
      · exact case_1_0_2 a h3 h5 h7
      · exact case_1_0_3 a h3 h5 h7
      · exact case_1_0_4 a h3 h5 h7
      · exact case_1_0_5 a h3 h5 h7
      · exact case_1_0_6 a h3 h5 h7
    · rcases classify7 (a 7) with h7 | h7 | h7 | h7 | h7 | h7 | h7
      · exact case_1_1_0 a h3 h5 h7
      · exact case_1_1_1 a h3 h5 h7
      · exact case_1_1_2 a h3 h5 h7
      · exact case_1_1_3 a h3 h5 h7
      · exact case_1_1_4 a h3 h5 h7
      · exact case_1_1_5 a h3 h5 h7
      · exact case_1_1_6 a h3 h5 h7
    · rcases classify7 (a 7) with h7 | h7 | h7 | h7 | h7 | h7 | h7
      · exact case_1_2_0 a h3 h5 h7
      · exact case_1_2_1 a h3 h5 h7
      · rcases classify11 (a 11) with h11 | h11 | h11 | h11 | h11 | h11 | h11 | h11 | h11 | h11 | h11
        · exact case_1_2_2_0 a h3 h5 h7 h11
        · exact case_1_2_2_1 a h3 h5 h7 h11
        · exact case_1_2_2_2 a h3 h5 h7 h11
        · exact case_1_2_2_3 a h3 h5 h7 h11
        · exact case_1_2_2_4 a h3 h5 h7 h11
        · exact case_1_2_2_5 a h3 h5 h7 h11
        · exact case_1_2_2_6 a h3 h5 h7 h11
        · exact case_1_2_2_7 a h3 h5 h7 h11
        · exact case_1_2_2_8 a h3 h5 h7 h11
        · exact case_1_2_2_9 a h3 h5 h7 h11
        · exact case_1_2_2_10 a h3 h5 h7 h11
      · exact case_1_2_3 a h3 h5 h7
      · exact case_1_2_4 a h3 h5 h7
      · exact case_1_2_5 a h3 h5 h7
      · exact case_1_2_6 a h3 h5 h7
    · rcases classify7 (a 7) with h7 | h7 | h7 | h7 | h7 | h7 | h7
      · exact case_1_3_0 a h3 h5 h7
      · exact case_1_3_1 a h3 h5 h7
      · exact case_1_3_2 a h3 h5 h7
      · exact case_1_3_3 a h3 h5 h7
      · exact case_1_3_4 a h3 h5 h7
      · exact case_1_3_5 a h3 h5 h7
      · exact case_1_3_6 a h3 h5 h7
    · rcases classify7 (a 7) with h7 | h7 | h7 | h7 | h7 | h7 | h7
      · exact case_1_4_0 a h3 h5 h7
      · exact case_1_4_1 a h3 h5 h7
      · exact case_1_4_2 a h3 h5 h7
      · exact case_1_4_3 a h3 h5 h7
      · exact case_1_4_4 a h3 h5 h7
      · exact case_1_4_5 a h3 h5 h7
      · exact case_1_4_6 a h3 h5 h7
  · rcases classify5 (a 5) with h5 | h5 | h5 | h5 | h5
    · rcases classify7 (a 7) with h7 | h7 | h7 | h7 | h7 | h7 | h7
      · exact case_2_0_0 a h3 h5 h7
      · exact case_2_0_1 a h3 h5 h7
      · exact case_2_0_2 a h3 h5 h7
      · exact case_2_0_3 a h3 h5 h7
      · exact case_2_0_4 a h3 h5 h7
      · exact case_2_0_5 a h3 h5 h7
      · exact case_2_0_6 a h3 h5 h7
    · rcases classify7 (a 7) with h7 | h7 | h7 | h7 | h7 | h7 | h7
      · exact case_2_1_0 a h3 h5 h7
      · exact case_2_1_1 a h3 h5 h7
      · exact case_2_1_2 a h3 h5 h7
      · exact case_2_1_3 a h3 h5 h7
      · exact case_2_1_4 a h3 h5 h7
      · exact case_2_1_5 a h3 h5 h7
      · exact case_2_1_6 a h3 h5 h7
    · rcases classify7 (a 7) with h7 | h7 | h7 | h7 | h7 | h7 | h7
      · exact case_2_2_0 a h3 h5 h7
      · exact case_2_2_1 a h3 h5 h7
      · exact case_2_2_2 a h3 h5 h7
      · exact case_2_2_3 a h3 h5 h7
      · exact case_2_2_4 a h3 h5 h7
      · exact case_2_2_5 a h3 h5 h7
      · exact case_2_2_6 a h3 h5 h7
    · rcases classify7 (a 7) with h7 | h7 | h7 | h7 | h7 | h7 | h7
      · exact case_2_3_0 a h3 h5 h7
      · exact case_2_3_1 a h3 h5 h7
      · exact case_2_3_2 a h3 h5 h7
      · exact case_2_3_3 a h3 h5 h7
      · exact case_2_3_4 a h3 h5 h7
      · exact case_2_3_5 a h3 h5 h7
      · exact case_2_3_6 a h3 h5 h7
    · rcases classify7 (a 7) with h7 | h7 | h7 | h7 | h7 | h7 | h7
      · exact case_2_4_0 a h3 h5 h7
      · exact case_2_4_1 a h3 h5 h7
      · exact case_2_4_2 a h3 h5 h7
      · rcases classify11 (a 11) with h11 | h11 | h11 | h11 | h11 | h11 | h11 | h11 | h11 | h11 | h11
        · exact case_2_4_3_0 a h3 h5 h7 h11
        · exact case_2_4_3_1 a h3 h5 h7 h11
        · exact case_2_4_3_2 a h3 h5 h7 h11
        · exact case_2_4_3_3 a h3 h5 h7 h11
        · exact case_2_4_3_4 a h3 h5 h7 h11
        · exact case_2_4_3_5 a h3 h5 h7 h11
        · exact case_2_4_3_6 a h3 h5 h7 h11
        · exact case_2_4_3_7 a h3 h5 h7 h11
        · exact case_2_4_3_8 a h3 h5 h7 h11
        · exact case_2_4_3_9 a h3 h5 h7 h11
        · exact case_2_4_3_10 a h3 h5 h7 h11
      · exact case_2_4_4 a h3 h5 h7
      · exact case_2_4_5 a h3 h5 h7
      · exact case_2_4_6 a h3 h5 h7

#print axioms no_odd_cover

end WheelWeighted73
