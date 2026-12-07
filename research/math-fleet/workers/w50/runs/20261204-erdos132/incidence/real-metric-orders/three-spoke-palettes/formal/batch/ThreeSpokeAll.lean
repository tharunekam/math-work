import ThreeSpokeBatch00
import ThreeSpokeBatch01
import ThreeSpokeBatch02
import ThreeSpokeBatch10
import ThreeSpokeBatch11
import ThreeSpokeBatch12
import ThreeSpokeBatch20
import ThreeSpokeBatch21
import ThreeSpokeBatch22

namespace Erdos132.ThreeSpokeBatch
open Erdos132.ThreeSpokeScreen Erdos132.ThreeSpokePositive Erdos132.ThreeSpokeProfiles

theorem all_algebraic : Complete := by
  intro h i hi
  cases h with
  | equilateral =>
    interval_cases i
    · exact algebra_0_0
    · exact algebra_0_1
    · exact algebra_0_2
    · exact algebra_0_3
    · exact algebra_0_4
    · exact algebra_0_5
    · exact algebra_0_6
    · exact algebra_0_7
    · exact algebra_0_8
    · exact algebra_0_9
    · exact algebra_0_10
    · exact algebra_0_11
    · exact algebra_0_12
    · exact algebra_0_13
    · exact algebra_0_14
    · exact algebra_0_15
    · exact algebra_0_16
    · exact algebra_0_17
    · exact algebra_0_18
    · exact algebra_0_19
    · exact algebra_0_20
    · exact algebra_0_21
    · exact algebra_0_22
    · exact algebra_0_23
    · exact algebra_0_24
    · exact algebra_0_25
    · exact algebra_0_26
  | narrow =>
    interval_cases i
    · exact algebra_1_0
    · exact algebra_1_1
    · exact algebra_1_2
    · exact algebra_1_3
    · exact algebra_1_4
    · exact algebra_1_5
    · exact algebra_1_6
    · exact algebra_1_7
    · exact algebra_1_8
    · exact algebra_1_9
    · exact algebra_1_10
    · exact algebra_1_11
    · exact algebra_1_12
    · exact algebra_1_13
    · exact algebra_1_14
    · exact algebra_1_15
    · exact algebra_1_16
    · exact algebra_1_17
    · exact algebra_1_18
    · exact algebra_1_19
    · exact algebra_1_20
    · exact algebra_1_21
    · exact algebra_1_22
    · exact algebra_1_23
    · exact algebra_1_24
    · exact algebra_1_25
    · exact algebra_1_26
  | wide =>
    interval_cases i
    · exact algebra_2_0
    · exact algebra_2_1
    · exact algebra_2_2
    · exact algebra_2_3
    · exact algebra_2_4
    · exact algebra_2_5
    · exact algebra_2_6
    · exact algebra_2_7
    · exact algebra_2_8
    · exact algebra_2_9
    · exact algebra_2_10
    · exact algebra_2_11
    · exact algebra_2_12
    · exact algebra_2_13
    · exact algebra_2_14
    · exact algebra_2_15
    · exact algebra_2_16
    · exact algebra_2_17
    · exact algebra_2_18
    · exact algebra_2_19
    · exact algebra_2_20
    · exact algebra_2_21
    · exact algebra_2_22
    · exact algebra_2_23
    · exact algebra_2_24
    · exact algebra_2_25
    · exact algebra_2_26

theorem all_positive : PositiveComplete := by
  intro h i hi
  cases h with
  | equilateral =>
    interval_cases i
    · exact positive_0_0
    · exact positive_0_1
    · exact positive_0_2
    · exact positive_0_3
    · exact positive_0_4
    · exact positive_0_5
    · exact positive_0_6
    · exact positive_0_7
    · exact positive_0_8
    · exact positive_0_9
    · exact positive_0_10
    · exact positive_0_11
    · exact positive_0_12
    · exact positive_0_13
    · exact positive_0_14
    · exact positive_0_15
    · exact positive_0_16
    · exact positive_0_17
    · exact positive_0_18
    · exact positive_0_19
    · exact positive_0_20
    · exact positive_0_21
    · exact positive_0_22
    · exact positive_0_23
    · exact positive_0_24
    · exact positive_0_25
    · exact positive_0_26
  | narrow =>
    interval_cases i
    · exact positive_1_0
    · exact positive_1_1
    · exact positive_1_2
    · exact positive_1_3
    · exact positive_1_4
    · exact positive_1_5
    · exact positive_1_6
    · exact positive_1_7
    · exact positive_1_8
    · exact positive_1_9
    · exact positive_1_10
    · exact positive_1_11
    · exact positive_1_12
    · exact positive_1_13
    · exact positive_1_14
    · exact positive_1_15
    · exact positive_1_16
    · exact positive_1_17
    · exact positive_1_18
    · exact positive_1_19
    · exact positive_1_20
    · exact positive_1_21
    · exact positive_1_22
    · exact positive_1_23
    · exact positive_1_24
    · exact positive_1_25
    · exact positive_1_26
  | wide =>
    interval_cases i
    · exact positive_2_0
    · exact positive_2_1
    · exact positive_2_2
    · exact positive_2_3
    · exact positive_2_4
    · exact positive_2_5
    · exact positive_2_6
    · exact positive_2_7
    · exact positive_2_8
    · exact positive_2_9
    · exact positive_2_10
    · exact positive_2_11
    · exact positive_2_12
    · exact positive_2_13
    · exact positive_2_14
    · exact positive_2_15
    · exact positive_2_16
    · exact positive_2_17
    · exact positive_2_18
    · exact positive_2_19
    · exact positive_2_20
    · exact positive_2_21
    · exact positive_2_22
    · exact positive_2_23
    · exact positive_2_24
    · exact positive_2_25
    · exact positive_2_26

#print axioms all_algebraic
#print axioms all_positive
end Erdos132.ThreeSpokeBatch
