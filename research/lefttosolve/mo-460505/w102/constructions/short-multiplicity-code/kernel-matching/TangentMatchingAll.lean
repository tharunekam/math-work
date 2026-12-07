import TangentEnumerationSound
import TangentMatchingRow0
import TangentMatchingRow1
import TangentMatchingRow2
import TangentMatchingRow3
import TangentMatchingRow4
import TangentMatchingRow5
import TangentMatchingRow6
import TangentMatchingRow7
import TangentMatchingRow8
import TangentMatchingRow9
import TangentMatchingRow10
import TangentMatchingRow11
import TangentMatchingRow12
import TangentMatchingRow13
import TangentMatchingRow14
import TangentMatchingRow15
import TangentMatchingRow16
import TangentMatchingRow17
import TangentMatchingRow18
import TangentMatchingRow19

namespace TangentMatchingSplit

theorem all_projected_types (j : Nat) (bound : j < 20) :
    atDegree j false 0 = true ∧
    atDegree j false 1 = true ∧
    atDegree j false 2 = true ∧
    atDegree j false 3 = true ∧
    atDegree j false 4 = true ∧
    atDegree j true 2 = true := by
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst j
  · exact ⟨case_0_0_0, case_0_0_1, case_0_0_2, case_0_0_3, case_0_0_4, case_0_1_2⟩
  · exact ⟨case_1_0_0, case_1_0_1, case_1_0_2, case_1_0_3, case_1_0_4, case_1_1_2⟩
  · exact ⟨case_2_0_0, case_2_0_1, case_2_0_2, case_2_0_3, case_2_0_4, case_2_1_2⟩
  · exact ⟨case_3_0_0, case_3_0_1, case_3_0_2, case_3_0_3, case_3_0_4, case_3_1_2⟩
  · exact ⟨case_4_0_0, case_4_0_1, case_4_0_2, case_4_0_3, case_4_0_4, case_4_1_2⟩
  · exact ⟨case_5_0_0, case_5_0_1, case_5_0_2, case_5_0_3, case_5_0_4, case_5_1_2⟩
  · exact ⟨case_6_0_0, case_6_0_1, case_6_0_2, case_6_0_3, case_6_0_4, case_6_1_2⟩
  · exact ⟨case_7_0_0, case_7_0_1, case_7_0_2, case_7_0_3, case_7_0_4, case_7_1_2⟩
  · exact ⟨case_8_0_0, case_8_0_1, case_8_0_2, case_8_0_3, case_8_0_4, case_8_1_2⟩
  · exact ⟨case_9_0_0, case_9_0_1, case_9_0_2, case_9_0_3, case_9_0_4, case_9_1_2⟩
  · exact ⟨case_10_0_0, case_10_0_1, case_10_0_2, case_10_0_3, case_10_0_4, case_10_1_2⟩
  · exact ⟨case_11_0_0, case_11_0_1, case_11_0_2, case_11_0_3, case_11_0_4, case_11_1_2⟩
  · exact ⟨case_12_0_0, case_12_0_1, case_12_0_2, case_12_0_3, case_12_0_4, case_12_1_2⟩
  · exact ⟨case_13_0_0, case_13_0_1, case_13_0_2, case_13_0_3, case_13_0_4, case_13_1_2⟩
  · exact ⟨case_14_0_0, case_14_0_1, case_14_0_2, case_14_0_3, case_14_0_4, case_14_1_2⟩
  · exact ⟨case_15_0_0, case_15_0_1, case_15_0_2, case_15_0_3, case_15_0_4, case_15_1_2⟩
  · exact ⟨case_16_0_0, case_16_0_1, case_16_0_2, case_16_0_3, case_16_0_4, case_16_1_2⟩
  · exact ⟨case_17_0_0, case_17_0_1, case_17_0_2, case_17_0_3, case_17_0_4, case_17_1_2⟩
  · exact ⟨case_18_0_0, case_18_0_1, case_18_0_2, case_18_0_3, case_18_0_4, case_18_1_2⟩
  · exact ⟨case_19_0_0, case_19_0_1, case_19_0_2, case_19_0_3, case_19_0_4, case_19_1_2⟩

end TangentMatchingSplit
