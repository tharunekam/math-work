import Mathlib.Tactic.IntervalCases
import DirectRows05_000
import DirectRows05_001
import DirectRows05_002
import DirectRows05_003
import DirectRows05_004
import DirectRows05_005
import DirectRows05_006
import DirectRows05_007
import DirectRows05_008
import DirectRows05_009
import DirectRows05_010
namespace E19Data
open E19Enum E19Enum.DirectCells
theorem direct_closure05 (j : Nat) (s : State) (r : states05[j]? = some s) (i : Nat) (valid : allowed s i = true) :
    ∃ (p : List Nat) (t : Nat), permutationOK p = true ∧ states06[t]? = some (orderedImage p (i::s)) := by
  obtain ⟨bound,_⟩ := Array.getElem?_eq_some_iff.mp r
  have number : states05.size = 44 := by decide +kernel
  have size : j < 44 := number ▸ bound
  interval_cases j
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_0) (by simpa only [r,Option.getD_some] using W05_0_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_1) (by simpa only [r,Option.getD_some] using W05_1_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_2) (by simpa only [r,Option.getD_some] using W05_2_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_3) (by simpa only [r,Option.getD_some] using W05_3_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_4) (by simpa only [r,Option.getD_some] using W05_4_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_5) (by simpa only [r,Option.getD_some] using W05_5_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_6) (by simpa only [r,Option.getD_some] using W05_6_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_7) (by simpa only [r,Option.getD_some] using W05_7_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_8) (by simpa only [r,Option.getD_some] using W05_8_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_9) (by simpa only [r,Option.getD_some] using W05_9_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_10) (by simpa only [r,Option.getD_some] using W05_10_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_11) (by simpa only [r,Option.getD_some] using W05_11_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_12) (by simpa only [r,Option.getD_some] using W05_12_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_13) (by simpa only [r,Option.getD_some] using W05_13_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_14) (by simpa only [r,Option.getD_some] using W05_14_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_15) (by simpa only [r,Option.getD_some] using W05_15_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_16) (by simpa only [r,Option.getD_some] using W05_16_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_17) (by simpa only [r,Option.getD_some] using W05_17_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_18) (by simpa only [r,Option.getD_some] using W05_18_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_19) (by simpa only [r,Option.getD_some] using W05_19_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_20) (by simpa only [r,Option.getD_some] using W05_20_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_21) (by simpa only [r,Option.getD_some] using W05_21_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_22) (by simpa only [r,Option.getD_some] using W05_22_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_23) (by simpa only [r,Option.getD_some] using W05_23_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_24) (by simpa only [r,Option.getD_some] using W05_24_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_25) (by simpa only [r,Option.getD_some] using W05_25_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_26) (by simpa only [r,Option.getD_some] using W05_26_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_27) (by simpa only [r,Option.getD_some] using W05_27_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_28) (by simpa only [r,Option.getD_some] using W05_28_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_29) (by simpa only [r,Option.getD_some] using W05_29_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_30) (by simpa only [r,Option.getD_some] using W05_30_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_31) (by simpa only [r,Option.getD_some] using W05_31_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_32) (by simpa only [r,Option.getD_some] using W05_32_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_33) (by simpa only [r,Option.getD_some] using W05_33_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_34) (by simpa only [r,Option.getD_some] using W05_34_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_35) (by simpa only [r,Option.getD_some] using W05_35_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_36) (by simpa only [r,Option.getD_some] using W05_36_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_37) (by simpa only [r,Option.getD_some] using W05_37_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_38) (by simpa only [r,Option.getD_some] using W05_38_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_39) (by simpa only [r,Option.getD_some] using W05_39_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_40) (by simpa only [r,Option.getD_some] using W05_40_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_41) (by simpa only [r,Option.getD_some] using W05_41_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_42) (by simpa only [r,Option.getD_some] using W05_42_ok) i valid
  · exact verifyRow_sound (next := states06) (s := s) (witness := W05_43) (by simpa only [r,Option.getD_some] using W05_43_ok) i valid
#print axioms direct_closure05
end E19Data
