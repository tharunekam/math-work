import Mathlib.Tactic.IntervalCases
import DirectRows04_000
import DirectRows04_001
import DirectRows04_002
import DirectRows04_003
namespace E19Data
open E19Enum E19Enum.DirectCells
theorem direct_closure04 (j : Nat) (s : State) (r : states04[j]? = some s) (i : Nat) (valid : allowed s i = true) :
    ∃ (p : List Nat) (t : Nat), permutationOK p = true ∧ states05[t]? = some (orderedImage p (i::s)) := by
  obtain ⟨bound,_⟩ := Array.getElem?_eq_some_iff.mp r
  have number : states04.size = 15 := by decide +kernel
  have size : j < 15 := number ▸ bound
  interval_cases j
  · exact verifyRow_sound (next := states05) (s := s) (witness := W04_0) (by simpa only [r,Option.getD_some] using W04_0_ok) i valid
  · exact verifyRow_sound (next := states05) (s := s) (witness := W04_1) (by simpa only [r,Option.getD_some] using W04_1_ok) i valid
  · exact verifyRow_sound (next := states05) (s := s) (witness := W04_2) (by simpa only [r,Option.getD_some] using W04_2_ok) i valid
  · exact verifyRow_sound (next := states05) (s := s) (witness := W04_3) (by simpa only [r,Option.getD_some] using W04_3_ok) i valid
  · exact verifyRow_sound (next := states05) (s := s) (witness := W04_4) (by simpa only [r,Option.getD_some] using W04_4_ok) i valid
  · exact verifyRow_sound (next := states05) (s := s) (witness := W04_5) (by simpa only [r,Option.getD_some] using W04_5_ok) i valid
  · exact verifyRow_sound (next := states05) (s := s) (witness := W04_6) (by simpa only [r,Option.getD_some] using W04_6_ok) i valid
  · exact verifyRow_sound (next := states05) (s := s) (witness := W04_7) (by simpa only [r,Option.getD_some] using W04_7_ok) i valid
  · exact verifyRow_sound (next := states05) (s := s) (witness := W04_8) (by simpa only [r,Option.getD_some] using W04_8_ok) i valid
  · exact verifyRow_sound (next := states05) (s := s) (witness := W04_9) (by simpa only [r,Option.getD_some] using W04_9_ok) i valid
  · exact verifyRow_sound (next := states05) (s := s) (witness := W04_10) (by simpa only [r,Option.getD_some] using W04_10_ok) i valid
  · exact verifyRow_sound (next := states05) (s := s) (witness := W04_11) (by simpa only [r,Option.getD_some] using W04_11_ok) i valid
  · exact verifyRow_sound (next := states05) (s := s) (witness := W04_12) (by simpa only [r,Option.getD_some] using W04_12_ok) i valid
  · exact verifyRow_sound (next := states05) (s := s) (witness := W04_13) (by simpa only [r,Option.getD_some] using W04_13_ok) i valid
  · exact verifyRow_sound (next := states05) (s := s) (witness := W04_14) (by simpa only [r,Option.getD_some] using W04_14_ok) i valid
#print axioms direct_closure04
end E19Data
