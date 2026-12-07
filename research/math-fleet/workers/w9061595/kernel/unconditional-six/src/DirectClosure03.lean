import Mathlib.Tactic.IntervalCases
import DirectRows03_000
import DirectRows03_001
namespace E19Data
open E19Enum E19Enum.DirectCells
theorem direct_closure03 (j : Nat) (s : State) (r : states03[j]? = some s) (i : Nat) (valid : allowed s i = true) :
    ∃ (p : List Nat) (t : Nat), permutationOK p = true ∧ states04[t]? = some (orderedImage p (i::s)) := by
  obtain ⟨bound,_⟩ := Array.getElem?_eq_some_iff.mp r
  have number : states03.size = 5 := by decide +kernel
  have size : j < 5 := number ▸ bound
  interval_cases j
  · exact verifyRow_sound (next := states04) (s := s) (witness := W03_0) (by simpa only [r,Option.getD_some] using W03_0_ok) i valid
  · exact verifyRow_sound (next := states04) (s := s) (witness := W03_1) (by simpa only [r,Option.getD_some] using W03_1_ok) i valid
  · exact verifyRow_sound (next := states04) (s := s) (witness := W03_2) (by simpa only [r,Option.getD_some] using W03_2_ok) i valid
  · exact verifyRow_sound (next := states04) (s := s) (witness := W03_3) (by simpa only [r,Option.getD_some] using W03_3_ok) i valid
  · exact verifyRow_sound (next := states04) (s := s) (witness := W03_4) (by simpa only [r,Option.getD_some] using W03_4_ok) i valid
#print axioms direct_closure03
end E19Data
