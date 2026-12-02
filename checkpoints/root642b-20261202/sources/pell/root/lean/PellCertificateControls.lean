module

public import PellCertificate

@[expose] public section

/-! SOFTWARE CONTROLS ONLY. The multiplier-one example n=2176 is already
reported in Sun's source paper and is NOT a counterexample to the selected
multiplier-two problem. The actual multiplier-two assertion holds at n=6.
These controls validate the general certificate interface. -/

namespace SunPellCertificate.Controls

def controlDivisor (s t : Nat) : Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41, 0, 3, 0, 5, 0, 3, 0, 0, 41, 0, 3, 0, 3, 0, 5, 0, 29, 0, 0, 3, 0, 17, 0, 11, 0, 41, 0, 0, 3, 0, 17, 0, 5, 0, 3, 0, 3, 0, 0, 3, 0, 5, 0, 31, 0, 37, 0, 0, 5, 0, 11, 0, 31, 0, 13, 0, 19, 0, 0, 5, 0, 3, 0, 13, 0, 3, 0, 0, 3, 0, 41, 0, 37, 0, 3, 0, 3, 0, 0, 29, 0, 3, 0, 19, 0, 3, 0][s*10+t]!

theorem multiplierOneChecked : check 1 2176 10 controlDivisor = true := by
  decide +kernel

theorem multiplierOneKnownNegative : ¬ Represents 1 2176 :=
  check_sound (by decide) multiplierOneChecked

theorem multiplierTwoSixPositive : Represents 2 6 := by
  exact ⟨3, 1, 1, by decide, by decide, by decide, by decide, by decide⟩

theorem multiplierTwoSixCheckFalse : check 2 6 4 (fun _ _ => 0) = false := by
  decide +kernel

#print axioms multiplierOneKnownNegative
#print axioms multiplierTwoSixPositive
#print axioms multiplierTwoSixCheckFalse

end SunPellCertificate.Controls
