import ResidualFiveRange5911
import ResidualSixOddPart4d7f

/-! Uniform exclusion test for all exponents whose binary power is at least M. -/
namespace ResidualEffectiveBound

def bandSix4d7f (M slots C R lower : Nat) : Bool :=
  if R ≤ C then true
  else if M * (R - C) ≤ C then false
  else
    match slots with
    | 0 => true
    | 1 => decide (C * R + C < M * (R - C))
    | s+2 =>
      (List.range' lower (M * ((s+2)*R) / (M*(R-C)-C) - lower)).all fun p =>
        !(fiveOddCandidate5911 p && oddSuccessorTest p R) ||
          bandSix4d7f M (s+1) (C*(p+1)) (R*p) (p+1)
termination_by structural slots

end ResidualEffectiveBound
