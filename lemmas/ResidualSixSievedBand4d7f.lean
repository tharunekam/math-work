import ResidualFiveRange5911
import ResidualSixOddPart4d7f

/-! Uniform exclusion test for all exponents whose binary power is at least M. -/
namespace ResidualEffectiveBound

def sievedBandSix4d7f (extra : Nat → Bool) (M slots C R lower : Nat) : Bool :=
  if R ≤ C then true
  else if M * (R - C) ≤ C then false
  else
    match slots with
    | 0 => true
    | 1 => decide (C * R + C < M * (R - C))
    | s+2 =>
      (List.range' lower (M * ((s+2)*R) / (M*(R-C)-C) - lower)).all fun p =>
        !(fiveOddCandidate5911 p && (s == 0 || extra p) && oddSuccessorTest p R) ||
          sievedBandSix4d7f extra M (s+1) (C*(p+1)) (R*p) (p+1)
termination_by structural slots

def earlySmallPrimes4d7f : List Nat := [7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]

def earlyPrimeTest4d7f (p : Nat) : Bool :=
  earlySmallPrimes4d7f.all fun d => p == d || p % d != 0

end ResidualEffectiveBound
