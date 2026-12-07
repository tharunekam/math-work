import NineSpectrumCore

namespace Erdos132.ReflectedSpectrum
open Erdos132.ReflectedPattern (table minor)

/-- The same finite list of polynomial identities may be checked against the
upper triangle of any finite word. Coordinates of the mixed-minor codes
are read exactly as in `ReflectedPattern.minor`. -/
def System.checkedFrom (s : System) (n : Nat) (prior : List Erdos132.ReflectedSparse.Poly) : Bool :=
  s.factorBounds && chain (prior ++ s.codes.map (minor (table n s.palette s.word))) s.equations

def System.checkedAt (s : System) (n : Nat) : Bool := s.checkedFrom n []

theorem System.checkedAt_nine (s : System) : s.checkedAt 9 = s.checked := rfl

end Erdos132.ReflectedSpectrum
