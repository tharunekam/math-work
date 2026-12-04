import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

def pairPowerChart {K : Type*} [CommRing K] (s t : K) : ℕ → K
  | 0 => 0
  | 1 => s
  | n+2 => s*pairPowerChart s t (n+1)+t*pairPowerChart s t n

end

end MathFleet.W23.A401119
