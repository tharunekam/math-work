import Mathlib.Analysis.Complex.Basic

namespace Erdos132.PuncturedWalk

/-- Displacement after a finite number of complex edge vectors. -/
def displacement (u : Nat → ℂ) : Nat → ℂ
  | 0 => 0
  | i+1 => displacement u i+u i

end Erdos132.PuncturedWalk
