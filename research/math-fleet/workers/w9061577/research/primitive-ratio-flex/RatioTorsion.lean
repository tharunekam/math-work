import Mathlib

namespace W9061577.RatioTorsion

def order (p : ℕ) [NeZero p] (a b : ZMod p) : ℕ :=
  1 + ((Finset.univ : Finset (ZMod p × ZMod p)).filter
    (fun xy => xy.2^2=xy.1^3+a*xy.1+b)).card

theorem common_at_five : order 5 2 0=2 := by decide

theorem one_five_at_thirteen : order 13 7 6=11 := by decide

theorem five_eleven_at_eleven : order 11 6 6=7 := by decide

theorem nonsingular_five : (4*(2 : ZMod 5)^3+27*0^2)≠0 := by decide

theorem nonsingular_thirteen : (4*(7 : ZMod 13)^3+27*6^2)≠0 := by decide

theorem nonsingular_eleven : (4*(6 : ZMod 11)^3+27*6^2)≠0 := by decide

end W9061577.RatioTorsion
