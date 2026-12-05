import GroundTable
import FixedLex

namespace W386Basis
open W386Geometry W386Resolution

def base (i : Nat) : Clause :=
  if i < 5576 then maskOf (W386Source.sourceLiterals (W386Source.descriptor i))
  else maskOf (W386FixedLex.ls (i-5576))

theorem satisfied {v : Nat → Prop}
    (hg : ∀ i, i < 5576 → Sat v (maskOf (W386Source.sourceLiterals (W386Source.descriptor i))))
    (hl : ∀ i, i < 18 → Sat v (maskOf (W386FixedLex.ls i)))
    (j : Nat) (h : j < 5594) : Sat v (base j) := by
  by_cases hj : j < 5576
  · simpa only [base, if_pos hj] using hg j hj
  · simpa only [base, if_neg hj] using hl (j-5576) (by omega)
end W386Basis
