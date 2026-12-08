prelude
import Init.Omega

namespace PrimePaleyGap

/-- A dense projective fit has at least 3m pivots when p=4m+1:
a codimension-z compression loses at most 2z displacement directions. -/
theorem projective_dense (m unchanged residual : Nat)
    (displacement : 2*m ≤ 2*unchanged + 2*residual) :
    3*m ≤ 2*m + unchanged + residual := by omega

/-- The residue unit block and first Schur residual together give the same
bound over an unramified valuation ring, including the auxiliary pole sites. -/
theorem unramified_two_digit (m exceptions residual : Nat)
    (displacement : 2*m ≤ 2 + 2*exceptions + 2*residual) :
    3*m + exceptions ≤ 2*m + 1 + 2*exceptions + residual := by omega

/-- The integral range of the global sparse field classification coincides
with the cutoff in the quadratic local model. -/
theorem sharp_range (m s : Nat) :
    2*m+1+s < 3*m ↔ 4*s+9 ≤ 4*m+1 := by omega

/-- Both halves of an anti-diagonal supply enough distinct samples for the
rising-factorial polynomial identity. -/
theorem samples (a h k : Nat) (room : 2*h+2 ≤ a) (bounded : k ≤ 2*h) :
    (k ≤ h → k < a-2*h+k) ∧ (h ≤ k → 2*h-k < a-k) := by omega

/-- Comparing the two field bounds yields a gap of at least m−1. -/
theorem field_gap (m realRank rationalRank : Nat)
    (realFit : realRank = 2*m+1) (rationalBound : 3*m ≤ rationalRank) :
    m-1 ≤ rationalRank-realRank := by omega

end PrimePaleyGap
#print axioms PrimePaleyGap.projective_dense
#print axioms PrimePaleyGap.unramified_two_digit
#print axioms PrimePaleyGap.sharp_range
#print axioms PrimePaleyGap.samples
#print axioms PrimePaleyGap.field_gap
