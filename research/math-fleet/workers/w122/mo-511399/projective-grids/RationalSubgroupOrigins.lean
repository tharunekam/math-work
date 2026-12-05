import Init.Data.Int.Lemmas

namespace W122.RationalSubgroupOrigins

/-- A complete divisor list for one marked abscissa and two nonzero row quotients. -/
theorem pointDivisor (N D s k j : Int)
    (pair : (N-s*D*k)*(j-k)=s*D*k*(k-1)) :
    N-s*D*k ∣ N*(N-s*D) := by
  refine ⟨N+s*D*(j-1), ?_⟩
  calc
    N*(N-s*D) =
      (N-s*D*k)*(N+s*D*(k-1)) + s*D*(s*D*k*(k-1)) := by grind
    _ = (N-s*D*k)*(N+s*D*(k-1)) + s*D*((N-s*D*k)*(j-k)) := by rw [pair]
    _ = (N-s*D*k)*(N+s*D*(j-1)) := by grind

/-- Converse certificate used for each finite divisor candidate. -/
theorem quotientIdentity (N D s k j : Int) :
    (N-s*D*k)*j = k*(N-s*D) ↔
    (N-s*D*k)*(j-k)=s*D*k*(k-1) := by
  have eqn : (N-s*D*k)*(j-k)-s*D*k*(k-1)
      = (N-s*D*k)*j-k*(N-s*D) := by grind
  omega

#print axioms pointDivisor
#print axioms quotientIdentity
end W122.RationalSubgroupOrigins
