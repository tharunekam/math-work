import PrimeResidual
import InghamWindow

/-! Apply the verified exponent 21/32 to the upper bound for the Jacobsthal function. -/

namespace Fleet687.Ingham

/-- The canonical primorial residual is equivalent to the offsets with
`length^32 < s^21`, using the unconditional prime-gap theorem. -/
theorem primorial_residual_twenty_one_thirty_seconds :
    OMA.R_Erdos687_erdos_687_parts_iii_R3.H2 ↔ Fleet687.PrimeWindows.FarOffsets 21 32 :=
  Fleet687.PrimeWindows.canonical_residual_iff_far (by decide) (by decide)
    prime_gap_twenty_one_thirty_seconds

end Fleet687.Ingham

#print axioms Fleet687.Ingham.primorial_residual_twenty_one_thirty_seconds
