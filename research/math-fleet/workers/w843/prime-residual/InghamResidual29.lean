import PrimeResidual
import InghamWindow

/-! Apply the verified exponent 29/45 to the upper bound for the Jacobsthal function. -/

namespace Fleet687.Ingham

/-- The canonical primorial residual is equivalent to the offsets with
`length^45 < s^29`, using the unconditional prime-gap theorem. -/
theorem primorial_residual_29_over_45 :
    OMA.R_Erdos687_erdos_687_parts_iii_R3.H2 ↔ Fleet687.PrimeWindows.FarOffsets 29 45 :=
  Fleet687.PrimeWindows.canonical_residual_iff_far (by decide) (by decide)
    prime_gap_29_over_45

end Fleet687.Ingham

#print axioms Fleet687.Ingham.primorial_residual_29_over_45
