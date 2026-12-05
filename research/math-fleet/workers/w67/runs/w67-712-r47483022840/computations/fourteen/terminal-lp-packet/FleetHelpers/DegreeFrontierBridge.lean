import FleetHelpers.DegreeFrontier
import FleetHelpers.CoreDegreeFrontier

namespace FleetHelpers.DegreeFrontierBridge

open FleetHelpers.LinkCertificate FleetHelpers.LinkGeometry FleetHelpers.DegreeFrontier

/-- A certificate over the standalone dictionaries checks the identical registered mask. -/
theorem transfer {n old want m : Nat}
    (closed : (present (CoreDegreeFrontier.pairs n).length m).length = want →
      CoreDegreeFrontier.Legal n old m → CoreDegreeFrontier.MeetsMinimum n old want m → False)
    (count : (present (pairs n).length m).length = want)
    (legal : Legal n old m) (degrees : MeetsMinimum n old want m) : False :=
  closed count legal degrees

end FleetHelpers.DegreeFrontierBridge
