import FleetHelpers.RegistrationBasis

namespace FleetHelpers.RegistrationBasis.Order10
open FleetHelpers.LinkGeometry FleetHelpers.RegisteredLinks
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem pair_basis : (pairRows 10).Nodup ∧
    (pairRows 10).toFinset = (Finset.univ : Finset (Fin 10)).powersetCard 2 :=
  ⟨by decide +kernel, by decide +kernel⟩

end FleetHelpers.RegistrationBasis.Order10
