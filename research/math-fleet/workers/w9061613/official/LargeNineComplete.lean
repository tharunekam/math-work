import LargeNine
import FrontierAll
namespace PentominoPhysicalZones

theorem registered_nine_large : ∀ n≥30, PentominoHoleExclusions.ConstrainedExcluded n 9 :=
  nine_large_of_dictionary PentominoOrdinaryFrontier.all_certificates

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.registered_nine_large
