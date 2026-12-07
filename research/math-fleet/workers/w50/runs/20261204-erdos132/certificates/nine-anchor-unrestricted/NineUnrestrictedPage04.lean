import NineCoreUnrestricted
import NinePhysicalPage04

namespace Erdos132.NineCoreUnrestricted.Page04

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

theorem row35 : ForcesThree 6 0x42d0aa755acd6ac0ed4216d2240 :=
  forces_three (by decide +kernel) Erdos132.NineQuartetCensus.Physical04.row35_three
#print axioms row35

theorem row36 : ForcesThree 6 0xb40a9576aaca75c0d3a216d2240 :=
  forces_three (by decide +kernel) Erdos132.NineQuartetCensus.Physical04.row36_three
#print axioms row36

theorem row40 : ForcesThree 6 0x6db69a71a8d435170aac88d2240 :=
  forces_three (by decide +kernel) Erdos132.NineQuartetCensus.Physical04.row40_three
#print axioms row40

theorem row42 : ForcesThree 6 0x92cb2112181c94ab21b508d2240 :=
  forces_three (by decide +kernel) Erdos132.NineQuartetCensus.Physical04.row42_three
#print axioms row42

theorem row44 : ForcesThree 6 0xb6da69969b09b6286cb118d2240 :=
  forces_three (by decide +kernel) Erdos132.NineQuartetCensus.Physical04.row44_three
#print axioms row44

end Erdos132.NineCoreUnrestricted.Page04
