import NineCoreUnrestricted
import NinePhysicalPage03

namespace Erdos132.NineCoreUnrestricted.Page03

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

theorem row25 : ForcesThree 6 0x6db7503108482826084d1009240 :=
  forces_three (by decide +kernel) Erdos132.NineQuartetCensus.Physical03.row25_three
#print axioms row25

theorem row27 : ForcesThree 6 0x6d36d06530616156434ec691240 :=
  forces_three (by decide +kernel) Erdos132.NineQuartetCensus.Physical03.row27_three
#print axioms row27

theorem row28 : ForcesThree 6 0x4925144da90b88c6633548ca240 :=
  forces_three (by decide +kernel) Erdos132.NineQuartetCensus.Physical03.row28_three
#print axioms row28

theorem row29 : ForcesThree 6 0x6db76232285200b28105a012240 :=
  forces_three (by decide +kernel) Erdos132.NineQuartetCensus.Physical03.row29_three
#print axioms row29

theorem row30 : ForcesThree 6 0xb6da69169a084cd4116ac0d2240 :=
  forces_three (by decide +kernel) Erdos132.NineQuartetCensus.Physical03.row30_three
#print axioms row30

end Erdos132.NineCoreUnrestricted.Page03
