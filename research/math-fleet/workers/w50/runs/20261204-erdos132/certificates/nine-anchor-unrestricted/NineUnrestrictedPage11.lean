import NineCoreUnrestricted
import NinePhysicalPage11

namespace Erdos132.NineCoreUnrestricted.Page11

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

theorem row100 : ForcesThree 6 0x24a62806a02d893a138910d3440 :=
  forces_three (by decide +kernel) Erdos132.NineQuartetCensus.Physical11.row100_three
#print axioms row100

theorem row101 : ForcesThree 6 0xb6d628b45a98ad2012ae10d3440 :=
  forces_three (by decide +kernel) Erdos132.NineQuartetCensus.Physical11.row101_three
#print axioms row101

theorem row104 : ForcesThree 6 0x6dc65b24b6e33134cb521b13440 :=
  forces_three (by decide +kernel) Erdos132.NineQuartetCensus.Physical11.row104_three
#print axioms row104

theorem row105 : ForcesThree 6 0x924aa449594974888d855b13440 :=
  forces_three (by decide +kernel) Erdos132.NineQuartetCensus.Physical11.row105_three
#print axioms row105

theorem row106 : ForcesThree 6 0x3512d121da806504404e241b440 :=
  forces_three (by decide +kernel) Erdos132.NineQuartetCensus.Physical11.row106_three
#print axioms row106

end Erdos132.NineCoreUnrestricted.Page11
