import NineCoreUnrestricted
import NinePhysicalPage00

namespace Erdos132.NineCoreUnrestricted.Page00

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

theorem row1 : ForcesThree 6 0x964b1c8e37137237236da249000 :=
  forces_three (by decide +kernel) Erdos132.NineQuartetCensus.Physical00.row1_three
#print axioms row1

theorem row2 : ForcesThree 6 0xadb7034c36830d14c2688489000 :=
  forces_three (by decide +kernel) Erdos132.NineQuartetCensus.Physical00.row2_three
#print axioms row2

theorem row3 : ForcesThree 5 0x4924514d1689682058414689000 :=
  forces_three (by decide +kernel) Erdos132.NineQuartetCensus.Physical00.row3_three
#print axioms row3

theorem row4 : ForcesThree 6 0xaad32088a901812221682451000 :=
  forces_three (by decide +kernel) Erdos132.NineQuartetCensus.Physical00.row4_three
#print axioms row4

theorem row5 : ForcesThree 6 0x92114d12364825b448200208200 :=
  forces_three (by decide +kernel) Erdos132.NineQuartetCensus.Physical00.row5_three
#print axioms row5

end Erdos132.NineCoreUnrestricted.Page00
