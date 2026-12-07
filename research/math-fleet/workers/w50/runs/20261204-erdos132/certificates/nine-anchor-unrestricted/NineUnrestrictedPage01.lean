import NineCoreUnrestricted
import NinePhysicalPage01

namespace Erdos132.NineCoreUnrestricted.Page01

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

theorem row6 : ForcesThree 6 0xb4c01c28a6586d205a208448200 :=
  forces_three (by decide +kernel) Erdos132.NineQuartetCensus.Physical01.row6_three
#print axioms row6

theorem row7 : ForcesThree 6 0x4a209205292a8ac12449b291200 :=
  forces_three (by decide +kernel) Erdos132.NineQuartetCensus.Physical01.row7_three
#print axioms row7

theorem row13 : ForcesThree 6 0xa6d4e32130422db4ca00128a200 :=
  forces_three (by decide +kernel) Erdos132.NineQuartetCensus.Physical01.row13_three
#print axioms row13

theorem row15 : ForcesThree 6 0xb55a69b6d252b0b25d69071a200 :=
  forces_three (by decide +kernel) Erdos132.NineQuartetCensus.Physical01.row15_three
#print axioms row15

theorem row16 : ForcesThree 6 0xb6d2ddb2b3615286e98c891a200 :=
  forces_three (by decide +kernel) Erdos132.NineQuartetCensus.Physical01.row16_three
#print axioms row16

end Erdos132.NineCoreUnrestricted.Page01
