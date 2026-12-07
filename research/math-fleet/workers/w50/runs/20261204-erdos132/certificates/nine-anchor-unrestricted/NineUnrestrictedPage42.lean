import NineCoreUnrestricted
import NinePhysicalPage42

namespace Erdos132.NineCoreUnrestricted.Page42

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

theorem row302 : ForcesThree 6 0x8110d0062a18253719b22691288 :=
  forces_three (by decide +kernel) Erdos132.NineQuartetCensus.Physical42.row302_three
#print axioms row302

theorem row303 : ForcesThree 5 0x6db6930da60b09161a4cc099288 :=
  forces_three (by decide +kernel) Erdos132.NineQuartetCensus.Physical42.row303_three
#print axioms row303

theorem row305 : ForcesThree 6 0x49a8928da863291ae18ad8d9288 :=
  forces_three (by decide +kernel) Erdos132.NineQuartetCensus.Physical42.row305_three
#print axioms row305

theorem row306 : ForcesThree 6 0x964323b24aeb90cacc963919288 :=
  forces_three (by decide +kernel) Erdos132.NineQuartetCensus.Physical42.row306_three
#print axioms row306

theorem row307 : ForcesThree 6 0xb6daeb55da82741ad0b4c0c2288 :=
  forces_three (by decide +kernel) Erdos132.NineQuartetCensus.Physical42.row307_three
#print axioms row307

end Erdos132.NineCoreUnrestricted.Page42
