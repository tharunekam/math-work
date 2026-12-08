import PhysicalSevenGramCover
import PositiveGramWord0003
import RealRootWord0003
import GramProjectionWord0003

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Erdos132.GramProjection.Cases
open Erdos132

theorem seven_0003_real : GramProjection.CoversWord p0003 :=
  GramProjection.coversWord_of_certificates PositiveGramPacket.Cases.w0003
    RealRootCover.Cases.r0003 p0003 (by decide) PositiveGramPacket.Cases.w0003_valid
    RealRootCover.Cases.r0003_valid p0003_valid
end Erdos132.GramProjection.Cases
#print axioms Erdos132.GramProjection.Cases.seven_0003_real
