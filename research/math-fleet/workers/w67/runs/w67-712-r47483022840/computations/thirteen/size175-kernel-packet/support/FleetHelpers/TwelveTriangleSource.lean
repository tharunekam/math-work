import FleetHelpers.TwelveTriangleRows00
import FleetHelpers.TwelveTriangleRows01
import FleetHelpers.TwelveTriangleRows02
import FleetHelpers.TwelveTriangleRows03
import FleetHelpers.TwelveTriangleRows04
import FleetHelpers.TwelveTriangleRows05
import FleetHelpers.TwelveTriangleRows06
import FleetHelpers.TwelveTriangleRows07
import FleetHelpers.TwelveTriangleRows08
import FleetHelpers.TwelveTriangleRows09
import FleetHelpers.TwelveTriangleRows10
import FleetHelpers.TwelveTriangleRows11
import FleetHelpers.TwelveTriangleRows12
import FleetHelpers.TwelveTriangleRows13
import FleetHelpers.TwelveTriangleRows14
import FleetHelpers.TwelveTriangleRows15
import FleetHelpers.TwelveTriangleRows16
import FleetHelpers.TwelveTriangleRows17
import FleetHelpers.TwelveTriangleRows18

namespace FleetHelpers.TriangleDictionary.Twelve.Facets
open FleetHelpers.CoreDegreeFrontier
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

theorem source_words : (triples 12).zipIdx = (source0 ++ (source1 ++ (source2 ++ (source3 ++ (source4 ++ (source5 ++ (source6 ++ (source7 ++ (source8 ++ (source9 ++ (source10 ++ (source11 ++ (source12 ++ (source13 ++ (source14 ++ (source15 ++ (source16 ++ (source17 ++ source18)))))))))))))))))) := by decide +kernel

end FleetHelpers.TriangleDictionary.Twelve.Facets
