import TenPhysicalRow004
import TenPhysicalRow008
import TenPhysicalRow014
import TenPhysicalRow019
import TenPhysicalRow020
import TenPhysicalRow025
import TenPhysicalRow037
import TenPhysicalRow060
import TenPhysicalRow062
import TenPhysicalRow063
import TenPhysicalRow066
import TenPhysicalRow068
import TenPhysicalRow076
import TenPhysicalRow095
import TenPhysicalRow123
import TenPhysicalRow139
import TenPhysicalRow153
import TenPhysicalRow174
import TenPhysicalRow219
import TenPhysicalRow226

namespace Erdos132.TenUnivariate

/-- The twenty ten-site templates that survive deleting each of the 470 signed nine-site templates. -/
def residual : List (Nat × Packet) := [
  (4,Erdos132.TenPhysicalRow004.packet),
  (8,Erdos132.TenPhysicalRow008.packet),
  (14,Erdos132.TenPhysicalRow014.packet),
  (19,Erdos132.TenPhysicalRow019.packet),
  (20,Erdos132.TenPhysicalRow020.packet),
  (25,Erdos132.TenPhysicalRow025.packet),
  (37,Erdos132.TenPhysicalRow037.packet),
  (60,Erdos132.TenPhysicalRow060.packet),
  (62,Erdos132.TenPhysicalRow062.packet),
  (63,Erdos132.TenPhysicalRow063.packet),
  (66,Erdos132.TenPhysicalRow066.packet),
  (68,Erdos132.TenPhysicalRow068.packet),
  (76,Erdos132.TenPhysicalRow076.packet),
  (95,Erdos132.TenPhysicalRow095.packet),
  (123,Erdos132.TenPhysicalRow123.packet),
  (139,Erdos132.TenPhysicalRow139.packet),
  (153,Erdos132.TenPhysicalRow153.packet),
  (174,Erdos132.TenPhysicalRow174.packet),
  (219,Erdos132.TenPhysicalRow219.packet),
  (226,Erdos132.TenPhysicalRow226.packet)
]

theorem exactly_twenty : residual.length=20 := rfl

end Erdos132.TenUnivariate
#print axioms Erdos132.TenUnivariate.exactly_twenty
