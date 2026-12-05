import QuarterUniversalBase

namespace Erdos142Interval90.UniversalQuarters

open FourTermInterval FourTermInterval.Packing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem case131 : Bound [11, 14, 17, 13, 9] [12, 7] :=
  packed (.packing [(5, 4), (8, 3), (11, 2), (11, 3), (9, 4), (4, 5), (0, 3)]) (by decide +kernel)

private theorem case132 : Bound [14, 17, 13, 9] [11, 12, 7] :=
  packed (.packing [(5, 4), (9, 4), (14, 1), (4, 5), (0, 3), (2, 6)]) (by decide +kernel)

private theorem case130 : Bound [14, 17, 13, 9] [12, 7] :=
  splitBound 11 (by decide) case131 case132

private theorem case134 : Bound [19, 17, 13, 9] [14, 12, 7] :=
  packed (.packing [(5, 4), (13, 2), (9, 4), (10, 3), (17, 1), (0, 3)]) (by decide +kernel)

private theorem case136 : Bound [3, 17, 13, 9] [19, 14, 12, 7] :=
  packed (.packing [(5, 4), (9, 4), (0, 3), (11, 2), (3, 5), (1, 1)]) (by decide +kernel)

private theorem case137 : Bound [17, 13, 9] [3, 19, 14, 12, 7] :=
  packed (.packing [(5, 4), (9, 4), (11, 2), (0, 2)]) (by decide +kernel)

private theorem case135 : Bound [17, 13, 9] [19, 14, 12, 7] :=
  splitBound 3 (by decide) case136 case137

private theorem case133 : Bound [17, 13, 9] [14, 12, 7] :=
  splitBound 19 (by decide) case134 case135

theorem case129 : Bound [17, 13, 9] [12, 7] :=
  splitBound 14 (by decide) case130 case133

end Erdos142Interval90.UniversalQuarters
