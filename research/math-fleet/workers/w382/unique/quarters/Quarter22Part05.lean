import QuarterUniversalBase

namespace Erdos142Interval90.UniversalQuarters

open FourTermInterval FourTermInterval.Packing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem case94 : Bound [14, 8, 12, 9] [15, 7] :=
  packed (.packing [(8, 2), (0, 4), (3, 3), (5, 3), (12, 2), (2, 6), (9, 4)]) (by decide +kernel)

private theorem case96 : Bound [6, 8, 12, 9] [14, 15, 7] :=
  packed (.packing [(3, 3), (6, 2), (0, 4), (8, 4), (2, 3), (9, 4)]) (by decide +kernel)

private theorem case98 : Bound [13, 8, 12, 9] [6, 14, 15, 7] :=
  packed (.packing [(0, 4), (1, 4), (10, 1), (3, 5), (8, 4), (9, 4)]) (by decide +kernel)

private theorem case100 : Bound [4, 8, 12, 9] [13, 6, 14, 15, 7] :=
  packed (.packing [(0, 4), (4, 4), (8, 1), (1, 1), (17, 1)]) (by decide +kernel)

private theorem case101 : Bound [8, 12, 9] [4, 13, 6, 14, 15, 7] :=
  packed (.packing [(8, 1), (8, 4), (0, 1)]) (by decide +kernel)

private theorem case99 : Bound [8, 12, 9] [13, 6, 14, 15, 7] :=
  splitBound 4 (by decide) case100 case101

private theorem case97 : Bound [8, 12, 9] [6, 14, 15, 7] :=
  splitBound 13 (by decide) case98 case99

private theorem case95 : Bound [8, 12, 9] [14, 15, 7] :=
  splitBound 6 (by decide) case96 case97

theorem case93 : Bound [8, 12, 9] [15, 7] :=
  splitBound 14 (by decide) case94 case95

end Erdos142Interval90.UniversalQuarters
