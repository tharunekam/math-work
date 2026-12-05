import QuarterUniversalBase

namespace Erdos142Interval90.UniversalQuarters

open FourTermInterval FourTermInterval.Packing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem case283 : Bound [11, 8, 14] [15, 6, 12, 9] :=
  packed (.packing [(5, 3), (8, 3), (2, 6), (3, 5), (0, 7)]) (by decide +kernel)

private theorem case285 : Bound [7, 8, 14] [11, 15, 6, 12, 9] :=
  packed (.packing [(2, 6), (0, 7), (1, 2), (4, 3), (16, 1)]) (by decide +kernel)

private theorem case287 : Bound [18, 8, 14] [7, 11, 15, 6, 12, 9] :=
  packed (.packing [(3, 5), (2, 6), (16, 1)]) (by decide +kernel)

private theorem case288 : Bound [8, 14] [18, 7, 11, 15, 6, 12, 9] :=
  packed (.packing [(2, 6), (10, 3)]) (by decide +kernel)

private theorem case286 : Bound [8, 14] [7, 11, 15, 6, 12, 9] :=
  splitBound 18 (by decide) case287 case288

private theorem case284 : Bound [8, 14] [11, 15, 6, 12, 9] :=
  splitBound 7 (by decide) case285 case286

private theorem case282 : Bound [8, 14] [15, 6, 12, 9] :=
  splitBound 11 (by decide) case283 case284

private theorem case289 : Bound [14] [8, 15, 6, 12, 9] :=
  packed (.packing [(11, 3), (0, 7), (1, 1), (10, 3)]) (by decide +kernel)

theorem case281 : Bound [14] [15, 6, 12, 9] :=
  splitBound 8 (by decide) case282 case289

end Erdos142Interval90.UniversalQuarters
