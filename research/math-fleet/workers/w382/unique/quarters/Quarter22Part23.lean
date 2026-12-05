import QuarterUniversalBase

namespace Erdos142Interval90.UniversalQuarters

open FourTermInterval FourTermInterval.Packing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem case365 : Bound [11, 7, 15] [17, 4, 14, 9] :=
  packed (.packing [(3, 4), (7, 4), (2, 3), (10, 1), (1, 5)]) (by decide +kernel)

private theorem case367 : Bound [5, 7, 15] [11, 17, 4, 14, 9] :=
  packed (.packing [(1, 2), (5, 1), (0, 5), (12, 3)]) (by decide +kernel)

private theorem case368 : Bound [7, 15] [5, 11, 17, 4, 14, 9] :=
  packed (.packing [(7, 3), (12, 3), (0, 1)]) (by decide +kernel)

private theorem case366 : Bound [7, 15] [11, 17, 4, 14, 9] :=
  splitBound 5 (by decide) case367 case368

private theorem case364 : Bound [7, 15] [17, 4, 14, 9] :=
  splitBound 11 (by decide) case365 case366

private theorem case371 : Bound [12, 10, 15] [7, 17, 4, 14, 9] :=
  packed (.packing [(0, 5), (6, 2), (10, 1), (12, 3)]) (by decide +kernel)

private theorem case373 : Bound [5, 10, 15] [12, 7, 17, 4, 14, 9] :=
  packed (.packing [(0, 5), (5, 5), (2, 3), (10, 3)]) (by decide +kernel)

private theorem case374 : Bound [10, 15] [5, 12, 7, 17, 4, 14, 9] :=
  packed (.packing [(10, 3), (0, 1)]) (by decide +kernel)

private theorem case372 : Bound [10, 15] [12, 7, 17, 4, 14, 9] :=
  splitBound 5 (by decide) case373 case374

private theorem case370 : Bound [10, 15] [7, 17, 4, 14, 9] :=
  splitBound 12 (by decide) case371 case372

private theorem case376 : Bound [18, 15] [10, 7, 17, 4, 14, 9] :=
  packed (.packing [(12, 3), (3, 5), (1, 5)]) (by decide +kernel)

private theorem case377 : Bound [15] [18, 10, 7, 17, 4, 14, 9] :=
  packed (.packing [(0, 1), (8, 4)]) (by decide +kernel)

private theorem case375 : Bound [15] [10, 7, 17, 4, 14, 9] :=
  splitBound 18 (by decide) case376 case377

private theorem case369 : Bound [15] [7, 17, 4, 14, 9] :=
  splitBound 10 (by decide) case370 case375

theorem case363 : Bound [15] [17, 4, 14, 9] :=
  splitBound 7 (by decide) case364 case369

end Erdos142Interval90.UniversalQuarters
