import QuarterUniversalBase

namespace Erdos142Interval90.UniversalQuarters

open FourTermInterval FourTermInterval.Packing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem case327 : Bound [12, 8, 4] [7, 6, 14, 9] :=
  packed (.packing [(0, 4), (4, 4), (1, 1), (10, 1), (12, 3)]) (by decide +kernel)

private theorem case330 : Bound [3, 2, 8, 4] [12, 7, 6, 14, 9] :=
  packed (.packing [(1, 1), (2, 1), (3, 5), (15, 2)]) (by decide +kernel)

private theorem case333 : Bound [17, 15, 2, 8, 4] [3, 12, 7, 6, 14, 9] :=
  packed (.packing [(2, 3), (15, 1), (13, 2)]) (by decide +kernel)

private theorem case334 : Bound [15, 2, 8, 4] [17, 3, 12, 7, 6, 14, 9] :=
  packed (.packing [(2, 3), (10, 3)]) (by decide +kernel)

private theorem case332 : Bound [15, 2, 8, 4] [3, 12, 7, 6, 14, 9] :=
  splitBound 17 (by decide) case333 case334

private theorem case335 : Bound [2, 8, 4] [15, 3, 12, 7, 6, 14, 9] :=
  packed (.packing [(2, 3), (10, 3)]) (by decide +kernel)

private theorem case331 : Bound [2, 8, 4] [3, 12, 7, 6, 14, 9] :=
  splitBound 15 (by decide) case332 case335

private theorem case329 : Bound [2, 8, 4] [12, 7, 6, 14, 9] :=
  splitBound 3 (by decide) case330 case331

private theorem case337 : Bound [15, 8, 4] [2, 12, 7, 6, 14, 9] :=
  packed (.packing [(0, 5), (11, 2), (18, 1)]) (by decide +kernel)

private theorem case339 : Bound [18, 8, 4] [15, 2, 12, 7, 6, 14, 9] :=
  packed (.packing [(3, 5), (16, 1)]) (by decide +kernel)

private theorem case340 : Bound [8, 4] [18, 15, 2, 12, 7, 6, 14, 9] :=
  packed (.packing [(10, 3)]) (by decide +kernel)

private theorem case338 : Bound [8, 4] [15, 2, 12, 7, 6, 14, 9] :=
  splitBound 18 (by decide) case339 case340

private theorem case336 : Bound [8, 4] [2, 12, 7, 6, 14, 9] :=
  splitBound 15 (by decide) case337 case338

private theorem case328 : Bound [8, 4] [12, 7, 6, 14, 9] :=
  splitBound 2 (by decide) case329 case336

private theorem case326 : Bound [8, 4] [7, 6, 14, 9] :=
  splitBound 12 (by decide) case327 case328

private theorem case342 : Bound [15, 4] [8, 7, 6, 14, 9] :=
  packed (.packing [(1, 1), (0, 5), (11, 2), (12, 3)]) (by decide +kernel)

private theorem case343 : Bound [4] [15, 8, 7, 6, 14, 9] :=
  packed (.packing [(1, 1), (10, 1), (16, 1)]) (by decide +kernel)

private theorem case341 : Bound [4] [8, 7, 6, 14, 9] :=
  splitBound 15 (by decide) case342 case343

theorem case325 : Bound [4] [7, 6, 14, 9] :=
  splitBound 8 (by decide) case326 case341

end Erdos142Interval90.UniversalQuarters
