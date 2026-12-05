import QuarterUniversalBase

namespace Erdos142Interval90.UniversalQuarters

open FourTermInterval FourTermInterval.Packing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem case348 : Bound [7, 19, 17, 15] [4, 14, 9] :=
  packed (.packing [(7, 4), (13, 2), (15, 2), (2, 5), (16, 1), (1, 2)]) (by decide +kernel)

private theorem case350 : Bound [18, 19, 17, 15] [7, 4, 14, 9] :=
  packed (.packing [(13, 2), (16, 1), (17, 1), (15, 2), (0, 5)]) (by decide +kernel)

private theorem case351 : Bound [19, 17, 15] [18, 7, 4, 14, 9] :=
  packed (.packing [(13, 2), (15, 2), (0, 5), (1, 5)]) (by decide +kernel)

private theorem case349 : Bound [19, 17, 15] [7, 4, 14, 9] :=
  splitBound 18 (by decide) case350 case351

private theorem case347 : Bound [19, 17, 15] [4, 14, 9] :=
  splitBound 7 (by decide) case348 case349

private theorem case354 : Bound [5, 11, 17, 15] [19, 4, 14, 9] :=
  packed (.packing [(11, 2), (3, 4), (2, 3), (0, 5), (15, 1)]) (by decide +kernel)

private theorem case355 : Bound [11, 17, 15] [5, 19, 4, 14, 9] :=
  packed (.packing [(11, 2), (3, 4), (15, 1), (6, 2)]) (by decide +kernel)

private theorem case353 : Bound [11, 17, 15] [19, 4, 14, 9] :=
  splitBound 5 (by decide) case354 case355

private theorem case358 : Bound [18, 12, 17, 15] [11, 19, 4, 14, 9] :=
  packed (.packing [(15, 1), (12, 3), (0, 6), (2, 5), (3, 5), (5, 5)]) (by decide +kernel)

private theorem case359 : Bound [12, 17, 15] [18, 11, 19, 4, 14, 9] :=
  packed (.packing [(2, 5), (0, 5), (8, 4)]) (by decide +kernel)

private theorem case357 : Bound [12, 17, 15] [11, 19, 4, 14, 9] :=
  splitBound 18 (by decide) case358 case359

private theorem case361 : Bound [5, 17, 15] [12, 11, 19, 4, 14, 9] :=
  packed (.packing [(0, 5), (15, 1), (1, 2)]) (by decide +kernel)

private theorem case362 : Bound [17, 15] [5, 12, 11, 19, 4, 14, 9] :=
  packed (.packing [(15, 1), (0, 1)]) (by decide +kernel)

private theorem case360 : Bound [17, 15] [12, 11, 19, 4, 14, 9] :=
  splitBound 5 (by decide) case361 case362

private theorem case356 : Bound [17, 15] [11, 19, 4, 14, 9] :=
  splitBound 12 (by decide) case357 case360

private theorem case352 : Bound [17, 15] [19, 4, 14, 9] :=
  splitBound 11 (by decide) case353 case356

theorem case346 : Bound [17, 15] [4, 14, 9] :=
  splitBound 19 (by decide) case347 case352

end Erdos142Interval90.UniversalQuarters
