import QuarterUniversalBase

namespace Erdos142Interval90.UniversalQuarters

open FourTermInterval FourTermInterval.Packing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem case382 : Bound [12, 8, 6, 16] [15, 4, 14, 9] :=
  packed (.packing [(6, 2), (8, 4), (5, 1), (1, 5), (0, 6)]) (by decide +kernel)

private theorem case384 : Bound [11, 8, 6, 16] [12, 15, 4, 14, 9] :=
  packed (.packing [(1, 5), (6, 5), (2, 3), (7, 3), (16, 1)]) (by decide +kernel)

private theorem case386 : Bound [7, 8, 6, 16] [11, 12, 15, 4, 14, 9] :=
  packed (.packing [(5, 1), (7, 3), (16, 1), (0, 1)]) (by decide +kernel)

private theorem case388 : Bound [18, 8, 6, 16] [7, 11, 12, 15, 4, 14, 9] :=
  packed (.packing [(3, 5), (16, 1)]) (by decide +kernel)

private theorem case389 : Bound [8, 6, 16] [18, 7, 11, 12, 15, 4, 14, 9] :=
  packed (.packing [(10, 3), (0, 1)]) (by decide +kernel)

private theorem case387 : Bound [8, 6, 16] [7, 11, 12, 15, 4, 14, 9] :=
  splitBound 18 (by decide) case388 case389

private theorem case385 : Bound [8, 6, 16] [11, 12, 15, 4, 14, 9] :=
  splitBound 7 (by decide) case386 case387

private theorem case383 : Bound [8, 6, 16] [12, 15, 4, 14, 9] :=
  splitBound 11 (by decide) case384 case385

private theorem case381 : Bound [8, 6, 16] [15, 4, 14, 9] :=
  splitBound 12 (by decide) case382 case383

private theorem case391 : Bound [11, 6, 16] [8, 15, 4, 14, 9] :=
  packed (.packing [(1, 5), (6, 5), (7, 3), (0, 6)]) (by decide +kernel)

private theorem case393 : Bound [19, 6, 16] [11, 8, 15, 4, 14, 9] :=
  packed (.packing [(10, 3), (16, 1), (0, 1)]) (by decide +kernel)

private theorem case394 : Bound [6, 16] [19, 11, 8, 15, 4, 14, 9] :=
  packed (.packing [(7, 3), (0, 6)]) (by decide +kernel)

private theorem case392 : Bound [6, 16] [11, 8, 15, 4, 14, 9] :=
  splitBound 19 (by decide) case393 case394

private theorem case390 : Bound [6, 16] [8, 15, 4, 14, 9] :=
  splitBound 11 (by decide) case391 case392

private theorem case380 : Bound [6, 16] [15, 4, 14, 9] :=
  splitBound 8 (by decide) case381 case390

private theorem case395 : Bound [16] [6, 15, 4, 14, 9] :=
  packed (.packing [(7, 3), (16, 1), (8, 4), (0, 1)]) (by decide +kernel)

private theorem case379 : Bound [16] [15, 4, 14, 9] :=
  splitBound 6 (by decide) case380 case395

private theorem case396 : Bound [] [16, 15, 4, 14, 9] :=
  packed (.packing [(0, 1), (5, 1), (10, 1), (17, 1)]) (by decide +kernel)

theorem case378 : Bound [] [15, 4, 14, 9] :=
  splitBound 16 (by decide) case379 case396

end Erdos142Interval90.UniversalQuarters
