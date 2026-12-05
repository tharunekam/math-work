import QuarterUniversalBase

namespace Erdos142Interval90.UniversalQuarters

open FourTermInterval FourTermInterval.Packing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem case314 : Bound [15, 10, 7, 4] [6, 14, 9] :=
  packed (.packing [(1, 3), (4, 3), (0, 5), (3, 4), (4, 4), (15, 2)]) (by decide +kernel)

private theorem case315 : Bound [10, 7, 4] [15, 6, 14, 9] :=
  packed (.packing [(1, 3), (4, 3), (2, 1), (0, 4), (16, 1)]) (by decide +kernel)

private theorem case313 : Bound [10, 7, 4] [6, 14, 9] :=
  splitBound 15 (by decide) case314 case315

private theorem case318 : Bound [2, 3, 7, 4] [10, 6, 14, 9] :=
  packed (.packing [(1, 1), (2, 1), (3, 4), (2, 5), (3, 5)]) (by decide +kernel)

private theorem case319 : Bound [3, 7, 4] [2, 10, 6, 14, 9] :=
  packed (.packing [(1, 2), (3, 4), (0, 4), (16, 1)]) (by decide +kernel)

private theorem case317 : Bound [3, 7, 4] [10, 6, 14, 9] :=
  splitBound 2 (by decide) case318 case319

private theorem case321 : Bound [19, 7, 4] [3, 10, 6, 14, 9] :=
  packed (.packing [(1, 6), (7, 4), (0, 4), (16, 1)]) (by decide +kernel)

private theorem case323 : Bound [12, 7, 4] [19, 3, 10, 6, 14, 9] :=
  packed (.packing [(0, 4), (2, 5), (12, 3)]) (by decide +kernel)

private theorem case324 : Bound [7, 4] [12, 19, 3, 10, 6, 14, 9] :=
  packed (.packing [(2, 3), (15, 1)]) (by decide +kernel)

private theorem case322 : Bound [7, 4] [19, 3, 10, 6, 14, 9] :=
  splitBound 12 (by decide) case323 case324

private theorem case320 : Bound [7, 4] [3, 10, 6, 14, 9] :=
  splitBound 19 (by decide) case321 case322

private theorem case316 : Bound [7, 4] [10, 6, 14, 9] :=
  splitBound 3 (by decide) case317 case320

theorem case312 : Bound [7, 4] [6, 14, 9] :=
  splitBound 10 (by decide) case313 case316

end Erdos142Interval90.UniversalQuarters
