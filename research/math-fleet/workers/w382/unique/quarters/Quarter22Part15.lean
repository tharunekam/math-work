import QuarterUniversalBase

namespace Erdos142Interval90.UniversalQuarters

open FourTermInterval FourTermInterval.Packing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem case238 : Bound [2, 4, 6, 14] [12, 9] :=
  packed (.packing [(0, 2), (2, 2), (2, 4), (1, 1), (4, 1), (13, 1), (11, 3)]) (by decide +kernel)

private theorem case241 : Bound [10, 7, 4, 6, 14] [2, 12, 9] :=
  packed (.packing [(1, 3), (4, 1), (4, 2), (4, 3), (6, 4), (0, 7), (3, 4)]) (by decide +kernel)

private theorem case242 : Bound [7, 4, 6, 14] [10, 2, 12, 9] :=
  packed (.packing [(4, 1), (0, 7), (3, 4), (1, 6), (14, 2)]) (by decide +kernel)

private theorem case240 : Bound [7, 4, 6, 14] [2, 12, 9] :=
  splitBound 10 (by decide) case241 case242

private theorem case244 : Bound [16, 4, 6, 14] [7, 2, 12, 9] :=
  packed (.packing [(3, 1), (4, 2), (1, 5), (13, 1), (14, 2)]) (by decide +kernel)

private theorem case246 : Bound [8, 4, 6, 14] [16, 7, 2, 12, 9] :=
  packed (.packing [(4, 2), (3, 1), (8, 3), (18, 1)]) (by decide +kernel)

private theorem case247 : Bound [4, 6, 14] [8, 16, 7, 2, 12, 9] :=
  packed (.packing [(3, 1), (6, 4), (11, 3)]) (by decide +kernel)

private theorem case245 : Bound [4, 6, 14] [16, 7, 2, 12, 9] :=
  splitBound 8 (by decide) case246 case247

private theorem case243 : Bound [4, 6, 14] [7, 2, 12, 9] :=
  splitBound 16 (by decide) case244 case245

private theorem case239 : Bound [4, 6, 14] [2, 12, 9] :=
  splitBound 7 (by decide) case240 case243

theorem case237 : Bound [4, 6, 14] [12, 9] :=
  splitBound 2 (by decide) case238 case239

end Erdos142Interval90.UniversalQuarters
