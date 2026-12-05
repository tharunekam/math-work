import QuarterUniversalBase

namespace Erdos142Interval90.UniversalQuarters

open FourTermInterval FourTermInterval.Packing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem case208 : Bound [11, 16, 12, 14] [8, 9] :=
  packed (.packing [(10, 2), (11, 1), (12, 2), (1, 5), (14, 1), (0, 7), (2, 1)]) (by decide +kernel)

private theorem case210 : Bound [15, 16, 12, 14] [11, 8, 9] :=
  packed (.packing [(10, 2), (13, 1), (14, 1), (12, 2), (0, 7), (1, 1)]) (by decide +kernel)

private theorem case212 : Bound [7, 16, 12, 14] [15, 11, 8, 9] :=
  packed (.packing [(10, 2), (12, 2), (2, 5), (0, 7), (1, 2)]) (by decide +kernel)

private theorem case215 : Bound [3, 2, 16, 12, 14] [7, 15, 11, 8, 9] :=
  packed (.packing [(10, 2), (12, 2), (0, 1), (2, 1)]) (by decide +kernel)

private theorem case216 : Bound [2, 16, 12, 14] [3, 7, 15, 11, 8, 9] :=
  packed (.packing [(10, 2), (12, 2), (0, 2)]) (by decide +kernel)

private theorem case214 : Bound [2, 16, 12, 14] [7, 15, 11, 8, 9] :=
  splitBound 3 (by decide) case215 case216

private theorem case217 : Bound [16, 12, 14] [2, 7, 15, 11, 8, 9] :=
  packed (.packing [(10, 2), (12, 2), (3, 1)]) (by decide +kernel)

private theorem case213 : Bound [16, 12, 14] [7, 15, 11, 8, 9] :=
  splitBound 2 (by decide) case214 case217

private theorem case211 : Bound [16, 12, 14] [15, 11, 8, 9] :=
  splitBound 7 (by decide) case212 case213

private theorem case209 : Bound [16, 12, 14] [11, 8, 9] :=
  splitBound 15 (by decide) case210 case211

theorem case207 : Bound [16, 12, 14] [8, 9] :=
  splitBound 11 (by decide) case208 case209

end Erdos142Interval90.UniversalQuarters
