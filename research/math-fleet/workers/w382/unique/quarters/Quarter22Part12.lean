import QuarterUniversalBase

namespace Erdos142Interval90.UniversalQuarters

open FourTermInterval FourTermInterval.Packing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem case197 : Bound [11, 16, 8, 12, 14] [9] :=
  packed (.packing [(4, 4), (5, 3), (10, 2), (11, 1), (8, 3), (12, 2), (8, 4), (1, 5), (3, 4)]) (by decide +kernel)

private theorem case198 : Bound [16, 8, 12, 14] [11, 9] :=
  packed (.packing [(4, 4), (10, 2), (12, 2), (8, 4), (13, 1), (5, 1), (0, 1)]) (by decide +kernel)

private theorem case196 : Bound [16, 8, 12, 14] [9] :=
  splitBound 11 (by decide) case197 case198

private theorem case200 : Bound [11, 8, 12, 14] [16, 9] :=
  packed (.packing [(5, 3), (8, 2), (11, 1), (8, 3), (0, 4), (2, 6), (3, 4)]) (by decide +kernel)

private theorem case203 : Bound [4, 2, 8, 12, 14] [11, 16, 9] :=
  packed (.packing [(0, 4), (2, 2), (8, 2), (2, 6), (1, 1), (12, 1), (2, 5)]) (by decide +kernel)

private theorem case204 : Bound [2, 8, 12, 14] [4, 11, 16, 9] :=
  packed (.packing [(8, 2), (2, 6), (12, 1), (2, 5), (0, 1)]) (by decide +kernel)

private theorem case202 : Bound [2, 8, 12, 14] [11, 16, 9] :=
  splitBound 4 (by decide) case203 case204

private theorem case205 : Bound [8, 12, 14] [2, 11, 16, 9] :=
  packed (.packing [(8, 2), (0, 4), (12, 1), (5, 1), (17, 1)]) (by decide +kernel)

private theorem case201 : Bound [8, 12, 14] [11, 16, 9] :=
  splitBound 2 (by decide) case202 case205

private theorem case199 : Bound [8, 12, 14] [16, 9] :=
  splitBound 11 (by decide) case200 case201

theorem case195 : Bound [8, 12, 14] [9] :=
  splitBound 16 (by decide) case196 case199

end Erdos142Interval90.UniversalQuarters
