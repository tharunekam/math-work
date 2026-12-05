import QuarterUniversalBase

namespace Erdos142Interval90.UniversalQuarters

open FourTermInterval FourTermInterval.Packing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem case294 : Bound [12, 8, 6, 4] [14, 9] :=
  packed (.packing [(0, 4), (2, 2), (6, 2), (4, 4), (3, 1), (12, 3), (1, 6)]) (by decide +kernel)

private theorem case297 : Bound [11, 3, 8, 6, 4] [12, 14, 9] :=
  packed (.packing [(2, 2), (3, 1), (4, 2), (3, 4), (1, 5), (3, 5)]) (by decide +kernel)

private theorem case298 : Bound [3, 8, 6, 4] [11, 12, 14, 9] :=
  packed (.packing [(2, 2), (3, 1), (4, 2), (3, 5), (15, 2)]) (by decide +kernel)

private theorem case296 : Bound [3, 8, 6, 4] [12, 14, 9] :=
  splitBound 11 (by decide) case297 case298

private theorem case299 : Bound [8, 6, 4] [3, 12, 14, 9] :=
  packed (.packing [(2, 2), (4, 2), (4, 1), (1, 5), (13, 2)]) (by decide +kernel)

private theorem case295 : Bound [8, 6, 4] [12, 14, 9] :=
  splitBound 3 (by decide) case296 case299

private theorem case293 : Bound [8, 6, 4] [14, 9] :=
  splitBound 12 (by decide) case294 case295

private theorem case303 : Bound [15, 13, 7, 6, 4] [8, 14, 9] :=
  packed (.packing [(4, 1), (4, 3), (0, 2), (3, 4), (1, 6), (15, 1)]) (by decide +kernel)

private theorem case304 : Bound [13, 7, 6, 4] [15, 8, 14, 9] :=
  packed (.packing [(4, 1), (4, 3), (0, 2), (1, 6), (6, 5)]) (by decide +kernel)

private theorem case302 : Bound [13, 7, 6, 4] [8, 14, 9] :=
  splitBound 15 (by decide) case303 case304

private theorem case305 : Bound [7, 6, 4] [13, 8, 14, 9] :=
  packed (.packing [(4, 1), (0, 2), (1, 3), (3, 4), (16, 1)]) (by decide +kernel)

private theorem case301 : Bound [7, 6, 4] [8, 14, 9] :=
  splitBound 13 (by decide) case302 case305

private theorem case308 : Bound [16, 2, 6, 4] [7, 8, 14, 9] :=
  packed (.packing [(0, 2), (1, 1), (6, 5), (15, 1), (10, 3)]) (by decide +kernel)

private theorem case309 : Bound [2, 6, 4] [16, 7, 8, 14, 9] :=
  packed (.packing [(0, 2), (1, 1), (10, 1), (17, 1)]) (by decide +kernel)

private theorem case307 : Bound [2, 6, 4] [7, 8, 14, 9] :=
  splitBound 16 (by decide) case308 case309

private theorem case310 : Bound [6, 4] [2, 7, 8, 14, 9] :=
  packed (.packing [(3, 1), (1, 5), (0, 6), (13, 2)]) (by decide +kernel)

private theorem case306 : Bound [6, 4] [7, 8, 14, 9] :=
  splitBound 2 (by decide) case307 case310

private theorem case300 : Bound [6, 4] [8, 14, 9] :=
  splitBound 7 (by decide) case301 case306

theorem case292 : Bound [6, 4] [14, 9] :=
  splitBound 8 (by decide) case293 case300

end Erdos142Interval90.UniversalQuarters
