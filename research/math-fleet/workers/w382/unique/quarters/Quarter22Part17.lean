import QuarterUniversalBase

namespace Erdos142Interval90.UniversalQuarters

open FourTermInterval FourTermInterval.Packing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem case264 : Bound [11, 17, 15, 14] [6, 12, 9] :=
  packed (.packing [(8, 3), (11, 2), (14, 1), (11, 3), (3, 4), (15, 2), (0, 5)]) (by decide +kernel)

private theorem case266 : Bound [19, 17, 15, 14] [11, 6, 12, 9] :=
  packed (.packing [(13, 2), (14, 1), (15, 2), (17, 1), (0, 5), (1, 1)]) (by decide +kernel)

private theorem case269 : Bound [10, 5, 17, 15, 14] [19, 11, 6, 12, 9] :=
  packed (.packing [(0, 5), (14, 1), (5, 5), (2, 1)]) (by decide +kernel)

private theorem case270 : Bound [5, 17, 15, 14] [10, 19, 11, 6, 12, 9] :=
  packed (.packing [(14, 1), (2, 1), (0, 7)]) (by decide +kernel)

private theorem case268 : Bound [5, 17, 15, 14] [19, 11, 6, 12, 9] :=
  splitBound 10 (by decide) case269 case270

private theorem case271 : Bound [17, 15, 14] [5, 19, 11, 6, 12, 9] :=
  packed (.packing [(14, 1), (2, 6), (0, 7)]) (by decide +kernel)

private theorem case267 : Bound [17, 15, 14] [19, 11, 6, 12, 9] :=
  splitBound 5 (by decide) case268 case271

private theorem case265 : Bound [17, 15, 14] [11, 6, 12, 9] :=
  splitBound 19 (by decide) case266 case267

private theorem case263 : Bound [17, 15, 14] [6, 12, 9] :=
  splitBound 11 (by decide) case264 case265

private theorem case273 : Bound [7, 15, 14] [17, 6, 12, 9] :=
  packed (.packing [(3, 4), (13, 1), (0, 7), (1, 3), (2, 6)]) (by decide +kernel)

private theorem case275 : Bound [5, 15, 14] [7, 17, 6, 12, 9] :=
  packed (.packing [(0, 5), (5, 3), (13, 1), (2, 1), (18, 1)]) (by decide +kernel)

private theorem case277 : Bound [16, 15, 14] [5, 7, 17, 6, 12, 9] :=
  packed (.packing [(13, 1), (14, 2), (0, 1)]) (by decide +kernel)

private theorem case279 : Bound [2, 15, 14] [16, 5, 7, 17, 6, 12, 9] :=
  packed (.packing [(2, 6), (0, 1)]) (by decide +kernel)

private theorem case280 : Bound [15, 14] [2, 16, 5, 7, 17, 6, 12, 9] :=
  packed (.packing [(3, 5)]) (by decide +kernel)

private theorem case278 : Bound [15, 14] [16, 5, 7, 17, 6, 12, 9] :=
  splitBound 2 (by decide) case279 case280

private theorem case276 : Bound [15, 14] [5, 7, 17, 6, 12, 9] :=
  splitBound 16 (by decide) case277 case278

private theorem case274 : Bound [15, 14] [7, 17, 6, 12, 9] :=
  splitBound 5 (by decide) case275 case276

private theorem case272 : Bound [15, 14] [17, 6, 12, 9] :=
  splitBound 7 (by decide) case273 case274

theorem case262 : Bound [15, 14] [6, 12, 9] :=
  splitBound 17 (by decide) case263 case272

end Erdos142Interval90.UniversalQuarters
