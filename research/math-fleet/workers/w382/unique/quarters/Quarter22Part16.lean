import QuarterUniversalBase

namespace Erdos142Interval90.UniversalQuarters

open FourTermInterval FourTermInterval.Packing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem case250 : Bound [16, 11, 6, 14] [4, 12, 9] :=
  packed (.packing [(1, 5), (6, 5), (5, 3), (2, 4), (13, 1), (11, 3)]) (by decide +kernel)

private theorem case252 : Bound [8, 11, 6, 14] [16, 4, 12, 9] :=
  packed (.packing [(5, 3), (8, 3), (2, 4), (3, 4), (18, 1)]) (by decide +kernel)

private theorem case254 : Bound [15, 11, 6, 14] [8, 16, 4, 12, 9] :=
  packed (.packing [(3, 4), (2, 4), (11, 2), (18, 1)]) (by decide +kernel)

private theorem case255 : Bound [11, 6, 14] [15, 8, 16, 4, 12, 9] :=
  packed (.packing [(2, 4), (11, 3), (0, 7)]) (by decide +kernel)

private theorem case253 : Bound [11, 6, 14] [8, 16, 4, 12, 9] :=
  splitBound 15 (by decide) case254 case255

private theorem case251 : Bound [11, 6, 14] [16, 4, 12, 9] :=
  splitBound 8 (by decide) case252 case253

private theorem case249 : Bound [11, 6, 14] [4, 12, 9] :=
  splitBound 16 (by decide) case250 case251

private theorem case258 : Bound [15, 10, 6, 14] [11, 4, 12, 9] :=
  packed (.packing [(2, 4), (6, 4), (0, 5), (13, 1), (15, 2)]) (by decide +kernel)

private theorem case259 : Bound [10, 6, 14] [15, 11, 4, 12, 9] :=
  packed (.packing [(2, 4), (6, 4), (5, 1), (10, 3)]) (by decide +kernel)

private theorem case257 : Bound [10, 6, 14] [11, 4, 12, 9] :=
  splitBound 15 (by decide) case258 case259

private theorem case260 : Bound [6, 14] [10, 11, 4, 12, 9] :=
  packed (.packing [(5, 1), (13, 1), (0, 1), (17, 1)]) (by decide +kernel)

private theorem case256 : Bound [6, 14] [11, 4, 12, 9] :=
  splitBound 10 (by decide) case257 case260

theorem case248 : Bound [6, 14] [4, 12, 9] :=
  splitBound 11 (by decide) case249 case256

end Erdos142Interval90.UniversalQuarters
