import QuarterUniversalBase

namespace Erdos142Interval90.UniversalQuarters

open FourTermInterval FourTermInterval.Packing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem case220 : Bound [7, 13, 12, 14] [16, 8, 9] :=
  packed (.packing [(11, 1), (12, 1), (4, 3), (2, 5), (1, 6), (0, 7)]) (by decide +kernel)

private theorem case222 : Bound [6, 13, 12, 14] [7, 16, 8, 9] :=
  packed (.packing [(11, 1), (12, 1), (2, 4), (0, 6), (3, 1)]) (by decide +kernel)

private theorem case223 : Bound [13, 12, 14] [6, 7, 16, 8, 9] :=
  packed (.packing [(11, 1), (12, 1), (0, 1), (17, 1)]) (by decide +kernel)

private theorem case221 : Bound [13, 12, 14] [7, 16, 8, 9] :=
  splitBound 6 (by decide) case222 case223

private theorem case219 : Bound [13, 12, 14] [16, 8, 9] :=
  splitBound 7 (by decide) case220 case221

private theorem case227 : Bound [0, 2, 6, 12, 14] [13, 16, 8, 9] :=
  packed (.packing [(0, 2), (2, 4), (0, 6), (0, 1), (2, 5)]) (by decide +kernel)

private theorem case228 : Bound [2, 6, 12, 14] [0, 13, 16, 8, 9] :=
  packed (.packing [(2, 4), (2, 5), (1, 1), (12, 3)]) (by decide +kernel)

private theorem case226 : Bound [2, 6, 12, 14] [13, 16, 8, 9] :=
  splitBound 0 (by decide) case227 case228

private theorem case230 : Bound [18, 6, 12, 14] [2, 13, 16, 8, 9] :=
  packed (.packing [(0, 6), (6, 4), (12, 3), (3, 1), (11, 3)]) (by decide +kernel)

private theorem case231 : Bound [6, 12, 14] [18, 2, 13, 16, 8, 9] :=
  packed (.packing [(3, 1), (11, 3), (0, 7)]) (by decide +kernel)

private theorem case229 : Bound [6, 12, 14] [2, 13, 16, 8, 9] :=
  splitBound 18 (by decide) case230 case231

private theorem case225 : Bound [6, 12, 14] [13, 16, 8, 9] :=
  splitBound 2 (by decide) case226 case229

private theorem case233 : Bound [7, 12, 14] [6, 13, 16, 8, 9] :=
  packed (.packing [(2, 5), (0, 7), (1, 2), (7, 4)]) (by decide +kernel)

private theorem case234 : Bound [12, 14] [7, 6, 13, 16, 8, 9] :=
  packed (.packing [(11, 3), (12, 3), (0, 1)]) (by decide +kernel)

private theorem case232 : Bound [12, 14] [6, 13, 16, 8, 9] :=
  splitBound 7 (by decide) case233 case234

private theorem case224 : Bound [12, 14] [13, 16, 8, 9] :=
  splitBound 6 (by decide) case225 case232

theorem case218 : Bound [12, 14] [16, 8, 9] :=
  splitBound 13 (by decide) case219 case224

end Erdos142Interval90.UniversalQuarters
