import QuarterUniversalBase

namespace Erdos142Interval90.UniversalQuarters

open FourTermInterval FourTermInterval.Packing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem case158 : Bound [2, 4, 6, 9] [13, 12, 7] :=
  packed (.packing [(0, 2), (2, 2), (1, 1), (2, 4), (6, 5), (17, 1)]) (by decide +kernel)

private theorem case161 : Bound [11, 14, 4, 6, 9] [2, 13, 12, 7] :=
  packed (.packing [(4, 5), (0, 3), (5, 3), (1, 5), (6, 4), (11, 3)]) (by decide +kernel)

private theorem case162 : Bound [14, 4, 6, 9] [11, 2, 13, 12, 7] :=
  packed (.packing [(4, 5), (0, 3), (4, 2), (14, 1)]) (by decide +kernel)

private theorem case160 : Bound [14, 4, 6, 9] [2, 13, 12, 7] :=
  splitBound 11 (by decide) case161 case162

private theorem case163 : Bound [4, 6, 9] [14, 2, 13, 12, 7] :=
  packed (.packing [(0, 3), (4, 2), (1, 5), (17, 1)]) (by decide +kernel)

private theorem case159 : Bound [4, 6, 9] [2, 13, 12, 7] :=
  splitBound 14 (by decide) case160 case163

private theorem case157 : Bound [4, 6, 9] [13, 12, 7] :=
  splitBound 2 (by decide) case158 case159

private theorem case166 : Bound [14, 11, 6, 9] [4, 13, 12, 7] :=
  packed (.packing [(0, 3), (5, 3), (2, 4), (1, 5), (11, 3)]) (by decide +kernel)

private theorem case167 : Bound [11, 6, 9] [14, 4, 13, 12, 7] :=
  packed (.packing [(0, 3), (8, 1), (1, 5), (17, 1)]) (by decide +kernel)

private theorem case165 : Bound [11, 6, 9] [4, 13, 12, 7] :=
  splitBound 14 (by decide) case166 case167

private theorem case169 : Bound [14, 6, 9] [11, 4, 13, 12, 7] :=
  packed (.packing [(0, 3), (2, 4), (14, 1), (18, 1)]) (by decide +kernel)

private theorem case171 : Bound [3, 6, 9] [14, 11, 4, 13, 12, 7] :=
  packed (.packing [(0, 3), (3, 6), (16, 1)]) (by decide +kernel)

private theorem case172 : Bound [6, 9] [3, 14, 11, 4, 13, 12, 7] :=
  packed (.packing [(0, 5), (16, 1)]) (by decide +kernel)

private theorem case170 : Bound [6, 9] [14, 11, 4, 13, 12, 7] :=
  splitBound 3 (by decide) case171 case172

private theorem case168 : Bound [6, 9] [11, 4, 13, 12, 7] :=
  splitBound 14 (by decide) case169 case170

private theorem case164 : Bound [6, 9] [4, 13, 12, 7] :=
  splitBound 11 (by decide) case165 case168

theorem case156 : Bound [6, 9] [13, 12, 7] :=
  splitBound 4 (by decide) case157 case164

end Erdos142Interval90.UniversalQuarters
