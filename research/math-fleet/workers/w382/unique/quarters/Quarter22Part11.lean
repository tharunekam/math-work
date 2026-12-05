import QuarterUniversalBase

namespace Erdos142Interval90.UniversalQuarters

open FourTermInterval FourTermInterval.Packing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem case176 : Bound [11, 17, 14, 9] [6, 13, 12, 7] :=
  packed (.packing [(8, 3), (11, 3), (14, 1), (4, 5), (0, 1)]) (by decide +kernel)

private theorem case178 : Bound [15, 17, 14, 9] [11, 6, 13, 12, 7] :=
  packed (.packing [(14, 1), (4, 5), (3, 6), (0, 5), (2, 6)]) (by decide +kernel)

private theorem case180 : Bound [19, 17, 14, 9] [15, 11, 6, 13, 12, 7] :=
  packed (.packing [(4, 5), (16, 1), (2, 6)]) (by decide +kernel)

private theorem case182 : Bound [2, 17, 14, 9] [19, 15, 11, 6, 13, 12, 7] :=
  packed (.packing [(2, 6), (0, 1)]) (by decide +kernel)

private theorem case183 : Bound [17, 14, 9] [2, 19, 15, 11, 6, 13, 12, 7] :=
  packed (.packing [(14, 2)]) (by decide +kernel)

private theorem case181 : Bound [17, 14, 9] [19, 15, 11, 6, 13, 12, 7] :=
  splitBound 2 (by decide) case182 case183

private theorem case179 : Bound [17, 14, 9] [15, 11, 6, 13, 12, 7] :=
  splitBound 19 (by decide) case180 case181

private theorem case177 : Bound [17, 14, 9] [11, 6, 13, 12, 7] :=
  splitBound 15 (by decide) case178 case179

private theorem case175 : Bound [17, 14, 9] [6, 13, 12, 7] :=
  splitBound 11 (by decide) case176 case177

private theorem case184 : Bound [14, 9] [17, 6, 13, 12, 7] :=
  packed (.packing [(4, 5), (5, 3), (14, 2), (3, 6)]) (by decide +kernel)

private theorem case174 : Bound [14, 9] [6, 13, 12, 7] :=
  splitBound 17 (by decide) case175 case184

private theorem case187 : Bound [3, 15, 9] [14, 6, 13, 12, 7] :=
  packed (.packing [(3, 6), (0, 1), (8, 1), (15, 1)]) (by decide +kernel)

private theorem case189 : Bound [10, 15, 9] [3, 14, 6, 13, 12, 7] :=
  packed (.packing [(0, 5), (8, 1), (15, 1)]) (by decide +kernel)

private theorem case190 : Bound [15, 9] [10, 3, 14, 6, 13, 12, 7] :=
  packed (.packing [(15, 1), (2, 3)]) (by decide +kernel)

private theorem case188 : Bound [15, 9] [3, 14, 6, 13, 12, 7] :=
  splitBound 10 (by decide) case189 case190

private theorem case186 : Bound [15, 9] [14, 6, 13, 12, 7] :=
  splitBound 3 (by decide) case187 case188

private theorem case191 : Bound [9] [15, 14, 6, 13, 12, 7] :=
  packed (.packing [(8, 1), (0, 1), (16, 1)]) (by decide +kernel)

private theorem case185 : Bound [9] [14, 6, 13, 12, 7] :=
  splitBound 15 (by decide) case186 case191

theorem case173 : Bound [9] [6, 13, 12, 7] :=
  splitBound 14 (by decide) case174 case185

end Erdos142Interval90.UniversalQuarters
