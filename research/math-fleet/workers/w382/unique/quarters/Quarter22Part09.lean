import QuarterUniversalBase

namespace Erdos142Interval90.UniversalQuarters

open FourTermInterval FourTermInterval.Packing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem case141 : Bound [4, 6, 3, 13, 9] [17, 12, 7] :=
  packed (.packing [(0, 3), (3, 1), (1, 1), (4, 2), (9, 2), (4, 5)]) (by decide +kernel)

private theorem case142 : Bound [6, 3, 13, 9] [4, 17, 12, 7] :=
  packed (.packing [(0, 3), (1, 4), (9, 2), (3, 5), (2, 4)]) (by decide +kernel)

private theorem case140 : Bound [6, 3, 13, 9] [17, 12, 7] :=
  splitBound 4 (by decide) case141 case142

private theorem case144 : Bound [15, 3, 13, 9] [6, 17, 12, 7] :=
  packed (.packing [(9, 2), (3, 6), (1, 4), (13, 1), (3, 5)]) (by decide +kernel)

private theorem case146 : Bound [2, 3, 13, 9] [15, 6, 17, 12, 7] :=
  packed (.packing [(0, 1), (2, 1), (3, 5), (10, 3)]) (by decide +kernel)

private theorem case147 : Bound [3, 13, 9] [2, 15, 6, 17, 12, 7] :=
  packed (.packing [(1, 4), (3, 5), (4, 5)]) (by decide +kernel)

private theorem case145 : Bound [3, 13, 9] [15, 6, 17, 12, 7] :=
  splitBound 2 (by decide) case146 case147

private theorem case143 : Bound [3, 13, 9] [6, 17, 12, 7] :=
  splitBound 15 (by decide) case144 case145

private theorem case139 : Bound [3, 13, 9] [17, 12, 7] :=
  splitBound 6 (by decide) case140 case143

private theorem case150 : Bound [14, 10, 13, 9] [3, 17, 12, 7] :=
  packed (.packing [(1, 4), (2, 4), (8, 1), (13, 1), (4, 5)]) (by decide +kernel)

private theorem case151 : Bound [10, 13, 9] [14, 3, 17, 12, 7] :=
  packed (.packing [(1, 4), (8, 1), (10, 3), (0, 2)]) (by decide +kernel)

private theorem case149 : Bound [10, 13, 9] [3, 17, 12, 7] :=
  splitBound 14 (by decide) case150 case151

private theorem case153 : Bound [11, 13, 9] [10, 3, 17, 12, 7] :=
  packed (.packing [(9, 2), (1, 4), (4, 5), (6, 5)]) (by decide +kernel)

private theorem case154 : Bound [13, 9] [11, 10, 3, 17, 12, 7] :=
  packed (.packing [(1, 4), (13, 1), (0, 2), (18, 1)]) (by decide +kernel)

private theorem case152 : Bound [13, 9] [10, 3, 17, 12, 7] :=
  splitBound 11 (by decide) case153 case154

private theorem case148 : Bound [13, 9] [3, 17, 12, 7] :=
  splitBound 10 (by decide) case149 case152

theorem case138 : Bound [13, 9] [17, 12, 7] :=
  splitBound 3 (by decide) case139 case148

end Erdos142Interval90.UniversalQuarters
