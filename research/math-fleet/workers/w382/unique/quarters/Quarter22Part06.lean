import QuarterUniversalBase

namespace Erdos142Interval90.UniversalQuarters

open FourTermInterval FourTermInterval.Packing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem case105 : Bound [10, 14, 6, 12, 9] [8, 15, 7] :=
  packed (.packing [(2, 4), (3, 3), (9, 1), (10, 2), (6, 4), (4, 5), (1, 4)]) (by decide +kernel)

private theorem case107 : Bound [18, 14, 6, 12, 9] [10, 8, 15, 7] :=
  packed (.packing [(0, 6), (3, 3), (12, 2), (11, 1), (4, 5)]) (by decide +kernel)

private theorem case109 : Bound [11, 14, 6, 12, 9] [18, 10, 8, 15, 7] :=
  packed (.packing [(3, 3), (11, 1), (1, 5), (4, 5), (11, 3)]) (by decide +kernel)

private theorem case110 : Bound [14, 6, 12, 9] [11, 18, 10, 8, 15, 7] :=
  packed (.packing [(3, 3), (4, 5), (1, 4)]) (by decide +kernel)

private theorem case108 : Bound [14, 6, 12, 9] [18, 10, 8, 15, 7] :=
  splitBound 11 (by decide) case109 case110

private theorem case106 : Bound [14, 6, 12, 9] [10, 8, 15, 7] :=
  splitBound 18 (by decide) case107 case108

private theorem case104 : Bound [14, 6, 12, 9] [8, 15, 7] :=
  splitBound 10 (by decide) case105 case106

private theorem case112 : Bound [11, 6, 12, 9] [14, 8, 15, 7] :=
  packed (.packing [(3, 3), (9, 1), (1, 5), (0, 6), (5, 4)]) (by decide +kernel)

private theorem case114 : Bound [13, 6, 12, 9] [11, 14, 8, 15, 7] :=
  packed (.packing [(3, 3), (1, 4), (0, 6), (9, 4), (10, 3)]) (by decide +kernel)

private theorem case116 : Bound [18, 6, 12, 9] [13, 11, 14, 8, 15, 7] :=
  packed (.packing [(0, 6), (3, 3), (16, 1)]) (by decide +kernel)

private theorem case117 : Bound [6, 12, 9] [18, 13, 11, 14, 8, 15, 7] :=
  packed (.packing [(3, 3), (0, 2)]) (by decide +kernel)

private theorem case115 : Bound [6, 12, 9] [13, 11, 14, 8, 15, 7] :=
  splitBound 18 (by decide) case116 case117

private theorem case113 : Bound [6, 12, 9] [11, 14, 8, 15, 7] :=
  splitBound 13 (by decide) case114 case115

private theorem case111 : Bound [6, 12, 9] [14, 8, 15, 7] :=
  splitBound 11 (by decide) case112 case113

theorem case103 : Bound [6, 12, 9] [8, 15, 7] :=
  splitBound 14 (by decide) case104 case111

end Erdos142Interval90.UniversalQuarters
