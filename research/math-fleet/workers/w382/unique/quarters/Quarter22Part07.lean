import QuarterUniversalBase

namespace Erdos142Interval90.UniversalQuarters

open FourTermInterval FourTermInterval.Packing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem case120 : Bound [14, 13, 12, 9] [6, 8, 15, 7] :=
  packed (.packing [(11, 1), (1, 4), (10, 2), (4, 5), (9, 4)]) (by decide +kernel)

private theorem case122 : Bound [17, 13, 12, 9] [14, 6, 8, 15, 7] :=
  packed (.packing [(5, 4), (9, 4), (10, 1), (16, 1), (0, 1)]) (by decide +kernel)

private theorem case123 : Bound [13, 12, 9] [17, 14, 6, 8, 15, 7] :=
  packed (.packing [(1, 4), (10, 1), (18, 1)]) (by decide +kernel)

private theorem case121 : Bound [13, 12, 9] [14, 6, 8, 15, 7] :=
  splitBound 17 (by decide) case122 case123

private theorem case119 : Bound [13, 12, 9] [6, 8, 15, 7] :=
  splitBound 14 (by decide) case120 case121

private theorem case125 : Bound [14, 12, 9] [13, 6, 8, 15, 7] :=
  packed (.packing [(9, 1), (12, 2), (4, 5), (0, 1)]) (by decide +kernel)

private theorem case126 : Bound [12, 9] [14, 13, 6, 8, 15, 7] :=
  packed (.packing [(9, 1), (0, 1), (16, 1)]) (by decide +kernel)

private theorem case124 : Bound [12, 9] [13, 6, 8, 15, 7] :=
  splitBound 14 (by decide) case125 case126

theorem case118 : Bound [12, 9] [6, 8, 15, 7] :=
  splitBound 13 (by decide) case119 case124

end Erdos142Interval90.UniversalQuarters
