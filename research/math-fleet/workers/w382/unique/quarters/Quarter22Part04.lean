import QuarterUniversalBase

namespace Erdos142Interval90.UniversalQuarters

open FourTermInterval FourTermInterval.Packing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem case80 : Bound [13, 15, 12, 9] [7] :=
  packed (.packing [(6, 3), (9, 2), (12, 1), (9, 3), (1, 4), (13, 2), (3, 6), (0, 4)]) (by decide +kernel)

private theorem case83 : Bound [14, 8, 15, 12, 9] [13, 7] :=
  packed (.packing [(6, 3), (8, 2), (9, 3), (0, 4), (5, 3), (14, 1), (2, 6), (3, 6)]) (by decide +kernel)

private theorem case84 : Bound [8, 15, 12, 9] [14, 13, 7] :=
  packed (.packing [(6, 3), (9, 3), (0, 4), (8, 1), (8, 4), (3, 6)]) (by decide +kernel)

private theorem case82 : Bound [8, 15, 12, 9] [13, 7] :=
  splitBound 14 (by decide) case83 case84

private theorem case86 : Bound [10, 15, 12, 9] [8, 13, 7] :=
  packed (.packing [(6, 3), (9, 1), (9, 3), (0, 5), (10, 2), (3, 6)]) (by decide +kernel)

private theorem case88 : Bound [3, 15, 12, 9] [10, 8, 13, 7] :=
  packed (.packing [(3, 3), (9, 3), (3, 6), (0, 1), (14, 1)]) (by decide +kernel)

private theorem case90 : Bound [14, 15, 12, 9] [3, 10, 8, 13, 7] :=
  packed (.packing [(6, 3), (9, 3), (14, 1), (4, 5)]) (by decide +kernel)

private theorem case91 : Bound [15, 12, 9] [14, 3, 10, 8, 13, 7] :=
  packed (.packing [(6, 3), (9, 3), (15, 2)]) (by decide +kernel)

private theorem case89 : Bound [15, 12, 9] [3, 10, 8, 13, 7] :=
  splitBound 14 (by decide) case90 case91

private theorem case87 : Bound [15, 12, 9] [10, 8, 13, 7] :=
  splitBound 3 (by decide) case88 case89

private theorem case85 : Bound [15, 12, 9] [8, 13, 7] :=
  splitBound 10 (by decide) case86 case87

private theorem case81 : Bound [15, 12, 9] [13, 7] :=
  splitBound 8 (by decide) case82 case85

theorem case79 : Bound [15, 12, 9] [7] :=
  splitBound 13 (by decide) case80 case81

end Erdos142Interval90.UniversalQuarters
