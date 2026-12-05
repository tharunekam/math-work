import QuarterUniversalBase

namespace Erdos142Interval90.UniversalQuarters

open FourTermInterval FourTermInterval.Packing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem case24 : Bound [3, 6, 7, 9] [11] :=
  packed (.packing [(0, 3), (3, 2), (6, 1), (3, 3), (3, 6), (1, 1), (7, 3), (17, 1)]) (by decide +kernel)

private theorem case27 : Bound [10, 13, 6, 7, 9] [3, 11] :=
  packed (.packing [(4, 3), (7, 1), (7, 3), (1, 4), (2, 4), (6, 3), (9, 4)]) (by decide +kernel)

private theorem case28 : Bound [13, 6, 7, 9] [10, 3, 11] :=
  packed (.packing [(6, 1), (1, 4), (6, 3), (9, 4), (0, 2), (14, 2)]) (by decide +kernel)

private theorem case26 : Bound [13, 6, 7, 9] [3, 11] :=
  splitBound 10 (by decide) case27 case28

private theorem case30 : Bound [18, 6, 7, 9] [13, 3, 11] :=
  packed (.packing [(6, 1), (4, 1), (0, 6), (6, 4), (15, 1), (18, 1)]) (by decide +kernel)

private theorem case32 : Bound [4, 6, 7, 9] [18, 13, 3, 11] :=
  packed (.packing [(4, 1), (6, 1), (0, 2), (1, 3), (6, 3), (4, 5)]) (by decide +kernel)

private theorem case34 : Bound [15, 6, 7, 9] [4, 18, 13, 3, 11] :=
  packed (.packing [(6, 1), (6, 3), (0, 5), (14, 1)]) (by decide +kernel)

private theorem case36 : Bound [14, 6, 7, 9] [15, 4, 18, 13, 3, 11] :=
  packed (.packing [(6, 1), (2, 4), (0, 7)]) (by decide +kernel)

private theorem case37 : Bound [6, 7, 9] [14, 15, 4, 18, 13, 3, 11] :=
  packed (.packing [(6, 1), (2, 5)]) (by decide +kernel)

private theorem case35 : Bound [6, 7, 9] [15, 4, 18, 13, 3, 11] :=
  splitBound 14 (by decide) case36 case37

private theorem case33 : Bound [6, 7, 9] [4, 18, 13, 3, 11] :=
  splitBound 15 (by decide) case34 case35

private theorem case31 : Bound [6, 7, 9] [18, 13, 3, 11] :=
  splitBound 4 (by decide) case32 case33

private theorem case29 : Bound [6, 7, 9] [13, 3, 11] :=
  splitBound 18 (by decide) case30 case31

private theorem case25 : Bound [6, 7, 9] [3, 11] :=
  splitBound 13 (by decide) case26 case29

theorem case23 : Bound [6, 7, 9] [11] :=
  splitBound 3 (by decide) case24 case25

end Erdos142Interval90.UniversalQuarters
