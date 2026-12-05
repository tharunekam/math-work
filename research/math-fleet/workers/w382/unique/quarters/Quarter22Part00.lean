import QuarterUniversalBase

namespace Erdos142Interval90.UniversalQuarters

open FourTermInterval FourTermInterval.Packing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem case5 : Bound [12, 6, 11, 7, 9] [] :=
  packed (.packing [(3, 3), (5, 2), (6, 1), (9, 1), (7, 2), (6, 3), (1, 5), (2, 5), (0, 6), (4, 5)]) (by decide +kernel)

private theorem case7 : Bound [14, 6, 11, 7, 9] [12] :=
  packed (.packing [(5, 2), (6, 1), (7, 2), (0, 3), (2, 4), (1, 5), (4, 5), (11, 3)]) (by decide +kernel)

private theorem case9 : Bound [3, 6, 11, 7, 9] [14, 12] :=
  packed (.packing [(0, 3), (5, 2), (6, 1), (7, 2), (3, 4), (1, 5), (17, 1)]) (by decide +kernel)

private theorem case10 : Bound [6, 11, 7, 9] [3, 14, 12] :=
  packed (.packing [(5, 2), (6, 1), (7, 2), (1, 5), (7, 4), (0, 2)]) (by decide +kernel)

private theorem case8 : Bound [6, 11, 7, 9] [14, 12] :=
  splitBound 3 (by decide) case9 case10

private theorem case6 : Bound [6, 11, 7, 9] [12] :=
  splitBound 14 (by decide) case7 case8

private theorem case4 : Bound [6, 11, 7, 9] [] :=
  splitBound 12 (by decide) case5 case6

private theorem case13 : Bound [15, 12, 11, 7, 9] [6] :=
  packed (.packing [(3, 4), (5, 2), (9, 1), (7, 2), (9, 3), (7, 4), (2, 5), (0, 4)]) (by decide +kernel)

private theorem case15 : Bound [14, 12, 11, 7, 9] [15, 6] :=
  packed (.packing [(5, 2), (9, 1), (11, 1), (2, 5), (12, 2), (4, 5), (0, 7)]) (by decide +kernel)

private theorem case16 : Bound [12, 11, 7, 9] [14, 15, 6] :=
  packed (.packing [(5, 2), (9, 1), (7, 2), (2, 5), (0, 4), (18, 1)]) (by decide +kernel)

private theorem case14 : Bound [12, 11, 7, 9] [15, 6] :=
  splitBound 14 (by decide) case15 case16

private theorem case12 : Bound [12, 11, 7, 9] [6] :=
  splitBound 15 (by decide) case13 case14

private theorem case18 : Bound [14, 11, 7, 9] [12, 6] :=
  packed (.packing [(5, 2), (7, 2), (7, 1), (3, 4), (4, 5), (11, 3), (0, 7)]) (by decide +kernel)

private theorem case20 : Bound [15, 11, 7, 9] [14, 12, 6] :=
  packed (.packing [(3, 4), (5, 2), (7, 2), (7, 4), (7, 1), (15, 1)]) (by decide +kernel)

private theorem case21 : Bound [11, 7, 9] [15, 14, 12, 6] :=
  packed (.packing [(5, 2), (7, 2), (7, 1), (0, 1), (16, 1)]) (by decide +kernel)

private theorem case19 : Bound [11, 7, 9] [14, 12, 6] :=
  splitBound 15 (by decide) case20 case21

private theorem case17 : Bound [11, 7, 9] [12, 6] :=
  splitBound 14 (by decide) case18 case19

private theorem case11 : Bound [11, 7, 9] [6] :=
  splitBound 12 (by decide) case12 case17

theorem case3 : Bound [11, 7, 9] [] :=
  splitBound 6 (by decide) case4 case11

end Erdos142Interval90.UniversalQuarters
