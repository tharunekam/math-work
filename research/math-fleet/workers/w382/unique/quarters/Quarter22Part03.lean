import QuarterUniversalBase

namespace Erdos142Interval90.UniversalQuarters

open FourTermInterval FourTermInterval.Packing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem case58 : Bound [14, 12, 7, 9] [13, 6, 11] :=
  packed (.packing [(3, 2), (7, 1), (2, 5), (9, 3), (4, 5), (0, 7)]) (by decide +kernel)

private theorem case61 : Bound [3, 15, 12, 7, 9] [14, 13, 6, 11] :=
  packed (.packing [(3, 2), (9, 3), (3, 6), (7, 1), (2, 5)]) (by decide +kernel)

private theorem case63 : Bound [8, 15, 12, 7, 9] [3, 14, 13, 6, 11] :=
  packed (.packing [(7, 1), (9, 3), (0, 4), (2, 5), (8, 4)]) (by decide +kernel)

private theorem case64 : Bound [15, 12, 7, 9] [8, 3, 14, 13, 6, 11] :=
  packed (.packing [(9, 3), (2, 5), (1, 3)]) (by decide +kernel)

private theorem case62 : Bound [15, 12, 7, 9] [3, 14, 13, 6, 11] :=
  splitBound 8 (by decide) case63 case64

private theorem case60 : Bound [15, 12, 7, 9] [14, 13, 6, 11] :=
  splitBound 3 (by decide) case61 case62

private theorem case65 : Bound [12, 7, 9] [15, 14, 13, 6, 11] :=
  packed (.packing [(3, 2), (7, 1), (2, 5), (18, 1)]) (by decide +kernel)

private theorem case59 : Bound [12, 7, 9] [14, 13, 6, 11] :=
  splitBound 15 (by decide) case60 case65

private theorem case57 : Bound [12, 7, 9] [13, 6, 11] :=
  splitBound 14 (by decide) case58 case59

private theorem case67 : Bound [3, 7, 9] [12, 13, 6, 11] :=
  packed (.packing [(3, 2), (7, 1), (3, 6), (0, 1), (4, 5)]) (by decide +kernel)

private theorem case69 : Bound [10, 7, 9] [3, 12, 13, 6, 11] :=
  packed (.packing [(7, 1), (1, 3), (0, 5), (16, 1)]) (by decide +kernel)

private theorem case71 : Bound [14, 7, 9] [10, 3, 12, 13, 6, 11] :=
  packed (.packing [(4, 5), (0, 7), (14, 1), (2, 6)]) (by decide +kernel)

private theorem case74 : Bound [18, 17, 7, 9] [14, 10, 3, 12, 13, 6, 11] :=
  packed (.packing [(15, 1), (17, 1)]) (by decide +kernel)

private theorem case75 : Bound [17, 7, 9] [18, 14, 10, 3, 12, 13, 6, 11] :=
  packed (.packing [(15, 2)]) (by decide +kernel)

private theorem case73 : Bound [17, 7, 9] [14, 10, 3, 12, 13, 6, 11] :=
  splitBound 18 (by decide) case74 case75

private theorem case76 : Bound [7, 9] [17, 14, 10, 3, 12, 13, 6, 11] :=
  packed (.packing [(18, 1)]) (by decide +kernel)

private theorem case72 : Bound [7, 9] [14, 10, 3, 12, 13, 6, 11] :=
  splitBound 17 (by decide) case73 case76

private theorem case70 : Bound [7, 9] [10, 3, 12, 13, 6, 11] :=
  splitBound 14 (by decide) case71 case72

private theorem case68 : Bound [7, 9] [3, 12, 13, 6, 11] :=
  splitBound 10 (by decide) case69 case70

private theorem case66 : Bound [7, 9] [12, 13, 6, 11] :=
  splitBound 3 (by decide) case67 case68

theorem case56 : Bound [7, 9] [13, 6, 11] :=
  splitBound 12 (by decide) case57 case66

end Erdos142Interval90.UniversalQuarters
