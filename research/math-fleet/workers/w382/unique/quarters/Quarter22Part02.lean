import QuarterUniversalBase

namespace Erdos142Interval90.UniversalQuarters

open FourTermInterval FourTermInterval.Packing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem case41 : Bound [5, 10, 13, 7, 9] [6, 11] :=
  packed (.packing [(1, 4), (3, 2), (4, 3), (7, 1), (7, 3), (5, 4), (0, 5), (18, 1)]) (by decide +kernel)

private theorem case42 : Bound [10, 13, 7, 9] [5, 6, 11] :=
  packed (.packing [(4, 3), (7, 1), (7, 3), (1, 6), (9, 4), (12, 1)]) (by decide +kernel)

private theorem case40 : Bound [10, 13, 7, 9] [6, 11] :=
  splitBound 5 (by decide) case41 case42

private theorem case44 : Bound [17, 13, 7, 9] [10, 6, 11] :=
  packed (.packing [(5, 4), (9, 4), (2, 5), (1, 6), (14, 1), (3, 5)]) (by decide +kernel)

private theorem case47 : Bound [14, 3, 13, 7, 9] [17, 10, 6, 11] :=
  packed (.packing [(3, 2), (12, 1), (3, 5), (1, 6), (0, 7)]) (by decide +kernel)

private theorem case48 : Bound [3, 13, 7, 9] [14, 17, 10, 6, 11] :=
  packed (.packing [(3, 2), (3, 5), (1, 6), (3, 6)]) (by decide +kernel)

private theorem case46 : Bound [3, 13, 7, 9] [17, 10, 6, 11] :=
  splitBound 14 (by decide) case47 case48

private theorem case50 : Bound [14, 13, 7, 9] [3, 17, 10, 6, 11] :=
  packed (.packing [(1, 4), (12, 1), (4, 5), (0, 7), (2, 6)]) (by decide +kernel)

private theorem case52 : Bound [1, 13, 7, 9] [14, 3, 17, 10, 6, 11] :=
  packed (.packing [(1, 4), (1, 6), (9, 3)]) (by decide +kernel)

private theorem case54 : Bound [12, 13, 7, 9] [1, 14, 3, 17, 10, 6, 11] :=
  packed (.packing [(9, 3), (0, 4)]) (by decide +kernel)

private theorem case55 : Bound [13, 7, 9] [12, 1, 14, 3, 17, 10, 6, 11] :=
  packed (.packing [(18, 1)]) (by decide +kernel)

private theorem case53 : Bound [13, 7, 9] [1, 14, 3, 17, 10, 6, 11] :=
  splitBound 12 (by decide) case54 case55

private theorem case51 : Bound [13, 7, 9] [14, 3, 17, 10, 6, 11] :=
  splitBound 1 (by decide) case52 case53

private theorem case49 : Bound [13, 7, 9] [3, 17, 10, 6, 11] :=
  splitBound 14 (by decide) case50 case51

private theorem case45 : Bound [13, 7, 9] [17, 10, 6, 11] :=
  splitBound 3 (by decide) case46 case49

private theorem case43 : Bound [13, 7, 9] [10, 6, 11] :=
  splitBound 17 (by decide) case44 case45

theorem case39 : Bound [13, 7, 9] [6, 11] :=
  splitBound 10 (by decide) case40 case43

end Erdos142Interval90.UniversalQuarters
