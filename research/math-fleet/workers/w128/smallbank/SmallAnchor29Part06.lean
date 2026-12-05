import SmallBankBranches

namespace FourTermInterval.SmallBank.Certified29

open Packing

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def part66 : Certificate :=
  (.split 24
    (.split 21
      (.packing [(21, 1), (18, 3), (7, 7), (0, 8), (13, 4), (2, 1)])
      (.split 26
        (.split 25
          (.packing [(23, 1), (24, 1), (22, 2), (0, 8), (1, 1)])
          (.split 22
            (.packing [(22, 2), (14, 4), (1, 7), (2, 1)])
            (.packing [(0, 8), (1, 1), (13, 5)])))
        (.split 8
          (.packing [(0, 8), (5, 1), (22, 1), (3, 5)])
          (.packing [(22, 1), (0, 1), (4, 1)]))))
    (.split 3
      (.packing [(0, 1), (3, 1), (3, 5), (14, 1), (25, 1)])
      (.split 14
        (.packing [(13, 1), (14, 4), (0, 7), (2, 2)])
        (.packing [(4, 1), (15, 1), (25, 1)]))))

theorem branch66 : Branch 29 17 [] [11, 20, 9, 10, 19, 12] :=
  ofVerified part66 (by decide +kernel)

end FourTermInterval.SmallBank.Certified29
