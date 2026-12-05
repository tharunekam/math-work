import SmallBankBranches

namespace FourTermInterval.SmallBank.Certified29

open Packing

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def part54 : Certificate :=
  (.split 4
    (.split 8
      (.conflict 4 2)
      (.split 2
        (.packing [(0, 2), (2, 4), (1, 1), (4, 6), (6, 7), (23, 1)])
        (.split 16
          (.packing [(4, 6), (3, 1), (1, 5), (16, 4), (21, 2)])
          (.packing [(3, 1), (6, 7), (21, 1), (1, 8)]))))
    (.split 14
      (.split 2
        (.conflict 2 4)
        (.packing [(6, 7), (5, 3), (0, 3), (10, 6), (23, 1)]))
      (.split 16
        (.packing [(1, 5), (10, 6), (0, 3), (6, 7), (23, 1)])
        (.split 9
          (.packing [(8, 1), (0, 3), (1, 4), (20, 1)])
          (.packing [(3, 7), (6, 7), (2, 3)])))))

theorem branch54 : Branch 29 17 [6, 10] [15, 18, 7, 19, 12] :=
  ofVerified part54 (by decide +kernel)

private def part55 : Certificate :=
  (.split 17
    (.split 24
      (.split 3
        (.conflict 3 7)
        (.split 23
          (.packing [(21, 1), (23, 1), (14, 3), (5, 6), (2, 7)])
          (.packing [(9, 4), (11, 3), (22, 2), (0, 8)])))
      (.packing [(8, 1), (14, 3), (13, 4), (4, 6), (0, 1)]))
    (.split 22
      (.packing [(4, 6), (8, 1), (20, 1), (22, 2), (0, 1)])
      (.split 8
        (.packing [(8, 1), (2, 6), (0, 8), (25, 1)])
        (.split 2
          (.packing [(0, 1), (2, 7), (24, 1)])
          (.packing [(23, 1), (1, 4)])))))

theorem branch55 : Branch 29 17 [10] [6, 15, 18, 7, 19, 12] :=
  ofVerified part55 (by decide +kernel)

private def part56 : Certificate :=
  (.split 5
    (.conflict 5 4)
    (.split 21
      (.conflict 9 4)
      (.split 11
        (.packing [(7, 2), (11, 2), (1, 8), (11, 3), (8, 5), (0, 3), (22, 2)])
        (.split 18
          (.packing [(15, 1), (3, 5), (13, 5), (1, 8), (0, 9), (18, 2)])
          (.split 25
            (.packing [(1, 8), (6, 1), (13, 1), (22, 1), (25, 1)])
            (.packing [(6, 1), (13, 1), (17, 3), (0, 1)]))))))

theorem branch56 : Branch 29 17 [17, 13, 9] [10, 19, 12] :=
  ofVerified part56 (by decide +kernel)

private def part57 : Certificate :=
  (.split 7
    (.conflict 7 2)
    (.split 15
      (.conflict 9 2)
      (.split 5
        (.split 1
          (.conflict 1 4)
          (.split 8
            (.packing [(2, 3), (5, 3), (3, 5), (6, 5), (22, 1)])
            (.packing [(2, 1), (6, 5), (13, 5), (24, 1)])))
        (.split 18
          (.packing [(3, 5), (13, 5), (4, 7), (0, 9), (14, 2)])
          (.packing [(0, 3), (11, 5), (22, 1), (2, 6)])))))

theorem branch57 : Branch 29 17 [11, 13, 9] [17, 10, 19, 12] :=
  ofVerified part57 (by decide +kernel)

private def part58 : Certificate :=
  (.split 5
    (.split 1
      (.conflict 1 4)
      (.split 3
        (.packing [(3, 2), (2, 1), (0, 3), (3, 5), (3, 6), (22, 1)])
        (.split 18
          (.packing [(8, 5), (0, 9), (4, 1), (13, 1), (18, 2)])
          (.packing [(4, 1), (13, 1), (20, 1), (24, 1)]))))
    (.split 18
      (.split 23
        (.packing [(8, 5), (13, 5), (2, 7), (0, 9), (20, 1), (23, 1)])
        (.split 27
          (.packing [(0, 9), (18, 3), (3, 5), (6, 7), (13, 1)])
          (.packing [(3, 5), (13, 1), (18, 2), (0, 2)])))
      (.packing [(6, 1), (13, 1), (0, 1), (20, 1), (24, 1)])))

theorem branch58 : Branch 29 17 [13, 9] [11, 17, 10, 19, 12] :=
  ofVerified part58 (by decide +kernel)

private def part59 : Certificate :=
  (.split 5
    (.split 7
      (.conflict 3 2)
      (.split 4
        (.packing [(2, 1), (3, 1), (3, 6), (5, 3), (1, 8), (0, 9), (20, 2)])
        (.packing [(0, 3), (3, 6), (2, 3), (1, 8), (14, 2), (22, 2)])))
    (.split 21
      (.packing [(3, 6), (0, 3), (1, 1), (20, 1), (18, 3), (11, 5), (7, 7)])
      (.split 0
        (.packing [(0, 3), (0, 1), (0, 9), (3, 4), (0, 8), (14, 3)])
        (.split 2
          (.packing [(1, 1), (2, 7), (6, 1), (24, 1), (11, 3)])
          (.packing [(6, 1), (1, 8), (14, 2), (22, 2)])))))

theorem branch59 : Branch 29 17 [3, 9] [13, 10, 19, 12] :=
  ofVerified part59 (by decide +kernel)

private def part60 : Certificate :=
  (.split 5
    (.packing [(5, 2), (2, 3), (5, 6), (1, 5), (9, 6), (4, 7), (20, 2)])
    (.split 16
      (.packing [(1, 5), (11, 5), (2, 7), (14, 1), (16, 2), (0, 8)])
      (.packing [(6, 1), (11, 3), (9, 6), (4, 7), (22, 2)])))

theorem branch60 : Branch 29 17 [11, 9] [3, 13, 10, 19, 12] :=
  ofVerified part60 (by decide +kernel)

private def part61 : Certificate :=
  (.split 27
    (.split 21
      (.split 15
        (.conflict 9 6)
        (.split 18
          (.packing [(18, 3), (0, 9), (21, 2), (6, 1), (14, 2)])
          (.split 23
            (.packing [(21, 2), (20, 1), (2, 7), (6, 1)])
            (.packing [(1, 8), (6, 1), (16, 4)]))))
      (.split 18
        (.split 0
          (.conflict 0 9)
          (.packing [(18, 2), (2, 7), (25, 1), (6, 1)]))
        (.split 25
          (.packing [(24, 1), (1, 8), (6, 1), (2, 7)])
          (.packing [(6, 1), (2, 7), (20, 2)]))))
    (.split 16
      (.split 23
        (.packing [(2, 7), (6, 1), (14, 1), (20, 1), (23, 1)])
        (.split 20
          (.packing [(14, 2), (16, 4), (6, 1), (1, 8)])
          (.packing [(6, 1), (14, 1), (22, 2)])))
      (.split 8
        (.packing [(6, 1), (2, 6), (1, 7), (23, 1)])
        (.packing [(1, 8), (4, 1), (20, 1)]))))

theorem branch61 : Branch 29 17 [9] [11, 3, 13, 10, 19, 12] :=
  ofVerified part61 (by decide +kernel)

private def part62 : Certificate :=
  (.split 17
    (.packing [(14, 3), (11, 3), (8, 6), (14, 1), (18, 2), (6, 7), (0, 7), (1, 1)])
    (.split 8
      (.split 26
        (.conflict 8 6)
        (.packing [(2, 6), (14, 2), (5, 3), (6, 7), (7, 7), (1, 7)]))
      (.split 18
        (.split 16
          (.conflict 14 2)
          (.split 22
            (.packing [(18, 2), (14, 4), (20, 1), (4, 7), (6, 7)])
            (.packing [(15, 3), (13, 5), (4, 7), (0, 1)])))
        (.packing [(13, 1), (20, 1), (0, 1), (4, 1), (24, 1)]))))

theorem branch62 : Branch 29 17 [14, 20] [9, 10, 19, 12] :=
  ofVerified part62 (by decide +kernel)

private def part63 : Certificate :=
  (.split 24
    (.packing [(18, 2), (20, 2), (20, 1), (16, 4), (1, 7), (6, 7), (2, 1)])
    (.split 23
      (.packing [(20, 1), (16, 2), (17, 3), (1, 7), (6, 7), (2, 1)])
      (.split 16
        (.split 18
          (.conflict 16 2)
          (.packing [(6, 7), (1, 7), (11, 5), (2, 1)]))
        (.split 6
          (.split 13
            (.packing [(6, 7), (2, 2), (13, 4), (1, 2)])
            (.packing [(3, 1), (1, 7), (25, 1)]))
          (.packing [(1, 7), (2, 1), (25, 1)])))))

theorem branch63 : Branch 29 17 [22, 20] [14, 9, 10, 19, 12] :=
  ofVerified part63 (by decide +kernel)

private def part64 : Certificate :=
  (.split 6
    (.split 13
      (.split 27
        (.conflict 6 7)
        (.split 4
          (.packing [(3, 1), (0, 2), (11, 2), (16, 4), (8, 5)])
          (.packing [(5, 1), (11, 2), (16, 4), (0, 1)])))
      (.split 4
        (.packing [(3, 1), (0, 2), (17, 3), (16, 4), (4, 7)])
        (.packing [(5, 1), (17, 3), (16, 4), (0, 1)])))
    (.split 23
      (.packing [(17, 3), (21, 2), (16, 4), (8, 5), (0, 1)])
      (.split 24
        (.packing [(16, 4), (24, 1), (15, 3), (0, 1)])
        (.packing [(0, 1), (15, 1), (25, 1)]))))

theorem branch64 : Branch 29 17 [20] [22, 14, 9, 10, 19, 12] :=
  ofVerified part64 (by decide +kernel)

private def part65 : Certificate :=
  (.split 8
    (.split 5
      (.packing [(2, 3), (5, 3), (5, 1), (5, 6), (3, 5), (11, 5), (1, 7)])
      (.packing [(8, 3), (1, 7), (0, 8), (3, 5), (2, 2), (21, 2)]))
    (.split 16
      (.split 21
        (.packing [(6, 5), (11, 5), (13, 1), (21, 1), (4, 7), (0, 1)])
        (.packing [(1, 5), (13, 1), (5, 6), (4, 7), (22, 2)]))
      (.split 25
        (.packing [(4, 7), (22, 1), (25, 1), (11, 2), (0, 1)])
        (.packing [(11, 2), (0, 1), (4, 1), (21, 1)]))))

theorem branch65 : Branch 29 17 [11] [20, 9, 10, 19, 12] :=
  ofVerified part65 (by decide +kernel)

end FourTermInterval.SmallBank.Certified29
