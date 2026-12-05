import SmallBankBranches

namespace FourTermInterval.SmallBank.Certified29

open Packing

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def part16 : Certificate :=
  (.split 7
    (.split 9
      (.conflict 7 1)
      (.split 4
        (.packing [(1, 3), (4, 3), (0, 4), (2, 5), (4, 8), (5, 7)])
        (.split 17
          (.packing [(2, 5), (7, 5), (3, 7), (13, 2), (17, 3)])
          (.split 19
            (.packing [(1, 6), (5, 7), (19, 1), (15, 4)])
            (.packing [(1, 2), (10, 5), (21, 1)])))))
    (.split 4
      (.split 0
        (.conflict 0 4)
        (.split 20
          (.packing [(4, 8), (5, 5), (1, 1), (19, 1), (17, 3)])
          (.split 17
            (.packing [(12, 5), (3, 7), (13, 2), (1, 8)])
            (.packing [(1, 1), (5, 7), (21, 1)]))))
      (.split 15
        (.packing [(0, 5), (10, 5), (1, 7), (13, 2), (3, 6)])
        (.split 17
          (.packing [(12, 5), (3, 7), (17, 2), (5, 4)])
          (.packing [(5, 7), (0, 1), (20, 1)])))))

theorem branch16 : Branch 29 17 [8, 10, 12] [16, 11, 6, 14, 18] :=
  ofVerified part16 (by decide +kernel)

private def part17 : Certificate :=
  (.split 13
    (.conflict 10 1)
    (.split 9
      (.conflict 9 1)
      (.split 16
        (.split 14
          (.conflict 10 2)
          (.packing [(10, 6), (12, 4), (1, 5), (11, 5), (3, 8), (0, 5), (2, 5)]))
        (.split 17
          (.split 7
            (.packing [(2, 5), (7, 5), (1, 3), (11, 3), (3, 4), (5, 6), (24, 1)])
            (.packing [(11, 3), (12, 5), (5, 6), (3, 7), (15, 2), (0, 2)]))
          (.split 15
            (.packing [(3, 4), (11, 4), (0, 5), (10, 5), (2, 4), (22, 2)])
            (.split 19
              (.packing [(5, 7), (3, 8), (1, 9), (19, 1), (2, 4)])
              (.packing [(1, 3), (2, 4), (20, 1), (24, 1)])))))))

theorem branch17 : Branch 29 17 [11, 10, 12] [8, 18] :=
  ofVerified part17 (by decide +kernel)

private def part18 : Certificate :=
  (.split 14
    (.conflict 10 2)
    (.split 22
      (.packing [(4, 6), (10, 6), (7, 3), (16, 3), (12, 4), (12, 5), (3, 3), (0, 5)])
      (.split 13
        (.split 7
          (.conflict 7 3)
          (.split 19
            (.conflict 10 3)
            (.split 20
              (.packing [(12, 4), (5, 5), (6, 7), (4, 8), (17, 3)])
              (.split 9
                (.packing [(3, 3), (1, 4), (9, 4), (2, 7)])
                (.packing [(13, 4), (0, 5), (1, 1)])))))
        (.packing [(12, 4), (1, 3), (3, 3), (0, 5), (25, 1), (17, 2)]))))

theorem branch18 : Branch 29 17 [16, 10, 12] [11, 8, 18] :=
  ofVerified part18 (by decide +kernel)

private def part19 : Certificate :=
  (.split 15
    (.split 5
      (.packing [(0, 5), (5, 5), (12, 1), (6, 3), (5, 7), (2, 1), (7, 5), (21, 2)])
      (.split 9
        (.packing [(6, 3), (12, 1), (10, 5), (3, 6), (1, 3), (15, 4), (22, 2)])
        (.split 13
          (.packing [(12, 1), (13, 2), (4, 3), (10, 5), (0, 1), (21, 1)])
          (.packing [(10, 5), (15, 2), (1, 3), (2, 4), (22, 2)]))))
    (.split 7
      (.split 17
        (.packing [(2, 5), (7, 5), (1, 3), (3, 7), (17, 2), (5, 4), (25, 1)])
        (.split 4
          (.packing [(1, 3), (4, 3), (4, 1), (4, 8), (4, 5), (21, 1)])
          (.split 19
            (.packing [(5, 7), (1, 9), (7, 6), (19, 1), (3, 3)])
            (.packing [(1, 2), (2, 4), (20, 1), (24, 1)]))))
      (.split 17
        (.packing [(12, 5), (3, 7), (17, 2), (2, 4), (5, 4), (4, 8)])
        (.split 19
          (.split 28
            (.packing [(1, 9), (19, 3), (5, 7), (4, 8), (3, 3)])
            (.packing [(5, 7), (9, 5), (19, 2), (0, 1)]))
          (.packing [(2, 4), (4, 8), (22, 1), (1, 4)])))))

theorem branch19 : Branch 29 17 [10, 12] [16, 11, 8, 18] :=
  ofVerified part19 (by decide +kernel)

private def part20 : Certificate :=
  (.split 22
    (.conflict 7 5)
    (.split 2
      (.conflict 2 5)
      (.split 13
        (.split 9
          (.split 11
            (.conflict 7 2)
            (.split 5
              (.conflict 5 4)
              (.split 21
                (.conflict 9 4)
                (.split 15
                  (.packing [(12, 1), (13, 2), (6, 3), (1, 8), (17, 3)])
                  (.packing [(6, 1), (1, 6), (14, 3), (24, 1)])))))
          (.split 15
            (.packing [(12, 1), (11, 2), (13, 2), (13, 4), (4, 1), (17, 3), (0, 8)])
            (.packing [(11, 1), (13, 4), (1, 6), (4, 1), (17, 3), (0, 8)])))
        (.split 5
          (.split 11
            (.packing [(5, 2), (5, 6), (4, 1), (1, 2), (5, 3), (7, 4), (12, 4)])
            (.split 6
              (.packing [(4, 1), (5, 1), (1, 2), (6, 3), (5, 7), (14, 3)])
              (.packing [(1, 2), (5, 7), (14, 1), (0, 4), (21, 2)])))
          (.split 14
            (.packing [(14, 1), (8, 3), (14, 3), (0, 7), (3, 3), (24, 1)])
            (.packing [(12, 4), (3, 3), (15, 2), (0, 4), (25, 1)]))))))

theorem branch20 : Branch 29 17 [7, 17, 12] [10, 18] :=
  ofVerified part20 (by decide +kernel)

private def part21 : Certificate :=
  (.split 14
    (.conflict 12 1)
    (.split 19
      (.conflict 13 2)
      (.split 11
        (.conflict 11 2)
        (.packing [(5, 4), (12, 5), (13, 4), (4, 4), (17, 3), (0, 1)]))))

theorem branch21 : Branch 29 17 [15, 13, 17, 12] [7, 10, 18] :=
  ofVerified part21 (by decide +kernel)

private def part22 : Certificate :=
  (.split 9
    (.packing [(5, 4), (9, 4), (11, 1), (3, 3), (12, 5), (1, 8), (17, 3), (0, 4)])
    (.split 11
      (.split 14
        (.conflict 11 1)
        (.split 21
          (.packing [(13, 4), (17, 2), (6, 5), (12, 5), (2, 3), (4, 8)])
          (.split 5
            (.packing [(5, 6), (2, 3), (12, 5), (5, 7), (3, 1)])
            (.packing [(12, 5), (17, 3), (0, 4), (1, 5)]))))
      (.split 20
        (.packing [(14, 3), (8, 4), (13, 4), (12, 5), (4, 8), (5, 7)])
        (.split 22
          (.packing [(12, 5), (13, 3), (13, 4), (22, 2), (0, 4)])
          (.split 21
            (.split 25
              (.conflict 13 4)
              (.split 19
                (.packing [(17, 2), (5, 7), (0, 4)])
                (.split 4
                  (.packing [(0, 4), (1, 1)])
                  (.packing [(0, 1)]))))
            (.packing [(5, 7), (4, 4), (0, 1)]))))))

theorem branch22 : Branch 29 17 [13, 17, 12] [15, 7, 10, 18] :=
  ofVerified part22 (by decide +kernel)

private def part23 : Certificate :=
  (.split 20
    (.split 23
      (.packing [(14, 3), (17, 3), (20, 1), (8, 4), (5, 6), (4, 8), (3, 3), (15, 4)])
      (.split 16
        (.packing [(8, 4), (12, 4), (14, 1), (12, 5), (4, 8), (3, 3), (11, 5)])
        (.packing [(11, 3), (4, 8), (12, 5), (6, 3), (5, 7), (0, 1)])))
    (.split 22
      (.split 27
        (.conflict 12 5)
        (.split 19
          (.split 25
            (.packing [(16, 3), (19, 3), (22, 1), (15, 2), (5, 7), (1, 8)])
            (.split 21
              (.packing [(15, 2), (17, 2), (5, 7), (3, 3), (8, 3)])
              (.packing [(5, 7), (14, 1), (3, 3), (0, 4)])))
          (.split 8
            (.packing [(8, 3), (0, 4), (1, 7), (21, 1), (3, 3)])
            (.packing [(5, 6), (6, 3), (22, 2), (1, 1)]))))
      (.split 19
        (.split 21
          (.split 23
            (.conflict 17 2)
            (.packing [(15, 2), (5, 7), (3, 8), (9, 5), (0, 4)]))
          (.split 5
            (.packing [(5, 7), (5, 6), (2, 1), (14, 1), (1, 8)])
            (.packing [(14, 1), (3, 3), (0, 4), (23, 1)])))
        (.packing [(14, 1), (3, 3), (0, 4), (5, 6), (24, 1)]))))

theorem branch23 : Branch 29 17 [17, 12] [13, 7, 10, 18] :=
  ofVerified part23 (by decide +kernel)

end FourTermInterval.SmallBank.Certified29
