import SmallBankBranches

namespace FourTermInterval.SmallBank.Certified26

open Packing

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def part34 : Certificate :=
  (.split 19
    (.conflict 15 2)
    (.split 18
      (.split 12
        (.conflict 12 3)
        (.split 24
          (.conflict 15 3)
          (.split 3
            (.packing [(3, 6), (3, 4), (0, 1), (3, 1), (20, 1)])
            (.packing [(20, 1), (8, 3), (1, 8), (4, 1)]))))
      (.split 9
        (.packing [(3, 6), (6, 3), (1, 8), (21, 1), (5, 2), (2, 6)])
        (.split 7
          (.packing [(3, 4), (2, 5), (0, 7), (4, 1), (20, 1)])
          (.split 23
            (.split 22
              (.packing [(20, 1), (21, 1), (5, 6), (1, 7)])
              (.packing [(14, 3), (5, 6), (0, 1)]))
            (.packing [(11, 3), (1, 7), (3, 1)]))))))

theorem branch34 : Branch 26 15 [21, 15, 17] [16, 13, 10] :=
  ofVerified part34 (by decide +kernel)

private def part35 : Certificate :=
  (.split 11
    (.split 7
      (.split 19
        (.conflict 7 4)
        (.split 3
          (.conflict 3 4)
          (.packing [(5, 6), (2, 5), (8, 3), (1, 8), (18, 2)])))
      (.split 14
        (.packing [(8, 3), (11, 3), (11, 4), (6, 3), (4, 7), (0, 1)])
        (.split 23
          (.packing [(11, 4), (5, 6), (22, 1), (6, 3), (0, 1)])
          (.split 18
            (.packing [(17, 1), (9, 3), (4, 7), (2, 3)])
            (.split 8
              (.packing [(2, 3), (1, 7), (6, 3)])
              (.packing [(6, 3), (0, 1)]))))))
    (.split 12
      (.split 9
        (.packing [(6, 3), (9, 3), (2, 5), (1, 8), (14, 3), (0, 4)])
        (.split 7
          (.packing [(7, 5), (2, 5), (17, 1), (0, 4), (1, 2)])
          (.split 18
            (.packing [(17, 1), (0, 6), (1, 7), (2, 1)])
            (.packing [(1, 7), (14, 3), (2, 1)]))))
      (.split 1
        (.packing [(1, 7), (1, 8), (0, 1), (17, 1), (4, 1)])
        (.packing [(17, 1), (2, 1), (6, 1), (22, 1)]))))

theorem branch35 : Branch 26 15 [15, 17] [21, 16, 13, 10] :=
  ofVerified part35 (by decide +kernel)

private def part36 : Certificate :=
  (.conflict 5 4)

theorem branch36 : Branch 26 15 [5, 13, 9, 17] [15, 10] :=
  ofVerified part36 (by decide +kernel)

private def part37 : Certificate :=
  (.split 21
    (.conflict 9 4)
    (.split 7
      (.split 11
        (.conflict 7 2)
        (.split 19
          (.packing [(1, 6), (7, 6), (6, 1), (16, 1), (2, 5), (4, 5)])
          (.split 12
            (.packing [(2, 5), (7, 5), (6, 1), (1, 8), (12, 2)])
            (.packing [(6, 1), (1, 8), (2, 7), (18, 2)]))))
      (.split 14
        (.split 11
          (.packing [(11, 1), (8, 3), (11, 3), (4, 5), (1, 8), (0, 3)])
          (.packing [(14, 3), (4, 5), (1, 8), (12, 2), (0, 3)]))
        (.split 18
          (.packing [(16, 1), (3, 5), (1, 8), (18, 2), (0, 6)])
          (.split 1
            (.split 25
              (.conflict 1 8)
              (.split 16
                (.packing [(13, 3), (1, 5), (2, 7)])
                (.split 3
                  (.packing [(0, 1), (3, 3)])
                  (.packing [(0, 2)]))))
            (.split 16
              (.packing [(13, 3), (2, 7), (0, 3)])
              (.packing [(0, 3), (22, 1)])))))))

theorem branch37 : Branch 26 15 [13, 9, 17] [5, 15, 10] :=
  ofVerified part37 (by decide +kernel)

private def part38 : Certificate :=
  (.split 20
    (.packing [(14, 3), (11, 3), (2, 6), (1, 8), (14, 2), (9, 5), (3, 3), (0, 7)])
    (.split 19
      (.packing [(4, 5), (9, 5), (16, 1), (17, 2), (8, 3), (1, 8), (3, 2)])
      (.packing [(8, 3), (1, 8), (3, 2), (12, 2), (21, 1), (0, 2)])))

theorem branch38 : Branch 26 15 [14, 9, 17] [13, 15, 10] :=
  ofVerified part38 (by decide +kernel)

private def part39 : Certificate :=
  (.split 5
    (.packing [(3, 2), (5, 2), (4, 1), (2, 5), (1, 8), (16, 1), (20, 1)])
    (.split 12
      (.packing [(7, 5), (2, 5), (6, 1), (1, 8), (17, 2), (12, 4)])
      (.split 6
        (.packing [(6, 1), (0, 3), (1, 8), (16, 1), (20, 1)])
        (.split 25
          (.split 1
            (.conflict 1 8)
            (.split 19
              (.packing [(17, 1), (19, 2), (16, 3)])
              (.packing [(22, 1), (4, 7)])))
          (.packing [(16, 1), (0, 1), (20, 1)])))))

theorem branch39 : Branch 26 15 [7, 9, 17] [14, 13, 15, 10] :=
  ofVerified part39 (by decide +kernel)

private def part40 : Certificate :=
  (.split 25
    (.split 1
      (.conflict 1 8)
      (.split 19
        (.split 23
          (.packing [(17, 2), (16, 1), (22, 1), (5, 6), (0, 3)])
          (.packing [(16, 1), (19, 1), (0, 3), (2, 3)]))
        (.packing [(22, 1), (0, 3), (4, 7), (8, 4)])))
    (.split 6
      (.packing [(0, 3), (17, 1), (1, 5), (2, 2), (21, 1)])
      (.split 19
        (.split 18
          (.packing [(16, 1), (17, 1), (17, 2), (0, 1)])
          (.packing [(17, 2), (0, 1), (4, 4)]))
        (.packing [(5, 6), (0, 1), (16, 2)]))))

theorem branch40 : Branch 26 15 [9, 17] [7, 14, 13, 15, 10] :=
  ofVerified part40 (by decide +kernel)

private def part41 : Certificate :=
  (.split 11
    (.conflict 11 3)
    (.split 23
      (.conflict 14 3)
      (.split 18
        (.packing [(17, 1), (14, 2), (18, 2), (2, 6), (13, 4), (0, 6)])
        (.split 2
          (.split 8
            (.conflict 2 6)
            (.split 7
              (.packing [(2, 5), (0, 7), (1, 1), (7, 6)])
              (.packing [(0, 1), (19, 1), (12, 4)])))
          (.split 12
            (.packing [(8, 4), (7, 5), (13, 4), (3, 1)])
            (.packing [(19, 1), (3, 1), (0, 8)]))))))

theorem branch41 : Branch 26 15 [14, 20, 17] [9, 15, 10] :=
  ofVerified part41 (by decide +kernel)

private def part42 : Certificate :=
  (.split 18
    (.split 19
      (.conflict 17 1)
      (.split 22
        (.packing [(16, 2), (18, 2), (20, 1), (7, 5), (3, 5), (4, 7)])
        (.split 12
          (.packing [(8, 4), (2, 5), (0, 6), (13, 4), (5, 6)])
          (.split 8
            (.packing [(3, 5), (5, 1), (4, 7), (0, 8)])
            (.packing [(13, 4), (5, 6), (0, 1)])))))
    (.split 21
      (.split 23
        (.packing [(20, 1), (17, 2), (13, 4), (5, 6), (8, 4), (0, 1)])
        (.packing [(19, 1), (13, 4), (8, 4), (0, 1), (4, 1)]))
      (.split 12
        (.split 16
          (.packing [(8, 4), (12, 4), (2, 5), (13, 3), (1, 5)])
          (.split 7
            (.packing [(2, 5), (7, 5), (4, 1), (1, 6)])
            (.split 4
              (.packing [(0, 4), (1, 1), (5, 6)])
              (.packing [(5, 6), (0, 1)]))))
        (.packing [(5, 6), (0, 8), (1, 1), (7, 6)]))))

theorem branch42 : Branch 26 15 [20, 17] [14, 9, 15, 10] :=
  ofVerified part42 (by decide +kernel)

private def part43 : Certificate :=
  (.split 8
    (.split 14
      (.conflict 8 3)
      (.split 5
        (.packing [(2, 3), (5, 6), (5, 1), (16, 1), (0, 4), (13, 4)])
        (.split 16
          (.packing [(16, 1), (4, 4), (1, 5), (0, 8), (13, 4)])
          (.packing [(2, 2), (17, 2), (3, 5), (7, 5)]))))
    (.split 23
      (.split 5
        (.conflict 5 6)
        (.split 21
          (.packing [(17, 2), (21, 1), (13, 4), (6, 5), (2, 5)])
          (.packing [(11, 1), (16, 1), (22, 1), (0, 1)])))
      (.split 16
        (.split 6
          (.packing [(1, 5), (6, 5), (16, 1), (3, 1), (11, 1)])
          (.split 19
            (.split 18
              (.conflict 16 1)
              (.packing [(16, 3), (11, 1), (1, 1)]))
            (.packing [(11, 1), (4, 7), (0, 1)])))
        (.split 12
          (.split 7
            (.packing [(2, 5), (7, 5), (11, 1), (4, 1)])
            (.packing [(11, 1), (0, 6), (1, 1)]))
          (.packing [(13, 4), (0, 1), (4, 1)])))))

theorem branch43 : Branch 26 15 [11, 17] [20, 9, 15, 10] :=
  ofVerified part43 (by decide +kernel)

end FourTermInterval.SmallBank.Certified26
