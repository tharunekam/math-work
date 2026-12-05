import SmallBankBranches

namespace FourTermInterval.SmallBank.Certified29

open Packing

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def part36 : Certificate :=
  (.split 15
    (.split 11
      (.conflict 11 4)
      (.split 27
        (.conflict 15 4)
        (.split 21
          (.packing [(19, 2), (19, 1), (3, 6), (0, 5), (2, 2)])
          (.packing [(22, 1), (1, 4), (0, 2), (8, 6)]))))
    (.split 25
      (.split 21
        (.conflict 19 2)
        (.split 24
          (.packing [(22, 1), (23, 1), (9, 5), (6, 7), (1, 9)])
          (.split 28
            (.packing [(19, 3), (25, 1), (1, 9), (4, 5)])
            (.split 4
              (.packing [(4, 5), (1, 1), (4, 2)])
              (.packing [(1, 4), (6, 7)])))))
      (.split 20
        (.packing [(6, 7), (19, 1), (1, 9), (9, 5), (2, 1)])
        (.packing [(21, 1), (1, 4), (3, 8), (0, 2)]))))

theorem branch36 : Branch 29 17 [23, 13, 19] [18, 17, 7, 16, 12] :=
  ofVerified part36 (by decide +kernel)

private def part37 : Certificate :=
  (.split 9
    (.split 14
      (.packing [(4, 5), (9, 5), (9, 2), (1, 4), (18, 1), (0, 3), (19, 3)])
      (.split 15
        (.packing [(9, 2), (1, 4), (3, 6), (19, 3), (6, 7), (2, 8)])
        (.packing [(1, 4), (8, 1), (18, 1), (0, 3), (19, 3)])))
    (.split 20
      (.split 21
        (.packing [(19, 1), (18, 1), (6, 7), (8, 6), (10, 5), (2, 1)])
        (.split 6
          (.packing [(6, 7), (3, 5), (10, 5), (20, 2), (0, 2)])
          (.packing [(18, 2), (5, 5), (2, 6), (3, 8)])))
      (.split 3
        (.packing [(3, 5), (3, 8), (0, 1), (3, 1), (19, 3)])
        (.packing [(19, 3), (0, 2), (5, 3), (15, 3)]))))

theorem branch37 : Branch 29 17 [13, 19] [23, 17, 7, 16, 12] :=
  ofVerified part37 (by decide +kernel)

private def part38 : Certificate :=
  (.split 17
    (.conflict 17 2)
    (.split 25
      (.conflict 19 2)
      (.split 22
        (.split 20
          (.conflict 19 1)
          (.split 24
            (.conflict 21 1)
            (.split 15
              (.packing [(11, 4), (15, 4), (3, 6), (1, 7), (10, 4), (4, 1)])
              (.split 10
                (.packing [(10, 4), (4, 6), (1, 9), (7, 1), (3, 8)])
                (.packing [(11, 5), (4, 5), (0, 1), (5, 1)])))))
        (.split 15
          (.packing [(11, 4), (15, 4), (18, 1), (3, 6), (0, 5), (7, 7), (2, 2)])
          (.split 18
            (.split 20
              (.conflict 18 1)
              (.split 27
                (.packing [(18, 3), (3, 8), (0, 9), (2, 8), (7, 7)])
                (.split 14
                  (.packing [(6, 4), (4, 5), (0, 7), (5, 3)])
                  (.packing [(6, 5), (2, 8), (1, 2)]))))
            (.split 14
              (.packing [(4, 5), (0, 7), (5, 3), (2, 4), (16, 4)])
              (.packing [(3, 8), (2, 7), (1, 9), (4, 1)])))))))

theorem branch38 : Branch 29 17 [23, 21, 19] [13, 12] :=
  ofVerified part38 (by decide +kernel)

private def part39 : Certificate :=
  (.split 18
    (.conflict 18 1)
    (.split 22
      (.conflict 19 1)
      (.split 15
        (.packing [(15, 2), (10, 5), (9, 6), (7, 4), (2, 6), (16, 4), (3, 1)])
        (.split 14
          (.split 8
            (.packing [(2, 6), (8, 6), (5, 3), (4, 5), (0, 7), (16, 4)])
            (.packing [(11, 3), (4, 5), (0, 7), (2, 4), (16, 4)]))
          (.split 11
            (.split 16
              (.packing [(6, 5), (11, 5), (16, 4), (3, 8), (8, 1)])
              (.split 3
                (.packing [(3, 8), (0, 1), (3, 1), (8, 1)])
                (.packing [(8, 1), (4, 1), (24, 1)])))
            (.split 28
              (.packing [(16, 4), (1, 9), (25, 1), (2, 1)])
              (.packing [(0, 1), (4, 1), (24, 1)])))))))

theorem branch39 : Branch 29 17 [20, 21, 19] [23, 13, 12] :=
  ofVerified part39 (by decide +kernel)

private def part40 : Certificate :=
  (.split 15
    (.split 17
      (.conflict 15 2)
      (.split 9
        (.packing [(3, 6), (9, 6), (15, 3), (7, 4), (4, 5), (16, 3), (0, 5)])
        (.split 11
          (.packing [(7, 4), (15, 3), (6, 5), (3, 8), (2, 3), (19, 3)])
          (.packing [(15, 3), (16, 3), (0, 5), (7, 7), (1, 1)]))))
    (.split 14
      (.split 9
        (.packing [(4, 5), (9, 5), (7, 7), (5, 3), (14, 4), (0, 3), (1, 8)])
        (.split 7
          (.packing [(0, 7), (7, 7), (5, 1), (16, 1), (1, 3), (3, 8)])
          (.split 11
            (.packing [(5, 3), (6, 5), (3, 8), (19, 3), (2, 8)])
            (.split 18
              (.packing [(16, 1), (18, 3), (6, 4), (14, 4)])
              (.packing [(1, 9), (16, 3), (2, 1)])))))
      (.split 16
        (.packing [(16, 1), (16, 3), (6, 5), (0, 8), (1, 9), (2, 1)])
        (.packing [(18, 3), (19, 3), (0, 1), (4, 1), (8, 1)]))))

theorem branch40 : Branch 29 17 [21, 19] [20, 23, 13, 12] :=
  ofVerified part40 (by decide +kernel)

private def part41 : Certificate :=
  (.split 7
    (.conflict 7 4)
    (.split 23
      (.conflict 11 4)
      (.split 14
        (.split 17
          (.packing [(14, 1), (8, 3), (11, 3), (4, 5), (3, 8), (19, 3), (2, 4)])
          (.packing [(5, 3), (4, 5), (3, 8), (14, 2), (19, 3), (2, 4)]))
        (.split 10
          (.packing [(8, 1), (0, 5), (10, 5), (3, 8), (1, 9), (15, 1)])
          (.split 3
            (.packing [(3, 8), (0, 1), (3, 1), (15, 1), (19, 3)])
            (.packing [(4, 7), (2, 3), (1, 5), (22, 2)]))))))

theorem branch41 : Branch 29 17 [15, 11, 19] [21, 13, 12] :=
  ofVerified part41 (by decide +kernel)

private def part42 : Certificate :=
  (.split 8
    (.split 17
      (.conflict 8 3)
      (.split 5
        (.conflict 5 3)
        (.split 9
          (.packing [(8, 1), (4, 5), (9, 5), (6, 1), (2, 6), (3, 8)])
          (.split 20
            (.packing [(2, 6), (8, 6), (14, 2), (3, 8), (4, 2)])
            (.packing [(3, 8), (2, 2), (16, 3), (1, 9)])))))
    (.split 9
      (.packing [(4, 5), (9, 5), (5, 2), (11, 3), (3, 8), (16, 3), (2, 4)])
      (.split 17
        (.packing [(11, 3), (16, 1), (5, 6), (3, 8), (19, 3), (2, 4)])
        (.split 18
          (.packing [(14, 2), (6, 4), (14, 4), (4, 7), (3, 8)])
          (.split 3
            (.packing [(3, 8), (0, 1), (3, 1), (16, 3)])
            (.split 22
              (.packing [(16, 3), (20, 2), (2, 4)])
              (.packing [(2, 4), (23, 1)])))))))

theorem branch42 : Branch 29 17 [14, 11, 19] [15, 21, 13, 12] :=
  ofVerified part42 (by decide +kernel)

private def part43 : Certificate :=
  (.split 3
    (.split 27
      (.conflict 3 8)
      (.split 5
        (.split 7
          (.packing [(1, 2), (3, 2), (2, 1), (5, 1), (5, 6), (16, 3)])
          (.packing [(2, 1), (5, 6), (19, 3), (1, 5), (8, 1)]))
        (.split 1
          (.packing [(0, 1), (1, 5), (1, 9), (17, 1), (22, 1)])
          (.packing [(8, 1), (16, 1), (19, 3), (0, 2)]))))
    (.split 16
      (.split 22
        (.packing [(16, 3), (16, 1), (1, 5), (4, 6), (5, 2), (20, 2)])
        (.split 17
          (.packing [(16, 1), (1, 5), (5, 6), (8, 1), (16, 4)])
          (.packing [(1, 5), (8, 1), (16, 4), (4, 7)])))
      (.split 5
        (.packing [(2, 3), (5, 2), (5, 6), (1, 9), (4, 7)])
        (.packing [(8, 1), (17, 1), (19, 3), (0, 2)]))))

theorem branch43 : Branch 29 17 [11, 19] [14, 15, 21, 13, 12] :=
  ofVerified part43 (by decide +kernel)

private def part44 : Certificate :=
  (.split 25
    (.split 16
      (.conflict 16 3)
      (.split 28
        (.conflict 19 3)
        (.split 24
          (.packing [(22, 1), (24, 1), (18, 2), (9, 5), (1, 7), (3, 7)])
          (.packing [(17, 1), (15, 4), (4, 5), (0, 1), (5, 1)]))))
    (.split 18
      (.split 20
        (.packing [(17, 1), (16, 2), (18, 2), (10, 4), (15, 4), (0, 1), (4, 1)])
        (.packing [(16, 1), (10, 4), (22, 2), (15, 4), (0, 1), (4, 1)]))
      (.packing [(20, 2), (15, 4), (4, 5), (10, 6), (0, 1), (5, 1)])))

theorem branch44 : Branch 29 17 [22, 19] [11, 21, 13, 12] :=
  ofVerified part44 (by decide +kernel)

end FourTermInterval.SmallBank.Certified29
