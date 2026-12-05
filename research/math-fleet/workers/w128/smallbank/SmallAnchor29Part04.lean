import SmallBankBranches

namespace FourTermInterval.SmallBank.Certified29

open Packing

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def part45 : Certificate :=
  (.split 14
    (.split 4
      (.conflict 4 5)
      (.packing [(9, 5), (2, 7), (3, 2), (1, 9), (0, 9), (8, 6)]))
    (.split 7
      (.split 8
        (.packing [(6, 1), (7, 1), (3, 2), (2, 7), (17, 1), (24, 1)])
        (.split 3
          (.packing [(3, 2), (0, 3), (1, 1), (16, 1), (15, 4)])
          (.packing [(4, 1), (16, 1), (15, 4), (1, 9)])))
      (.split 17
        (.packing [(17, 1), (1, 8), (15, 4), (3, 7), (0, 2)])
        (.packing [(0, 9), (2, 7), (1, 9), (3, 1)]))))

theorem branch45 : Branch 29 17 [9, 19] [22, 11, 21, 13, 12] :=
  ofVerified part45 (by decide +kernel)

private def part46 : Certificate :=
  (.split 17
    (.split 18
      (.split 16
        (.conflict 16 1)
        (.split 20
          (.conflict 17 1)
          (.split 10
            (.packing [(6, 4), (3, 7), (2, 8), (1, 9)])
            (.packing [(15, 4), (0, 1), (4, 1)]))))
      (.split 10
        (.packing [(3, 7), (1, 9), (14, 1), (4, 2), (17, 3)])
        (.packing [(14, 1), (17, 3), (0, 1), (4, 1)])))
    (.split 10
      (.split 1
        (.packing [(1, 9), (1, 3), (0, 1), (6, 4), (15, 4)])
        (.packing [(4, 2), (15, 4), (2, 8), (16, 4)]))
      (.packing [(15, 4), (0, 1), (4, 1), (14, 2)])))

theorem branch46 : Branch 29 17 [19] [9, 22, 11, 21, 13, 12] :=
  ofVerified part46 (by decide +kernel)

private def part47 : Certificate :=
  (.split 13
    (.conflict 4 3)
    (.split 1
      (.conflict 1 3)
      (.split 6
        (.split 8
          (.conflict 4 2)
          (.split 5
            (.conflict 4 1)
            (.split 14
              (.packing [(2, 4), (6, 4), (4, 6), (0, 7), (11, 3), (23, 1)])
              (.split 16
                (.packing [(4, 6), (0, 2), (6, 5), (15, 1), (16, 4)])
                (.packing [(0, 2), (3, 4), (20, 1), (24, 1)])))))
        (.split 22
          (.split 16
            (.conflict 4 6)
            (.packing [(10, 4), (7, 1), (0, 5), (20, 1), (3, 7), (25, 1)]))
          (.split 9
            (.packing [(7, 1), (3, 2), (0, 9), (10, 5), (7, 7), (2, 7)])
            (.split 15
              (.packing [(3, 4), (0, 5), (10, 5), (14, 1), (15, 3)])
              (.packing [(2, 1), (0, 7), (4, 7), (17, 3)])))))))

theorem branch47 : Branch 29 17 [4, 7, 10] [19, 12] :=
  ofVerified part47 (by decide +kernel)

private def part48 : Certificate :=
  (.split 8
    (.conflict 7 1)
    (.split 5
      (.split 11
        (.conflict 5 2)
        (.split 3
          (.conflict 3 2)
          (.split 13
            (.packing [(7, 3), (1, 4), (5, 4), (0, 5), (2, 4), (13, 5)])
            (.packing [(0, 5), (2, 4), (10, 6), (1, 8), (18, 3)]))))
      (.split 13
        (.split 11
          (.conflict 7 2)
          (.packing [(7, 3), (9, 4), (6, 4), (10, 5), (0, 1), (22, 2)]))
        (.split 14
          (.split 18
            (.packing [(6, 4), (10, 4), (14, 2), (0, 7), (2, 8), (3, 4)])
            (.packing [(7, 7), (2, 4), (3, 4), (14, 3), (24, 1)]))
          (.packing [(1, 8), (9, 6), (2, 7), (0, 3), (18, 2)])))))

theorem branch48 : Branch 29 17 [9, 7, 10] [4, 19, 12] :=
  ofVerified part48 (by decide +kernel)

private def part49 : Certificate :=
  (.split 13
    (.conflict 7 3)
    (.split 14
      (.packing [(14, 1), (14, 2), (2, 4), (10, 6), (0, 7), (1, 2), (23, 1)])
      (.split 22
        (.split 28
          (.conflict 10 6)
          (.split 20
            (.packing [(16, 2), (20, 1), (20, 2), (5, 5), (1, 5)])
            (.packing [(5, 1), (15, 1), (21, 1), (0, 1)])))
        (.packing [(5, 1), (15, 1), (16, 4), (11, 5), (0, 1)]))))

theorem branch49 : Branch 29 17 [16, 7, 10] [9, 4, 19, 12] :=
  ofVerified part49 (by decide +kernel)

private def part50 : Certificate :=
  (.split 14
    (.split 18
      (.packing [(6, 4), (10, 4), (0, 7), (2, 8), (1, 2), (8, 3), (10, 5)])
      (.packing [(2, 4), (0, 7), (1, 2), (8, 3), (10, 5), (22, 2)]))
    (.split 15
      (.split 5
        (.packing [(0, 5), (5, 5), (5, 1), (1, 2), (11, 2), (15, 3)])
        (.split 25
          (.packing [(10, 5), (3, 4), (22, 1), (25, 1), (13, 4)])
          (.packing [(3, 4), (15, 3), (1, 7), (17, 3)])))
      (.split 24
        (.split 3
          (.packing [(3, 7), (1, 2), (21, 1), (24, 1), (3, 5)])
          (.split 26
            (.packing [(23, 1), (20, 2), (2, 8), (5, 1)])
            (.packing [(22, 1), (18, 3), (5, 1)])))
        (.split 5
          (.packing [(5, 1), (1, 2), (5, 6), (2, 8)])
          (.split 18
            (.packing [(2, 8), (3, 5), (20, 1)])
            (.packing [(0, 1), (20, 1)]))))))

theorem branch50 : Branch 29 17 [7, 10] [16, 9, 4, 19, 12] :=
  ofVerified part50 (by decide +kernel)

private def part51 : Certificate :=
  (.split 22
    (.conflict 10 4)
    (.split 6
      (.conflict 6 4)
      (.split 20
        (.split 16
          (.conflict 14 2)
          (.split 8
            (.packing [(2, 6), (8, 6), (8, 1), (14, 3), (3, 5), (5, 5)])
            (.packing [(11, 3), (5, 5), (2, 8), (18, 3), (13, 5)])))
        (.split 15
          (.split 16
            (.packing [(13, 1), (14, 1), (15, 3), (0, 5), (2, 8), (8, 1)])
            (.packing [(15, 3), (0, 5), (2, 8), (8, 1), (13, 5)]))
          (.packing [(2, 8), (5, 3), (13, 5), (0, 9), (3, 7)])))))

theorem branch51 : Branch 29 17 [14, 18, 10] [7, 19, 12] :=
  ofVerified part51 (by decide +kernel)

private def part52 : Certificate :=
  (.split 15
    (.split 20
      (.packing [(5, 5), (10, 5), (15, 3), (16, 2), (2, 8), (13, 5), (0, 9), (4, 2)])
      (.packing [(15, 1), (0, 5), (2, 8), (15, 3), (4, 7), (13, 5), (1, 7)]))
    (.split 2
      (.split 26
        (.conflict 2 8)
        (.split 4
          (.packing [(1, 1), (0, 2), (4, 6), (4, 7), (18, 3), (8, 5)])
          (.packing [(0, 1), (8, 1), (16, 2), (18, 3), (13, 5)])))
      (.split 22
        (.split 16
          (.packing [(4, 6), (16, 2), (10, 6), (21, 1), (1, 5), (3, 5)])
          (.split 24
            (.packing [(18, 2), (21, 1), (22, 2), (3, 7), (8, 1)])
            (.packing [(8, 1), (20, 1), (3, 1), (25, 1)])))
        (.split 8
          (.packing [(8, 1), (4, 2), (3, 5), (18, 3), (17, 3)])
          (.packing [(18, 3), (13, 5), (4, 7), (0, 3)])))))

theorem branch52 : Branch 29 17 [18, 10] [14, 7, 19, 12] :=
  ofVerified part52 (by decide +kernel)

private def part53 : Certificate :=
  (.split 20
    (.split 5
      (.conflict 5 5)
      (.split 25
        (.conflict 10 5)
        (.split 14
          (.split 17
            (.packing [(14, 1), (11, 3), (14, 3), (2, 4), (8, 6), (3, 7)])
            (.split 8
              (.packing [(2, 6), (8, 6), (8, 1), (13, 1), (4, 2)])
              (.packing [(2, 4), (13, 1), (3, 6), (20, 2)])))
          (.packing [(8, 1), (20, 1), (16, 4), (6, 7), (0, 1)]))))
    (.split 5
      (.split 0
        (.conflict 0 5)
        (.split 11
          (.packing [(8, 1), (11, 2), (2, 1), (1, 5), (21, 1), (25, 1)])
          (.packing [(2, 1), (13, 1), (9, 6), (1, 7), (23, 1)])))
      (.split 16
        (.split 22
          (.packing [(4, 6), (10, 6), (13, 1), (1, 7), (21, 1), (0, 3)])
          (.packing [(13, 1), (8, 1), (3, 7), (25, 1), (0, 2)]))
        (.split 9
          (.packing [(8, 1), (3, 6), (2, 4), (1, 8), (22, 2)])
          (.packing [(4, 2), (11, 2), (0, 1), (21, 1)])))))

theorem branch53 : Branch 29 17 [15, 10] [18, 7, 19, 12] :=
  ofVerified part53 (by decide +kernel)

end FourTermInterval.SmallBank.Certified29
