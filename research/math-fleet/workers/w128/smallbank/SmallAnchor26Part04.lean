import SmallBankBranches

namespace FourTermInterval.SmallBank.Certified26

open Packing

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def part44 : Certificate :=
  (.split 7
    (.split 12
      (.packing [(7, 5), (2, 5), (4, 4), (7, 6), (0, 6), (1, 2)])
      (.split 19
        (.split 13
          (.packing [(1, 6), (7, 6), (16, 1), (17, 2), (4, 1)])
          (.packing [(16, 1), (17, 2), (4, 1), (0, 1)]))
        (.packing [(0, 7), (1, 2), (22, 1), (2, 2)])))
    (.split 19
      (.split 16
        (.packing [(16, 1), (17, 2), (13, 3), (4, 4), (0, 1)])
        (.split 21
          (.packing [(17, 2), (13, 4), (0, 1), (6, 6)])
          (.split 4
            (.packing [(1, 1), (0, 4), (22, 1)])
            (.packing [(0, 1), (22, 1)]))))
      (.split 4
        (.split 2
          (.packing [(1, 1), (0, 2), (4, 4), (13, 4)])
          (.packing [(3, 1), (0, 4), (13, 4)]))
        (.packing [(13, 4), (0, 1), (12, 2)]))))

theorem branch44 : Branch 26 15 [17] [11, 20, 9, 15, 10] :=
  ofVerified part44 (by decide +kernel)

private def part45 : Certificate :=
  (.split 15
    (.conflict 6 3)
    (.split 3
      (.conflict 3 3)
      (.split 18
        (.packing [(0, 6), (6, 6), (6, 1), (12, 2), (18, 1), (1, 4), (4, 7)])
        (.split 8
          (.split 7
            (.conflict 6 1)
            (.split 4
              (.packing [(2, 2), (0, 4), (4, 4), (4, 5), (1, 4)])
              (.split 16
                (.packing [(8, 4), (1, 5), (2, 7), (0, 8)])
                (.packing [(2, 3), (9, 5), (20, 1)]))))
          (.split 11
            (.packing [(11, 1), (5, 2), (1, 5), (0, 2), (19, 1)])
            (.split 19
              (.packing [(4, 5), (19, 1), (1, 4), (2, 7)])
              (.split 4
                (.packing [(4, 1), (0, 2), (12, 4)])
                (.packing [(1, 4), (12, 4)]))))))))

theorem branch45 : Branch 26 15 [12, 6, 9] [17, 10] :=
  ofVerified part45 (by decide +kernel)

private def part46 : Certificate :=
  (.split 8
    (.conflict 6 1)
    (.split 5
      (.packing [(4, 1), (3, 2), (5, 2), (1, 4), (0, 7), (2, 7), (18, 2)])
      (.split 11
        (.packing [(7, 2), (0, 3), (7, 4), (1, 5), (4, 7), (20, 1)])
        (.split 0
          (.packing [(0, 3), (0, 2), (0, 7), (1, 6), (22, 1)])
          (.packing [(4, 5), (3, 6), (2, 7), (18, 2)])))))

theorem branch46 : Branch 26 15 [7, 6, 9] [12, 17, 10] :=
  ofVerified part46 (by decide +kernel)

private def part47 : Certificate :=
  (.split 3
    (.split 0
      (.conflict 0 3)
      (.split 4
        (.packing [(3, 1), (1, 1), (4, 5), (3, 6), (3, 5), (22, 1)])
        (.split 21
          (.packing [(3, 6), (6, 5), (18, 1), (21, 1), (1, 4)])
          (.split 13
            (.packing [(9, 2), (1, 4), (3, 5), (13, 3)])
            (.split 16
              (.packing [(1, 5), (2, 7), (14, 2)])
              (.packing [(9, 5), (2, 3)]))))))
    (.split 16
      (.packing [(6, 5), (2, 7), (16, 3), (1, 4), (0, 8), (14, 2)])
      (.split 4
        (.split 2
          (.packing [(0, 2), (2, 2), (4, 5), (9, 2), (20, 1)])
          (.packing [(4, 5), (1, 4), (4, 7), (20, 1)]))
        (.split 13
          (.packing [(9, 2), (1, 4), (8, 5), (9, 5)])
          (.packing [(9, 5), (20, 1), (2, 3)])))))

theorem branch47 : Branch 26 15 [6, 9] [7, 12, 17, 10] :=
  ofVerified part47 (by decide +kernel)

private def part48 : Certificate :=
  (.split 7
    (.conflict 7 2)
    (.split 15
      (.conflict 9 2)
      (.split 14
        (.packing [(11, 1), (5, 3), (4, 5), (14, 2), (0, 1), (21, 1)])
        (.split 5
          (.split 1
            (.conflict 1 4)
            (.split 8
              (.packing [(2, 3), (3, 5), (13, 3), (0, 4)])
              (.split 16
                (.packing [(13, 3), (2, 7), (12, 4)])
                (.packing [(2, 1), (18, 1)]))))
          (.split 18
            (.packing [(3, 5), (4, 7), (18, 1), (2, 7)])
            (.packing [(2, 7), (19, 1), (0, 4)]))))))

theorem branch48 : Branch 26 15 [11, 13, 9] [6, 17, 10] :=
  ofVerified part48 (by decide +kernel)

private def part49 : Certificate :=
  (.split 5
    (.conflict 1 4)
    (.split 19
      (.split 7
        (.conflict 1 6)
        (.packing [(9, 5), (13, 3), (19, 2), (9, 3), (0, 1)]))
      (.split 15
        (.split 12
          (.packing [(12, 1), (9, 3), (3, 6), (1, 7), (12, 4)])
          (.split 3
            (.packing [(3, 6), (0, 1), (13, 1), (3, 5)])
            (.packing [(13, 1), (1, 7), (15, 3)])))
        (.split 2
          (.split 3
            (.packing [(0, 1), (1, 1), (3, 5), (2, 7)])
            (.split 16
              (.packing [(2, 7), (12, 2), (0, 8)])
              (.packing [(8, 5), (0, 7)])))
          (.packing [(3, 5), (22, 1), (0, 7)])))))

theorem branch49 : Branch 26 15 [1, 13, 9] [11, 6, 17, 10] :=
  ofVerified part49 (by decide +kernel)

private def part50 : Certificate :=
  (.split 16
    (.split 14
      (.packing [(13, 1), (12, 2), (13, 3), (2, 7), (3, 2), (0, 8)])
      (.packing [(13, 3), (2, 7), (3, 2), (9, 3), (0, 8)]))
    (.split 18
      (.split 8
        (.packing [(3, 5), (8, 5), (9, 3), (2, 6), (7, 6)])
        (.packing [(9, 3), (18, 1), (3, 2), (22, 1)]))
      (.packing [(9, 5), (3, 2), (20, 1), (0, 4)])))

theorem branch50 : Branch 26 15 [13, 9] [1, 11, 6, 17, 10] :=
  ofVerified part50 (by decide +kernel)

private def part51 : Certificate :=
  (.split 14
    (.split 24
      (.conflict 9 5)
      (.split 4
        (.conflict 4 5)
        (.split 21
          (.packing [(18, 1), (19, 2), (3, 6), (0, 7), (5, 3)])
          (.packing [(3, 2), (12, 2), (11, 4), (2, 6)]))))
    (.split 15
      (.split 11
        (.packing [(7, 4), (11, 4), (9, 3), (3, 6), (2, 3), (16, 3)])
        (.split 21
          (.packing [(3, 6), (19, 1), (12, 3), (19, 2), (0, 8)])
          (.packing [(9, 3), (2, 7), (3, 2), (1, 7)])))
      (.split 21
        (.split 20
          (.packing [(18, 1), (19, 1), (19, 2), (3, 2), (8, 4)])
          (.packing [(19, 2), (5, 2), (4, 4), (0, 1)]))
        (.split 16
          (.packing [(16, 3), (2, 7), (3, 2), (4, 4)])
          (.packing [(3, 2), (22, 1), (0, 4)])))))

theorem branch51 : Branch 26 15 [19, 9] [13, 6, 17, 10] :=
  ofVerified part51 (by decide +kernel)

private def part52 : Certificate :=
  (.split 3
    (.split 5
      (.split 7
        (.conflict 3 2)
        (.split 2
          (.packing [(2, 1), (0, 1), (2, 3), (3, 6), (2, 7)])
          (.split 15
            (.packing [(3, 6), (9, 3), (5, 3), (22, 1)])
            (.split 8
              (.packing [(5, 3), (0, 4), (20, 1)])
              (.packing [(20, 1), (12, 2)])))))
      (.split 15
        (.packing [(3, 6), (9, 3), (3, 4), (0, 1), (22, 1)])
        (.split 2
          (.packing [(0, 1), (2, 7), (2, 6), (4, 7)])
          (.split 16
            (.packing [(12, 2), (0, 8), (20, 1)])
            (.packing [(20, 1), (0, 4)])))))
    (.split 18
      (.packing [(9, 3), (4, 7), (2, 7), (18, 2), (0, 7)])
      (.split 16
        (.split 23
          (.packing [(2, 7), (20, 1), (5, 2), (4, 4)])
          (.split 8
            (.packing [(4, 4), (0, 8), (5, 2)])
            (.packing [(5, 2), (12, 4)])))
        (.packing [(5, 2), (20, 1), (0, 4)]))))

theorem branch52 : Branch 26 15 [9] [19, 13, 6, 17, 10] :=
  ofVerified part52 (by decide +kernel)

private def part53 : Certificate :=
  (.split 20
    (.conflict 8 4)
    (.split 4
      (.conflict 4 4)
      (.split 18
        (.packing [(12, 2), (12, 3), (3, 5), (0, 6), (2, 3), (16, 3)])
        (.split 11
          (.packing [(11, 1), (2, 3), (1, 5), (0, 8), (16, 3)])
          (.packing [(0, 8), (5, 1), (12, 1), (16, 3)])))))

theorem branch53 : Branch 26 15 [8, 12, 16] [9, 17, 10] :=
  ofVerified part53 (by decide +kernel)

end FourTermInterval.SmallBank.Certified26
