import SmallBankBranches

namespace FourTermInterval.SmallBank.Certified26

open Packing

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def part13 : Certificate :=
  (.split 7
    (.split 17
      (.packing [(2, 5), (7, 5), (1, 3), (3, 7), (17, 1), (5, 4)])
      (.split 4
        (.packing [(1, 3), (4, 3), (2, 1), (10, 4), (19, 2)])
        (.packing [(0, 7), (1, 2), (7, 6), (18, 2)])))
    (.split 17
      (.split 24
        (.split 3
          (.conflict 3 7)
          (.split 21
            (.split 23
              (.packing [(21, 1), (17, 2), (14, 3), (9, 4)])
              (.split 13
                (.packing [(9, 4), (13, 4), (17, 1)])
                (.packing [(17, 1), (1, 8)])))
            (.packing [(17, 1), (22, 1), (5, 4)])))
        (.packing [(17, 2), (5, 4), (10, 4), (1, 1)]))
      (.split 22
        (.packing [(10, 4), (19, 1), (22, 1), (0, 1)])
        (.split 19
          (.packing [(18, 1), (4, 5), (0, 1)])
          (.split 1
            (.packing [(0, 1), (1, 4)])
            (.packing [(2, 1)]))))))

theorem branch13 : Branch 26 15 [12, 10] [6, 15, 16, 11, 8] :=
  ofVerified part13 (by decide +kernel)

private def part14 : Certificate :=
  (.split 16
    (.conflict 7 3)
    (.split 4
      (.conflict 4 3)
      (.split 9
        (.split 11
          (.conflict 7 2)
          (.split 8
            (.conflict 7 1)
            (.split 5
              (.packing [(3, 2), (1, 4), (5, 4), (0, 5), (7, 6), (2, 4)])
              (.packing [(9, 4), (1, 6), (0, 3), (10, 4), (10, 5)]))))
        (.split 19
          (.split 25
            (.conflict 7 6)
            (.split 1
              (.conflict 1 6)
              (.split 15
                (.packing [(13, 2), (7, 4), (0, 5), (18, 1), (2, 4)])
                (.split 18
                  (.packing [(17, 1), (6, 4), (3, 5), (21, 1)])
                  (.packing [(5, 1), (19, 1), (3, 7)])))))
          (.split 15
            (.packing [(11, 2), (0, 5), (10, 5), (15, 3), (2, 4), (1, 7)])
            (.split 14
              (.packing [(2, 4), (10, 4), (0, 7), (1, 2), (8, 3)])
              (.packing [(5, 1), (13, 4), (0, 1), (18, 2)])))))))

theorem branch14 : Branch 26 15 [13, 7, 10] [12] :=
  ofVerified part14 (by decide +kernel)

private def part15 : Certificate :=
  (.conflict 7 1)

theorem branch15 : Branch 26 15 [9, 8, 7, 10] [13, 12] :=
  ofVerified part15 (by decide +kernel)

private def part16 : Certificate :=
  (.split 4
    (.conflict 4 2)
    (.split 5
      (.conflict 5 1)
      (.split 14
        (.split 18
          (.conflict 6 4)
          (.split 2
            (.conflict 2 4)
            (.split 11
              (.packing [(8, 3), (3, 4), (1, 5), (0, 7)])
              (.packing [(0, 7), (14, 1), (22, 1)]))))
        (.split 15
          (.split 11
            (.packing [(3, 4), (7, 4), (1, 5), (10, 5), (15, 3)])
            (.split 22
              (.packing [(1, 7), (10, 5), (15, 1), (21, 1)])
              (.packing [(10, 5), (15, 1), (0, 1)])))
          (.split 16
            (.packing [(1, 5), (0, 8), (16, 1), (20, 1)])
            (.split 24
              (.packing [(3, 7), (18, 2), (19, 2)])
              (.packing [(0, 1), (17, 1)])))))))

theorem branch16 : Branch 26 15 [6, 8, 7, 10] [9, 13, 12] :=
  ofVerified part16 (by decide +kernel)

private def part17 : Certificate :=
  (.split 15
    (.split 11
      (.packing [(3, 4), (7, 4), (1, 3), (2, 3), (8, 3), (10, 5), (15, 3)])
      (.split 20
        (.packing [(5, 5), (10, 5), (1, 3), (2, 6), (15, 1), (19, 1)])
        (.split 1
          (.packing [(1, 3), (1, 7), (1, 2), (14, 1), (15, 3)])
          (.split 0
            (.split 5
              (.conflict 0 5)
              (.split 16
                (.packing [(0, 8), (14, 1), (4, 6)])
                (.packing [(0, 7), (3, 7)])))
            (.packing [(14, 1), (15, 3), (2, 1)])))))
    (.split 4
      (.split 1
        (.conflict 1 3)
        (.split 22
          (.packing [(4, 6), (10, 4), (2, 1), (19, 1), (22, 1)])
          (.packing [(2, 1), (8, 3), (0, 8), (18, 1)])))
      (.split 14
        (.packing [(5, 3), (10, 4), (2, 6), (0, 7), (3, 7)])
        (.split 24
          (.packing [(3, 7), (0, 8), (21, 1), (2, 3)])
          (.packing [(1, 2), (16, 1), (20, 1)])))))

theorem branch17 : Branch 26 15 [8, 7, 10] [6, 9, 13, 12] :=
  ofVerified part17 (by decide +kernel)

private def part18 : Certificate :=
  (.split 1
    (.conflict 1 3)
    (.split 5
      (.split 6
        (.conflict 4 1)
        (.split 15
          (.packing [(0, 5), (5, 5), (2, 1), (5, 2), (4, 6), (15, 2)])
          (.packing [(2, 1), (5, 2), (4, 6), (0, 7), (17, 1)])))
      (.split 22
        (.packing [(4, 6), (10, 4), (19, 1), (22, 1), (0, 2), (3, 4)])
        (.split 14
          (.packing [(2, 4), (4, 5), (0, 7), (14, 1), (4, 7)])
          (.split 15
            (.packing [(3, 4), (10, 5), (15, 1), (0, 2)])
            (.packing [(0, 2), (3, 7), (4, 7)]))))))

theorem branch18 : Branch 26 15 [4, 7, 10] [8, 13, 12] :=
  ofVerified part18 (by decide +kernel)

private def part19 : Certificate :=
  (.split 15
    (.split 5
      (.split 20
        (.conflict 5 5)
        (.split 0
          (.conflict 0 5)
          (.split 11
            (.packing [(5, 2), (3, 4), (7, 4), (5, 6), (15, 3)])
            (.packing [(1, 2), (2, 4), (15, 3), (16, 3)]))))
      (.split 11
        (.split 19
          (.conflict 7 4)
          (.packing [(3, 4), (10, 5), (2, 4), (15, 1), (21, 1)]))
        (.split 20
          (.packing [(10, 5), (19, 1), (6, 4), (3, 7), (2, 7)])
          (.packing [(6, 4), (15, 2), (0, 1), (22, 1)]))))
    (.split 14
      (.packing [(2, 4), (10, 4), (0, 7), (1, 2), (11, 3), (9, 5)])
      (.split 3
        (.packing [(3, 7), (1, 2), (0, 3), (19, 2), (16, 2)])
        (.split 11
          (.packing [(5, 2), (1, 5), (17, 1), (21, 1)])
          (.split 19
            (.split 21
              (.packing [(18, 1), (17, 2), (16, 3)])
              (.packing [(16, 1), (22, 1)]))
            (.packing [(20, 1), (1, 8)]))))))

theorem branch19 : Branch 26 15 [7, 10] [4, 8, 13, 12] :=
  ofVerified part19 (by decide +kernel)

private def part20 : Certificate :=
  (.split 5
    (.conflict 5 5)
    (.split 25
      (.conflict 10 5)
      (.split 17
        (.split 14
          (.packing [(14, 1), (11, 3), (14, 3), (17, 1), (2, 4), (3, 7), (9, 4)])
          (.packing [(11, 2), (3, 7), (15, 2), (15, 1), (1, 7), (0, 2)]))
        (.split 22
          (.packing [(18, 2), (20, 1), (4, 6), (1, 7), (9, 2), (2, 4)])
          (.split 14
            (.split 18
              (.packing [(14, 2), (6, 4), (18, 1), (2, 6), (9, 2)])
              (.packing [(2, 6), (13, 1), (11, 4), (3, 6)]))
            (.packing [(18, 1), (9, 2), (4, 2), (0, 1)]))))))

theorem branch20 : Branch 26 15 [20, 15, 10] [7, 12] :=
  ofVerified part20 (by decide +kernel)

private def part21 : Certificate :=
  (.split 13
    (.split 19
      (.conflict 13 2)
      (.split 11
        (.conflict 11 2)
        (.split 16
          (.packing [(13, 1), (15, 1), (5, 4), (13, 4), (4, 6), (3, 7)])
          (.packing [(5, 4), (13, 4), (3, 7), (4, 2), (10, 4)]))))
    (.split 16
      (.packing [(14, 1), (15, 1), (15, 2), (0, 5), (4, 6), (3, 7), (8, 1)])
      (.packing [(3, 7), (0, 5), (15, 2), (1, 7), (2, 4), (4, 7)])))

theorem branch21 : Branch 26 15 [17, 15, 10] [20, 7, 12] :=
  ofVerified part21 (by decide +kernel)

end FourTermInterval.SmallBank.Certified26
