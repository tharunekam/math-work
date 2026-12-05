import SmallBankBranches

namespace FourTermInterval.SmallBank.Certified26

open Packing

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def part54 : Certificate :=
  (.split 18
    (.packing [(12, 2), (12, 4), (12, 3), (0, 6), (4, 7), (13, 3), (1, 2)])
    (.split 20
      (.split 24
        (.conflict 12 4)
        (.split 13
          (.split 14
            (.packing [(11, 1), (12, 1), (13, 3), (0, 7), (1, 1)])
            (.split 19
              (.packing [(13, 3), (1, 6), (19, 2), (2, 1)])
              (.packing [(20, 1), (1, 5), (2, 1)])))
          (.split 21
            (.packing [(19, 1), (6, 5), (0, 7), (1, 1)])
            (.packing [(16, 3), (1, 5), (2, 1)]))))
      (.split 13
        (.split 14
          (.packing [(11, 1), (12, 1), (13, 3), (0, 7), (1, 1)])
          (.split 19
            (.packing [(13, 3), (1, 6), (19, 2), (2, 1)])
            (.packing [(1, 5), (2, 1), (21, 1)])))
        (.packing [(16, 3), (1, 5), (2, 1), (0, 7)]))))

theorem branch54 : Branch 26 15 [12, 16] [8, 9, 17, 10] :=
  ofVerified part54 (by decide +kernel)

private def part55 : Certificate :=
  (.split 19
    (.split 13
      (.conflict 13 3)
      (.split 25
        (.conflict 16 3)
        (.split 20
          (.packing [(19, 1), (16, 2), (7, 4), (2, 6), (3, 1)])
          (.split 11
            (.packing [(7, 4), (1, 5), (21, 1), (2, 3)])
            (.packing [(21, 1), (1, 7), (2, 1)])))))
    (.split 20
      (.packing [(16, 2), (20, 1), (13, 1), (1, 5), (0, 8), (2, 1)])
      (.split 8
        (.packing [(1, 7), (0, 8), (2, 2), (5, 3), (3, 5)])
        (.packing [(13, 1), (21, 1), (1, 5), (2, 1)]))))

theorem branch55 : Branch 26 15 [22, 16] [12, 9, 17, 10] :=
  ofVerified part55 (by decide +kernel)

private def part56 : Certificate :=
  (.split 11
    (.split 6
      (.split 21
        (.conflict 6 5)
        (.split 1
          (.conflict 1 5)
          (.split 8
            (.packing [(5, 1), (2, 2), (0, 8), (13, 1)])
            (.packing [(3, 1), (11, 4), (14, 2)]))))
      (.split 15
        (.packing [(13, 1), (3, 4), (11, 4), (2, 3), (15, 3)])
        (.packing [(14, 2), (0, 8), (19, 2), (2, 1)])))
    (.split 14
      (.packing [(13, 1), (14, 2), (0, 8), (2, 1), (19, 2)])
      (.split 8
        (.packing [(0, 8), (5, 1), (3, 5), (19, 2)])
        (.packing [(0, 1), (4, 1), (18, 1)]))))

theorem branch56 : Branch 26 15 [16] [22, 12, 9, 17, 10] :=
  ofVerified part56 (by decide +kernel)

private def part57 : Certificate :=
  (.split 4
    (.split 6
      (.conflict 2 2)
      (.split 3
        (.packing [(1, 1), (2, 1), (0, 4), (3, 5), (2, 6), (3, 4)])
        (.packing [(2, 3), (0, 4), (2, 6), (8, 5), (1, 7)])))
    (.split 5
      (.split 11
        (.conflict 2 3)
        (.split 7
          (.packing [(5, 1), (1, 2), (2, 6), (7, 6), (12, 3)])
          (.split 20
            (.packing [(2, 6), (0, 1), (18, 1), (22, 1)])
            (.split 18
              (.packing [(3, 5), (12, 3), (22, 1)])
              (.packing [(0, 1), (12, 1)])))))
      (.split 20
        (.split 14
          (.conflict 2 6)
          (.split 18
            (.packing [(18, 1), (18, 2), (3, 5), (0, 6)])
            (.split 22
              (.packing [(19, 1), (1, 7), (22, 1)])
              (.packing [(0, 1), (19, 2)]))))
        (.split 13
          (.packing [(3, 5), (11, 1), (1, 6), (21, 1)])
          (.packing [(0, 1), (21, 1), (7, 4)])))))

theorem branch57 : Branch 26 15 [2, 8] [16, 9, 17, 10] :=
  ofVerified part57 (by decide +kernel)

private def part58 : Certificate :=
  (.split 18
    (.split 13
      (.packing [(3, 5), (8, 5), (5, 1), (11, 1), (18, 1), (1, 7)])
      (.split 21
        (.packing [(18, 1), (12, 3), (5, 1), (21, 1), (4, 7)])
        (.packing [(5, 1), (18, 2), (0, 4), (11, 4)])))
    (.split 5
      (.packing [(5, 1), (5, 3), (0, 4), (1, 7), (19, 2)])
      (.split 15
        (.packing [(1, 7), (12, 1), (3, 4), (19, 2)])
        (.packing [(0, 4), (7, 6), (20, 1)]))))

theorem branch58 : Branch 26 15 [8] [2, 16, 9, 17, 10] :=
  ofVerified part58 (by decide +kernel)

private def part59 : Certificate :=
  (.split 18
    (.split 15
      (.split 24
        (.conflict 15 3)
        (.split 12
          (.conflict 12 3)
          (.split 19
            (.packing [(18, 1), (19, 2), (7, 4), (0, 1)])
            (.packing [(20, 1), (3, 4), (0, 2)]))))
      (.packing [(18, 1), (21, 1), (0, 6), (4, 7), (1, 2)]))
    (.split 23
      (.split 22
        (.packing [(20, 1), (21, 1), (19, 2), (0, 7), (1, 1)])
        (.split 19
          (.packing [(19, 2), (11, 4), (1, 6), (2, 1)])
          (.split 7
            (.packing [(0, 7), (4, 1), (3, 4)])
            (.packing [(0, 1), (11, 1)]))))
      (.split 7
        (.packing [(0, 7), (4, 1), (19, 1), (3, 4)])
        (.packing [(19, 1), (0, 1), (11, 1)]))))

theorem branch59 : Branch 26 15 [21] [8, 16, 9, 17, 10] :=
  ofVerified part59 (by decide +kernel)

private def part60 : Certificate :=
  (.split 3
    (.split 4
      (.split 2
        (.packing [(1, 1), (2, 1), (0, 2), (3, 4), (22, 1)])
        (.split 5
          (.packing [(3, 1), (1, 2), (4, 7), (12, 1)])
          (.packing [(3, 4), (22, 1), (0, 6)])))
      (.split 7
        (.packing [(1, 2), (3, 4), (7, 6), (18, 2)])
        (.packing [(0, 1), (11, 1), (22, 1)])))
    (.split 6
      (.split 12
        (.packing [(0, 6), (4, 1), (11, 1), (22, 1)])
        (.packing [(0, 2), (7, 4), (18, 2)]))
      (.split 11
        (.packing [(11, 1), (7, 4), (4, 7)])
        (.packing [(12, 1), (22, 1)]))))

theorem branch60 : Branch 26 15 [] [21, 8, 16, 9, 17, 10] :=
  ofVerified part60 (by decide +kernel)

end FourTermInterval.SmallBank.Certified26
