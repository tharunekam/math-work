import SmallBankBranches

namespace FourTermInterval.SmallBank.Certified26

open Packing

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def part22 : Certificate :=
  (.split 5
    (.split 0
      (.conflict 0 5)
      (.split 8
        (.split 11
          (.packing [(8, 1), (2, 3), (5, 3), (4, 2), (11, 4), (1, 7)])
          (.split 4
            (.packing [(4, 2), (2, 1), (4, 6), (15, 3), (1, 4)])
            (.packing [(1, 7), (2, 4), (10, 3), (15, 3)])))
        (.split 14
          (.packing [(13, 1), (2, 4), (10, 4), (11, 4), (3, 6)])
          (.packing [(2, 1), (9, 2), (15, 3), (16, 3)]))))
    (.split 14
      (.split 6
        (.packing [(2, 4), (6, 4), (13, 1), (4, 2), (0, 3), (11, 4)])
        (.packing [(13, 1), (10, 4), (8, 1), (0, 1), (19, 2)]))
      (.split 8
        (.packing [(8, 1), (4, 2), (1, 7), (10, 3), (15, 3)])
        (.packing [(9, 2), (15, 3), (4, 6), (0, 1)]))))

theorem branch22 : Branch 26 15 [15, 10] [17, 20, 7, 12] :=
  ofVerified part22 (by decide +kernel)

private def part23 : Certificate :=
  (.split 6
    (.conflict 6 4)
    (.split 22
      (.conflict 10 4)
      (.split 20
        (.split 16
          (.conflict 14 2)
          (.split 17
            (.packing [(17, 1), (11, 3), (14, 3), (2, 6), (3, 7)])
            (.packing [(18, 1), (2, 6), (4, 7), (1, 4)])))
        (.split 8
          (.split 11
            (.packing [(8, 1), (5, 3), (8, 3), (3, 5), (4, 7)])
            (.split 13
              (.packing [(3, 5), (8, 5), (10, 3), (1, 4)])
              (.split 19
                (.packing [(16, 1), (4, 5), (19, 2)])
                (.packing [(3, 7), (2, 7)]))))
          (.split 19
            (.packing [(16, 1), (4, 5), (19, 2), (0, 1)])
            (.packing [(3, 7), (4, 7), (1, 4)]))))))

theorem branch23 : Branch 26 15 [18, 14, 10] [15, 7, 12] :=
  ofVerified part23 (by decide +kernel)

private def part24 : Certificate :=
  (.split 6
    (.conflict 2 4)
    (.split 8
      (.split 20
        (.conflict 2 6)
        (.split 11
          (.packing [(8, 1), (2, 3), (8, 3), (0, 1), (10, 3)])
          (.split 16
            (.packing [(10, 3), (4, 6), (2, 7), (0, 8)])
            (.packing [(0, 1), (4, 5), (21, 1)]))))
      (.split 17
        (.packing [(11, 3), (3, 7), (17, 2), (5, 4), (4, 6)])
        (.split 4
          (.split 3
            (.packing [(1, 1), (2, 1), (4, 5), (4, 6)])
            (.split 19
              (.packing [(4, 5), (10, 3), (19, 1)])
              (.packing [(4, 6), (1, 4)])))
          (.packing [(0, 1), (10, 3), (20, 1)])))))

theorem branch24 : Branch 26 15 [2, 14, 10] [18, 15, 7, 12] :=
  ofVerified part24 (by decide +kernel)

private def part25 : Certificate :=
  (.split 17
    (.split 11
      (.packing [(8, 3), (11, 3), (5, 6), (3, 7), (10, 3), (1, 8)])
      (.packing [(14, 3), (3, 7), (4, 2), (10, 3), (1, 8)]))
    (.split 19
      (.split 9
        (.packing [(4, 5), (9, 5), (8, 1), (10, 3), (19, 1)])
        (.split 16
          (.packing [(10, 3), (4, 6), (1, 5), (0, 8)])
          (.split 21
            (.packing [(19, 1), (19, 2), (4, 2)])
            (.packing [(4, 2), (22, 1)]))))
      (.split 8
        (.packing [(8, 1), (4, 2), (0, 8), (20, 1)])
        (.split 22
          (.packing [(4, 6), (20, 1), (0, 3)])
          (.packing [(6, 5), (1, 4)])))))

theorem branch25 : Branch 26 15 [14, 10] [2, 18, 15, 7, 12] :=
  ofVerified part25 (by decide +kernel)

private def part26 : Certificate :=
  (.split 19
    (.split 13
      (.conflict 10 3)
      (.split 22
        (.packing [(16, 3), (4, 6), (16, 1), (19, 1), (8, 1), (0, 1)])
        (.packing [(16, 1), (0, 8), (19, 2), (1, 5), (2, 1)])))
    (.split 4
      (.split 22
        (.conflict 4 6)
        (.split 6
          (.packing [(4, 2), (3, 1), (0, 2), (1, 5), (9, 4)])
          (.packing [(0, 8), (2, 1), (4, 7), (9, 4)])))
      (.split 11
        (.packing [(8, 1), (6, 5), (5, 6), (16, 2), (0, 1)])
        (.split 24
          (.packing [(3, 7), (0, 8), (21, 1), (1, 4)])
          (.packing [(16, 2), (2, 7), (13, 4)])))))

theorem branch26 : Branch 26 15 [16, 10] [14, 15, 7, 12] :=
  ofVerified part26 (by decide +kernel)

private def part27 : Certificate :=
  (.split 8
    (.split 4
      (.split 6
        (.conflict 4 2)
        (.split 11
          (.packing [(8, 1), (2, 3), (4, 7), (3, 7), (19, 1)])
          (.packing [(2, 1), (8, 5), (1, 8), (19, 1)])))
      (.split 9
        (.packing [(8, 1), (0, 3), (1, 4), (17, 1), (21, 1)])
        (.split 18
          (.packing [(3, 5), (17, 1), (2, 3), (21, 1)])
          (.packing [(2, 3), (3, 7), (19, 1)]))))
    (.split 17
      (.packing [(3, 7), (5, 6), (1, 8), (17, 1), (0, 2)])
      (.split 21
        (.packing [(18, 1), (21, 1), (0, 2), (1, 4)])
        (.split 3
          (.packing [(0, 1), (3, 1), (22, 1)])
          (.packing [(22, 1), (0, 2)])))))

theorem branch27 : Branch 26 15 [10] [16, 14, 15, 7, 12] :=
  ofVerified part27 (by decide +kernel)

private def part28 : Certificate :=
  (.conflict 11 2)

theorem branch28 : Branch 26 15 [11, 13, 15, 17] [10] :=
  ofVerified part28 (by decide +kernel)

private def part29 : Certificate :=
  (.conflict 13 2)

theorem branch29 : Branch 26 15 [19, 13, 15, 17] [11, 10] :=
  ofVerified part29 (by decide +kernel)

private def part30 : Certificate :=
  (.split 21
    (.conflict 9 4)
    (.split 5
      (.conflict 5 4)
      (.split 12
        (.packing [(12, 1), (6, 3), (9, 3), (2, 5), (1, 8), (0, 4)])
        (.split 16
          (.packing [(13, 1), (15, 1), (2, 7), (1, 8), (6, 1)])
          (.split 1
            (.packing [(1, 8), (1, 7), (0, 1), (14, 3)])
            (.packing [(3, 5), (14, 3), (0, 2)]))))))

theorem branch30 : Branch 26 15 [9, 13, 15, 17] [19, 11, 10] :=
  ofVerified part30 (by decide +kernel)

private def part31 : Certificate :=
  (.split 16
    (.conflict 13 1)
    (.split 12
      (.conflict 12 1)
      (.split 21
        (.packing [(13, 4), (14, 3), (15, 3), (0, 7), (1, 7)])
        (.split 20
          (.packing [(14, 3), (2, 6), (18, 2), (3, 1)])
          (.packing [(3, 5), (4, 1), (22, 1)])))))

theorem branch31 : Branch 26 15 [14, 13, 15, 17] [9, 19, 11, 10] :=
  ofVerified part31 (by decide +kernel)

private def part32 : Certificate :=
  (.split 18
    (.split 16
      (.conflict 15 1)
      (.split 21
        (.packing [(12, 3), (15, 3), (13, 4), (3, 5), (20, 1)])
        (.split 8
          (.packing [(3, 5), (8, 5), (1, 7), (5, 1)])
          (.packing [(18, 2), (2, 5), (3, 1)]))))
    (.split 21
      (.packing [(13, 4), (20, 1), (2, 5), (3, 1), (0, 8)])
      (.split 12
        (.split 7
          (.packing [(2, 5), (7, 5), (4, 1), (8, 4)])
          (.split 8
            (.packing [(0, 4), (8, 4), (1, 7)])
            (.packing [(12, 4), (0, 1)])))
        (.split 1
          (.packing [(1, 7), (0, 1), (4, 1)])
          (.packing [(2, 1), (22, 1)])))))

theorem branch32 : Branch 26 15 [13, 15, 17] [14, 9, 19, 11, 10] :=
  ofVerified part32 (by decide +kernel)

private def part33 : Certificate :=
  (.split 18
    (.conflict 15 1)
    (.split 14
      (.conflict 14 1)
      (.split 19
        (.split 21
          (.conflict 15 2)
          (.split 11
            (.packing [(7, 4), (11, 4), (16, 3), (1, 5), (2, 3), (12, 4)])
            (.split 12
              (.packing [(6, 3), (16, 3), (4, 4), (12, 4), (2, 5)])
              (.packing [(16, 3), (2, 7), (0, 8), (3, 1)]))))
        (.split 12
          (.packing [(12, 4), (7, 5), (6, 3), (4, 4), (5, 6), (0, 1)])
          (.split 11
            (.split 6
              (.packing [(1, 5), (6, 5), (3, 4), (5, 6), (0, 2)])
              (.packing [(5, 6), (3, 4), (1, 8), (0, 8)]))
            (.packing [(1, 8), (0, 8), (2, 1), (20, 1)]))))))

theorem branch33 : Branch 26 15 [16, 15, 17] [13, 10] :=
  ofVerified part33 (by decide +kernel)

end FourTermInterval.SmallBank.Certified26
