import SmallBankBranches

namespace FourTermInterval.SmallBank.Certified29

open Packing

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def part24 : Certificate :=
  (.split 20
    (.conflict 8 4)
    (.split 4
      (.conflict 4 4)
      (.split 11
        (.packing [(11, 1), (2, 3), (1, 5), (11, 5), (0, 8), (16, 3), (3, 4)])
        (.split 24
          (.split 0
            (.conflict 0 8)
            (.split 22
              (.packing [(21, 1), (22, 2), (13, 3), (1, 7), (5, 1)])
              (.split 9
                (.packing [(6, 1), (9, 5), (2, 7), (24, 1)])
                (.packing [(5, 1), (12, 1), (23, 1)]))))
          (.split 9
            (.split 6
              (.packing [(6, 1), (3, 3), (6, 3), (2, 7), (13, 3)])
              (.packing [(2, 7), (12, 1), (3, 2), (16, 3)]))
            (.packing [(5, 1), (12, 1), (16, 3), (0, 1)]))))))

theorem branch24 : Branch 29 17 [16, 8, 12] [17, 10, 18] :=
  ofVerified part24 (by decide +kernel)

private def part25 : Certificate :=
  (.split 0
    (.conflict 0 4)
    (.split 6
      (.packing [(2, 2), (3, 1), (6, 1), (4, 8), (11, 1), (1, 7), (23, 1)])
      (.split 20
        (.packing [(4, 8), (2, 6), (19, 1), (23, 1), (1, 2), (9, 2)])
        (.split 5
          (.packing [(2, 1), (5, 3), (5, 7), (1, 4), (21, 1)])
          (.packing [(1, 1), (11, 1), (21, 1), (25, 1)])))))

theorem branch25 : Branch 29 17 [4, 8, 12] [16, 17, 10, 18] :=
  ofVerified part25 (by decide +kernel)

private def part26 : Certificate :=
  (.split 14
    (.split 11
      (.split 5
        (.conflict 5 3)
        (.packing [(11, 1), (2, 6), (6, 3), (0, 7), (3, 8), (22, 1)]))
      (.split 20
        (.split 26
          (.conflict 8 6)
          (.packing [(2, 6), (12, 1), (0, 7), (3, 3), (22, 1)]))
        (.packing [(12, 1), (5, 1), (9, 5), (0, 1), (25, 1)])))
    (.split 9
      (.split 6
        (.packing [(6, 1), (3, 3), (6, 3), (2, 3), (6, 7), (21, 1)])
        (.split 5
          (.packing [(3, 2), (2, 3), (1, 4), (5, 7), (9, 6)])
          (.packing [(9, 6), (7, 2), (22, 2), (0, 1)])))
      (.split 5
        (.packing [(5, 1), (2, 3), (5, 7), (1, 7), (21, 2)])
        (.split 22
          (.packing [(1, 7), (21, 1), (19, 3), (6, 7)])
          (.packing [(0, 1), (23, 1), (7, 4)])))))

theorem branch26 : Branch 29 17 [8, 12] [4, 16, 17, 10, 18] :=
  ofVerified part26 (by decide +kernel)

private def part27 : Certificate :=
  (.split 6
    (.split 3
      (.conflict 3 3)
      (.split 15
        (.conflict 6 3)
        (.packing [(5, 7), (1, 5), (0, 2), (6, 7), (7, 7), (22, 1)])))
    (.split 13
      (.split 11
        (.packing [(11, 1), (7, 2), (9, 2), (1, 4), (13, 3), (4, 8), (23, 1)])
        (.split 14
          (.packing [(12, 1), (1, 4), (4, 5), (12, 4), (0, 7), (25, 1)])
          (.packing [(1, 4), (13, 3), (3, 6), (4, 8), (23, 1)])))
      (.split 19
        (.packing [(4, 5), (5, 7), (7, 4), (19, 3), (12, 4), (0, 1)])
        (.split 21
          (.split 15
            (.packing [(3, 6), (9, 6), (5, 2), (21, 1), (4, 8)])
            (.packing [(5, 2), (4, 8), (21, 2), (0, 1)]))
          (.packing [(2, 7), (5, 2), (4, 8), (24, 1)])))))

theorem branch27 : Branch 29 17 [9, 12] [8, 17, 10, 18] :=
  ofVerified part27 (by decide +kernel)

private def part28 : Certificate :=
  (.split 19
    (.split 26
      (.split 5
        (.conflict 5 7)
        (.split 25
          (.split 22
            (.packing [(16, 3), (19, 3), (19, 1), (22, 1), (7, 6), (3, 8)])
            (.packing [(23, 1), (25, 1), (7, 6), (11, 5), (0, 1)]))
          (.split 11
            (.packing [(11, 1), (7, 4), (11, 5), (3, 8), (20, 2)])
            (.split 20
              (.packing [(19, 1), (12, 4), (4, 8), (12, 1)])
              (.packing [(12, 1), (22, 2), (0, 1)])))))
      (.split 13
        (.packing [(11, 1), (13, 3), (1, 6), (19, 2), (6, 7), (2, 1)])
        (.split 23
          (.packing [(19, 2), (11, 4), (12, 4), (0, 1), (4, 1)])
          (.packing [(16, 3), (3, 8), (4, 8), (0, 7)]))))
    (.split 20
      (.split 24
        (.packing [(12, 4), (20, 2), (4, 8), (11, 1), (0, 1), (21, 2)])
        (.split 4
          (.packing [(4, 8), (1, 1), (4, 1), (11, 1), (20, 1)])
          (.packing [(11, 1), (20, 1), (0, 1), (25, 1)])))
      (.packing [(11, 1), (0, 1), (4, 1), (21, 1), (25, 1)])))

theorem branch28 : Branch 29 17 [12] [9, 8, 17, 10, 18] :=
  ofVerified part28 (by decide +kernel)

private def part29 : Certificate :=
  (.conflict 13 3)

theorem branch29 : Branch 29 17 [22, 16, 13, 19] [12] :=
  ofVerified part29 (by decide +kernel)

private def part30 : Certificate :=
  (.conflict 10 3)

theorem branch30 : Branch 29 17 [10, 16, 13, 19] [22, 12] :=
  ofVerified part30 (by decide +kernel)

private def part31 : Certificate :=
  (.split 15
    (.conflict 13 2)
    (.split 18
      (.conflict 16 1)
      (.split 21
        (.packing [(17, 2), (9, 4), (13, 4), (6, 5), (1, 6), (16, 4), (2, 1)])
        (.split 9
          (.packing [(5, 4), (7, 2), (4, 5), (2, 7), (1, 8), (0, 3)])
          (.split 7
            (.packing [(1, 6), (7, 6), (4, 1), (8, 3), (17, 3)])
            (.split 20
              (.packing [(11, 3), (17, 3), (16, 4), (6, 7)])
              (.packing [(8, 3), (0, 1), (23, 1)])))))))

theorem branch31 : Branch 29 17 [17, 16, 13, 19] [10, 22, 12] :=
  ofVerified part31 (by decide +kernel)

private def part32 : Certificate :=
  (.split 7
    (.split 1
      (.conflict 1 6)
      (.split 25
        (.conflict 7 6)
        (.split 11
          (.packing [(7, 2), (7, 4), (6, 5), (3, 8), (14, 2), (2, 3)])
          (.packing [(13, 1), (4, 1), (18, 1), (2, 7), (0, 8)]))))
    (.split 14
      (.split 15
        (.conflict 13 1)
        (.split 9
          (.packing [(4, 5), (9, 5), (14, 2), (1, 4), (2, 7), (0, 3)])
          (.split 20
            (.packing [(14, 2), (16, 4), (2, 6), (6, 7), (19, 2)])
            (.packing [(11, 5), (13, 5), (0, 8), (1, 1)]))))
      (.split 11
        (.packing [(9, 2), (1, 5), (11, 5), (3, 8), (2, 3), (16, 4)])
        (.split 23
          (.packing [(19, 2), (15, 4), (8, 5), (2, 7), (16, 4)])
          (.packing [(18, 1), (1, 4), (0, 8), (25, 1)])))))

theorem branch32 : Branch 29 17 [16, 13, 19] [17, 10, 22, 12] :=
  ofVerified part32 (by decide +kernel)

private def part33 : Certificate :=
  (.split 1
    (.conflict 1 6)
    (.split 25
      (.conflict 7 6)
      (.split 11
        (.packing [(7, 2), (7, 4), (4, 3), (3, 8), (5, 1), (17, 1), (0, 7), (22, 2)])
        (.split 17
          (.split 15
            (.conflict 13 2)
            (.split 9
              (.packing [(5, 4), (9, 4), (6, 1), (17, 1), (4, 3), (9, 5)])
              (.packing [(17, 1), (17, 2), (4, 3), (5, 1), (22, 2)])))
          (.split 4
            (.packing [(4, 3), (4, 1), (4, 5), (18, 1), (15, 4), (22, 2)])
            (.split 18
              (.packing [(18, 1), (3, 5), (13, 5), (6, 4), (0, 9)])
              (.packing [(5, 1), (19, 1), (15, 4), (9, 5)])))))))

theorem branch33 : Branch 29 17 [7, 13, 19] [16, 12] :=
  ofVerified part33 (by decide +kernel)

private def part34 : Certificate :=
  (.split 15
    (.conflict 13 2)
    (.split 21
      (.split 23
        (.conflict 17 2)
        (.split 9
          (.conflict 9 4)
          (.split 25
            (.conflict 13 4)
            (.split 20
              (.packing [(17, 1), (19, 1), (11, 3), (6, 7), (3, 7)])
              (.packing [(8, 3), (18, 3), (1, 9), (2, 1)])))))
      (.split 20
        (.packing [(17, 1), (11, 3), (17, 3), (5, 4), (6, 7), (19, 3), (3, 7)])
        (.split 9
          (.packing [(5, 4), (4, 5), (1, 8), (8, 1), (0, 3), (13, 5)])
          (.split 18
            (.split 8
              (.packing [(3, 5), (8, 5), (8, 3), (2, 2), (19, 3)])
              (.packing [(13, 5), (6, 4), (4, 7), (0, 1)]))
            (.packing [(8, 3), (19, 3), (3, 7), (0, 2)]))))))

theorem branch34 : Branch 29 17 [17, 13, 19] [7, 16, 12] :=
  ofVerified part34 (by decide +kernel)

private def part35 : Certificate :=
  (.split 8
    (.conflict 8 5)
    (.split 28
      (.conflict 13 5)
      (.split 21
        (.packing [(18, 1), (19, 2), (21, 1), (11, 4), (1, 4), (6, 4)])
        (.packing [(11, 4), (22, 1), (0, 9), (2, 8), (3, 1)]))))

theorem branch35 : Branch 29 17 [18, 23, 13, 19] [17, 7, 16, 12] :=
  ofVerified part35 (by decide +kernel)

end FourTermInterval.SmallBank.Certified29
