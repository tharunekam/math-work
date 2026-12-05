import SmallBankBranches

namespace FourTermInterval.SmallBank.Certified29

open Packing

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def part0 : Certificate :=
  (.conflict 9 3)

theorem branch0 : Branch 29 17 [9, 15, 18, 12] [] :=
  ofVerified part0 (by decide +kernel)

private def part1 : Certificate :=
  (.conflict 12 3)

theorem branch1 : Branch 29 17 [21, 15, 18, 12] [9] :=
  ofVerified part1 (by decide +kernel)

private def part2 : Certificate :=
  (.split 14
    (.conflict 12 2)
    (.split 17
      (.conflict 15 1)
      (.split 20
        (.packing [(16, 2), (8, 4), (12, 4), (5, 5), (0, 6), (4, 8), (3, 4), (15, 4)])
        (.split 6
          (.packing [(0, 6), (6, 6), (6, 2), (1, 5), (3, 1), (13, 3), (25, 1)])
          (.split 8
            (.packing [(4, 4), (3, 5), (1, 7), (0, 8), (2, 3), (15, 4)])
            (.split 19
              (.packing [(10, 3), (16, 3), (7, 4), (15, 4), (5, 7)])
              (.packing [(0, 5), (13, 5), (3, 4), (24, 1)])))))))

theorem branch2 : Branch 29 17 [16, 15, 18, 12] [21, 9] :=
  ofVerified part2 (by decide +kernel)

private def part3 : Certificate :=
  (.split 0
    (.conflict 0 6)
    (.split 24
      (.conflict 6 6)
      (.split 10
        (.packing [(6, 2), (6, 4), (10, 1), (5, 5), (2, 8), (1, 3), (15, 4)])
        (.split 13
          (.packing [(12, 1), (11, 2), (3, 5), (13, 5), (6, 7), (4, 1)])
          (.split 7
            (.packing [(4, 1), (3, 4), (2, 5), (14, 4), (15, 4)])
            (.split 4
              (.packing [(3, 1), (2, 2), (4, 7), (4, 8)])
              (.packing [(17, 1), (14, 4), (2, 3)])))))))

theorem branch3 : Branch 29 17 [6, 15, 18, 12] [16, 21, 9] :=
  ofVerified part3 (by decide +kernel)

private def part4 : Certificate :=
  (.split 13
    (.split 14
      (.conflict 12 1)
      (.split 11
        (.packing [(10, 1), (11, 2), (3, 4), (11, 4), (4, 7), (18, 2), (2, 3)])
        (.split 8
          (.packing [(3, 5), (8, 5), (13, 2), (0, 4), (1, 7), (5, 5)])
          (.packing [(13, 2), (13, 5), (18, 2), (4, 3), (0, 1)]))))
    (.split 22
      (.packing [(7, 5), (14, 4), (1, 7), (18, 2), (15, 4), (4, 7), (0, 5)])
      (.split 10
        (.packing [(8, 2), (0, 5), (10, 5), (2, 8), (1, 3), (11, 4)])
        (.split 11
          (.packing [(3, 4), (11, 4), (4, 7), (2, 3), (11, 3)])
          (.packing [(17, 1), (0, 4), (23, 1), (1, 2)])))))

theorem branch4 : Branch 29 17 [15, 18, 12] [6, 16, 21, 9] :=
  ofVerified part4 (by decide +kernel)

private def part5 : Certificate :=
  (.conflict 12 2)

theorem branch5 : Branch 29 17 [14, 16, 18, 12] [15] :=
  ofVerified part5 (by decide +kernel)

private def part6 : Certificate :=
  (.split 24
    (.conflict 12 4)
    (.split 8
      (.conflict 8 4)
      (.split 22
        (.conflict 16 2)
        (.split 19
          (.packing [(16, 1), (18, 1), (10, 3), (0, 6), (5, 7), (4, 8), (2, 7)])
          (.split 6
            (.packing [(0, 6), (3, 3), (1, 5), (6, 7), (4, 8), (17, 3)])
            (.packing [(4, 8), (0, 9), (17, 3), (10, 1), (1, 2)]))))))

theorem branch6 : Branch 29 17 [20, 16, 18, 12] [14, 15] :=
  ofVerified part6 (by decide +kernel)

private def part7 : Certificate :=
  (.split 0
    (.conflict 0 6)
    (.split 24
      (.conflict 6 6)
      (.split 8
        (.packing [(6, 2), (4, 4), (5, 1), (16, 1), (3, 3), (1, 5), (8, 5)])
        (.packing [(16, 1), (3, 3), (1, 5), (4, 1), (13, 5), (2, 8)]))))

theorem branch7 : Branch 29 17 [6, 16, 18, 12] [20, 14, 15] :=
  ofVerified part7 (by decide +kernel)

private def part8 : Certificate :=
  (.split 19
    (.split 17
      (.conflict 16 1)
      (.split 13
        (.packing [(10, 3), (13, 3), (4, 4), (13, 5), (1, 6), (5, 7), (18, 3)])
        (.packing [(16, 3), (4, 4), (5, 7), (9, 1), (18, 3), (0, 1)])))
    (.split 8
      (.split 4
        (.conflict 4 4)
        (.split 13
          (.packing [(3, 5), (8, 5), (10, 1), (0, 8), (1, 4), (13, 4)])
          (.split 24
            (.packing [(0, 8), (18, 3), (7, 1), (22, 1), (2, 3)])
            (.split 9
              (.packing [(7, 1), (2, 7), (0, 9), (11, 5)])
              (.packing [(2, 3), (7, 5), (25, 1)])))))
      (.split 10
        (.split 13
          (.packing [(10, 1), (7, 3), (13, 5), (4, 6), (2, 8), (18, 3)])
          (.packing [(9, 1), (4, 6), (2, 8), (18, 3), (1, 2)]))
        (.split 17
          (.split 7
            (.packing [(2, 5), (7, 5), (1, 2), (7, 2), (18, 3)])
            (.packing [(12, 5), (5, 4), (11, 5), (0, 1)]))
          (.packing [(18, 3), (13, 5), (4, 7), (0, 1)])))))

theorem branch8 : Branch 29 17 [16, 18, 12] [6, 20, 14, 15] :=
  ofVerified part8 (by decide +kernel)

private def part9 : Certificate :=
  (.split 0
    (.conflict 0 6)
    (.split 24
      (.conflict 6 6)
      (.split 10
        (.packing [(6, 4), (6, 2), (3, 3), (10, 1), (2, 8), (1, 9), (12, 5), (4, 1)])
        (.split 3
          (.split 9
            (.conflict 3 3)
            (.split 4
              (.packing [(3, 1), (1, 1), (3, 5), (4, 7), (4, 8), (14, 4)])
              (.packing [(3, 5), (17, 1), (1, 2), (14, 4), (21, 2)])))
          (.split 17
            (.split 7
              (.packing [(2, 5), (7, 5), (4, 1), (6, 1), (17, 1), (11, 1)])
              (.packing [(17, 1), (12, 5), (11, 1), (2, 2), (1, 8)]))
            (.packing [(18, 1), (5, 1), (4, 7), (13, 5), (14, 4)]))))))

theorem branch9 : Branch 29 17 [6, 18, 12] [16, 15] :=
  ofVerified part9 (by decide +kernel)

private def part10 : Certificate :=
  (.split 11
    (.split 10
      (.conflict 10 1)
      (.split 14
        (.conflict 11 1)
        (.split 23
          (.packing [(8, 5), (13, 5), (7, 2), (5, 6), (4, 7), (18, 1), (0, 1)])
          (.split 7
            (.packing [(7, 2), (2, 5), (3, 5), (1, 6), (4, 7), (18, 2)])
            (.packing [(3, 5), (4, 7), (17, 1), (18, 3), (1, 4)])))))
    (.split 8
      (.packing [(8, 5), (3, 5), (0, 4), (8, 2), (2, 5), (18, 3), (1, 4), (19, 3)])
      (.split 17
        (.packing [(17, 1), (5, 4), (13, 4), (2, 5), (12, 5), (13, 5), (3, 7)])
        (.split 28
          (.packing [(13, 5), (4, 8), (19, 3), (18, 3), (2, 8), (1, 4)])
          (.split 19
            (.packing [(18, 1), (1, 6), (5, 7), (10, 4), (0, 9)])
            (.packing [(18, 2), (4, 3), (1, 4), (21, 2)]))))))

theorem branch10 : Branch 29 17 [13, 18, 12] [6, 16, 15] :=
  ofVerified part10 (by decide +kernel)

private def part11 : Certificate :=
  (.split 22
    (.split 17
      (.split 7
        (.conflict 7 5)
        (.packing [(12, 5), (17, 1), (14, 4), (3, 7), (5, 6), (0, 4), (1, 8)]))
      (.split 14
        (.packing [(10, 4), (14, 4), (18, 2), (5, 3), (19, 3), (0, 7), (1, 1)])
        (.split 24
          (.packing [(18, 2), (21, 1), (22, 2), (9, 1), (0, 4), (1, 2)])
          (.packing [(9, 1), (18, 1), (0, 4), (25, 1), (1, 2)]))))
    (.split 19
      (.packing [(5, 7), (17, 1), (1, 9), (3, 8), (9, 5), (19, 2), (0, 4)])
      (.split 10
        (.split 8
          (.packing [(8, 2), (7, 1), (0, 4), (2, 8), (18, 3), (5, 6)])
          (.packing [(9, 1), (2, 8), (1, 3), (18, 3), (14, 3)]))
        (.split 4
          (.packing [(0, 4), (4, 7), (4, 8), (1, 1), (18, 3)])
          (.split 27
            (.packing [(18, 3), (0, 9), (25, 1), (2, 5)])
            (.packing [(2, 5), (23, 1), (5, 3)]))))))

theorem branch11 : Branch 29 17 [18, 12] [13, 6, 16, 15] :=
  ofVerified part11 (by decide +kernel)

private def part12 : Certificate :=
  (.conflict 8 2)

theorem branch12 : Branch 29 17 [14, 8, 10, 12] [18] :=
  ofVerified part12 (by decide +kernel)

private def part13 : Certificate :=
  (.conflict 6 2)

theorem branch13 : Branch 29 17 [6, 8, 10, 12] [14, 18] :=
  ofVerified part13 (by decide +kernel)

private def part14 : Certificate :=
  (.packing [(8, 1), (10, 1), (2, 3), (0, 4), (8, 4), (3, 4), (12, 5), (1, 9), (23, 1)])

theorem branch14 : Branch 29 17 [11, 8, 10, 12] [6, 14, 18] :=
  ofVerified part14 (by decide +kernel)

private def part15 : Certificate :=
  (.split 4
    (.conflict 4 4)
    (.split 20
      (.conflict 8 4)
      (.split 7
        (.packing [(7, 1), (7, 3), (2, 5), (10, 6), (0, 8), (1, 2)])
        (.split 19
          (.packing [(10, 3), (16, 3), (5, 7), (0, 8), (1, 9)])
          (.packing [(10, 6), (0, 8), (2, 7), (13, 4)])))))

theorem branch15 : Branch 29 17 [16, 8, 10, 12] [11, 6, 14, 18] :=
  ofVerified part15 (by decide +kernel)

end FourTermInterval.SmallBank.Certified29
