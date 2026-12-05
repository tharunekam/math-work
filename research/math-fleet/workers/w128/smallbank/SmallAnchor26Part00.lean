import SmallBankBranches

namespace FourTermInterval.SmallBank.Certified26

open Packing

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def part0 : Certificate :=
  (.conflict 8 2)

theorem branch0 : Branch 26 15 [14, 8, 12, 10] [] :=
  ofVerified part0 (by decide +kernel)

private def part1 : Certificate :=
  (.conflict 6 2)

theorem branch1 : Branch 26 15 [6, 8, 12, 10] [14] :=
  ofVerified part1 (by decide +kernel)

private def part2 : Certificate :=
  (.split 11
    (.conflict 8 1)
    (.split 7
      (.conflict 7 1)
      (.split 16
        (.packing [(4, 4), (8, 4), (9, 3), (10, 3), (2, 7), (0, 8), (1, 8)])
        (.split 15
          (.packing [(9, 3), (0, 4), (5, 5), (3, 6), (1, 7), (13, 2)])
          (.split 13
            (.packing [(0, 4), (1, 4), (9, 4), (3, 5), (22, 1)])
            (.split 4
              (.packing [(0, 4), (1, 1), (17, 1), (21, 1)])
              (.split 17
                (.packing [(3, 7), (1, 8), (17, 1)])
                (.packing [(0, 1), (18, 1)]))))))))

theorem branch2 : Branch 26 15 [9, 8, 12, 10] [6, 14] :=
  ofVerified part2 (by decide +kernel)

private def part3 : Certificate :=
  (.split 4
    (.conflict 4 4)
    (.split 20
      (.conflict 8 4)
      (.split 13
        (.packing [(10, 1), (7, 3), (10, 3), (3, 5), (0, 8), (13, 4)])
        (.split 24
          (.packing [(0, 8), (3, 7), (22, 1), (15, 3), (2, 3)])
          (.split 15
            (.packing [(15, 1), (0, 5), (1, 7), (3, 4)])
            (.split 17
              (.packing [(16, 1), (2, 5), (5, 6)])
              (.packing [(2, 3), (16, 3)])))))))

theorem branch3 : Branch 26 15 [16, 8, 12, 10] [9, 6, 14] :=
  ofVerified part3 (by decide +kernel)

private def part4 : Certificate :=
  (.split 13
    (.split 11
      (.conflict 10 1)
      (.split 18
        (.split 3
          (.conflict 3 5)
          (.split 23
            (.conflict 8 5)
            (.split 15
              (.packing [(12, 3), (13, 2), (4, 3), (0, 5)])
              (.split 4
                (.packing [(4, 3), (0, 4), (17, 1)])
                (.packing [(13, 4), (1, 6)])))))
        (.split 4
          (.packing [(4, 3), (0, 4), (1, 1), (13, 2), (20, 1)])
          (.split 17
            (.packing [(13, 2), (13, 4), (2, 5), (3, 7)])
            (.packing [(0, 5), (1, 6), (20, 1)])))))
    (.split 15
      (.packing [(0, 4), (5, 5), (1, 7), (12, 3), (7, 4), (3, 7)])
      (.split 4
        (.packing [(0, 4), (1, 3), (2, 1), (4, 7), (19, 1)])
        (.split 17
          (.packing [(2, 5), (3, 7), (17, 1), (5, 6)])
          (.packing [(2, 3), (18, 1), (22, 1)])))))

theorem branch4 : Branch 26 15 [8, 12, 10] [16, 9, 6, 14] :=
  ofVerified part4 (by decide +kernel)

private def part5 : Certificate :=
  (.conflict 10 1)

theorem branch5 : Branch 26 15 [13, 11, 12, 10] [8] :=
  ofVerified part5 (by decide +kernel)

private def part6 : Certificate :=
  (.conflict 9 1)

theorem branch6 : Branch 26 15 [9, 11, 12, 10] [13, 8] :=
  ofVerified part6 (by decide +kernel)

private def part7 : Certificate :=
  (.split 14
    (.conflict 10 2)
    (.split 6
      (.packing [(1, 5), (6, 5), (12, 4), (0, 6), (4, 6), (3, 4), (5, 6)])
      (.split 15
        (.packing [(15, 1), (3, 4), (11, 4), (12, 4), (0, 5), (4, 6)])
        (.split 22
          (.packing [(4, 6), (16, 2), (16, 3), (7, 5), (21, 1)])
          (.split 24
            (.packing [(12, 4), (3, 7), (1, 3), (19, 2)])
            (.split 17
              (.packing [(16, 1), (2, 5), (5, 6)])
              (.packing [(1, 3), (18, 1)])))))))

theorem branch7 : Branch 26 15 [16, 11, 12, 10] [9, 13, 8] :=
  ofVerified part7 (by decide +kernel)

private def part8 : Certificate :=
  (.split 15
    (.split 7
      (.packing [(3, 4), (7, 4), (1, 3), (12, 3), (0, 5), (2, 5), (10, 5)])
      (.packing [(12, 3), (11, 4), (0, 5), (10, 5), (2, 4), (3, 7)]))
    (.split 17
      (.split 7
        (.packing [(2, 5), (7, 5), (1, 3), (11, 3), (5, 6), (3, 7)])
        (.split 14
          (.packing [(11, 3), (2, 4), (10, 4), (5, 6), (3, 7)])
          (.packing [(5, 6), (3, 7), (17, 1), (0, 2)])))
      (.split 18
        (.packing [(10, 4), (0, 6), (4, 7), (18, 1), (1, 2)])
        (.split 4
          (.split 1
            (.split 7
              (.conflict 1 3)
              (.split 2
                (.packing [(1, 1), (0, 2), (19, 1)])
                (.packing [(3, 1), (19, 1)])))
            (.split 6
              (.packing [(3, 1), (0, 2), (19, 1)])
              (.packing [(2, 1), (19, 1)])))
          (.packing [(2, 4), (19, 1), (1, 2)])))))

theorem branch8 : Branch 26 15 [11, 12, 10] [16, 9, 13, 8] :=
  ofVerified part8 (by decide +kernel)

private def part9 : Certificate :=
  (.conflict 10 2)

theorem branch9 : Branch 26 15 [14, 16, 12, 10] [11, 8] :=
  ofVerified part9 (by decide +kernel)

private def part10 : Certificate :=
  (.split 13
    (.split 19
      (.conflict 10 3)
      (.split 7
        (.conflict 7 3)
        (.split 9
          (.packing [(3, 3), (9, 3), (1, 4), (9, 4), (12, 4), (4, 6)])
          (.split 20
            (.packing [(12, 4), (16, 2), (5, 5), (13, 4), (0, 1)])
            (.split 4
              (.packing [(4, 6), (1, 1), (0, 6), (13, 4)])
              (.packing [(15, 1), (0, 1), (21, 1)]))))))
    (.split 20
      (.split 24
        (.conflict 12 4)
        (.split 15
          (.packing [(5, 5), (10, 5), (15, 1), (6, 3), (4, 6), (0, 1)])
          (.split 22
            (.packing [(16, 2), (4, 6), (19, 1), (7, 5), (3, 3)])
            (.split 18
              (.packing [(16, 1), (0, 6), (1, 3), (2, 7)])
              (.packing [(1, 3), (3, 3), (17, 2)])))))
      (.split 22
        (.packing [(4, 6), (16, 3), (7, 5), (21, 1), (3, 3), (0, 5)])
        (.split 18
          (.packing [(0, 6), (16, 1), (12, 3), (1, 3), (2, 7)])
          (.packing [(1, 3), (3, 3), (0, 5), (17, 2)])))))

theorem branch10 : Branch 26 15 [16, 12, 10] [14, 11, 8] :=
  ofVerified part10 (by decide +kernel)

private def part11 : Certificate :=
  (.split 18
    (.split 21
      (.conflict 12 3)
      (.split 9
        (.conflict 9 3)
        (.split 6
          (.packing [(6, 4), (0, 6), (6, 6), (5, 5), (13, 2), (1, 3)])
          (.packing [(12, 1), (0, 5), (10, 5), (1, 3), (3, 7)]))))
    (.split 5
      (.packing [(0, 5), (5, 5), (12, 1), (6, 3), (2, 1), (15, 2), (22, 1)])
      (.split 9
        (.split 6
          (.conflict 6 3)
          (.split 21
            (.packing [(3, 6), (12, 1), (15, 2), (10, 5), (21, 1)])
            (.packing [(12, 1), (10, 5), (1, 3), (3, 7)])))
        (.split 13
          (.packing [(12, 1), (13, 2), (4, 3), (10, 5), (0, 1)])
          (.packing [(10, 5), (15, 2), (1, 3), (2, 4)])))))

theorem branch11 : Branch 26 15 [15, 12, 10] [16, 11, 8] :=
  ofVerified part11 (by decide +kernel)

private def part12 : Certificate :=
  (.split 18
    (.split 14
      (.conflict 6 4)
      (.split 24
        (.conflict 6 6)
        (.split 0
          (.conflict 0 6)
          (.split 3
            (.packing [(3, 3), (3, 1), (2, 5), (18, 1)])
            (.split 7
              (.packing [(4, 1), (2, 5), (18, 1)])
              (.packing [(17, 1), (1, 4)]))))))
    (.split 3
      (.packing [(3, 3), (2, 4), (3, 7), (3, 1), (20, 1), (7, 6)])
      (.split 2
        (.packing [(2, 4), (0, 2), (2, 5), (19, 1), (1, 4)])
        (.split 7
          (.packing [(4, 1), (7, 5), (1, 6), (0, 7)])
          (.split 21
            (.split 23
              (.packing [(20, 1), (17, 2), (1, 4)])
              (.packing [(19, 1), (9, 4)]))
            (.packing [(22, 1), (1, 4)]))))))

theorem branch12 : Branch 26 15 [6, 12, 10] [15, 16, 11, 8] :=
  ofVerified part12 (by decide +kernel)

end FourTermInterval.SmallBank.Certified26
