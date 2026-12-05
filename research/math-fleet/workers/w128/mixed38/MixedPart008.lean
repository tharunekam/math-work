import MixedCheck

namespace FourTermInterval.Mixed38

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part110 : Cert := (.split 29 (.split 5 (.conflict 5 8) (.split 37 (.conflict 13 8) (.split 30 (.split 28 (.pack .left [(27,1),(28,1),(7,7),(3,9),(24,2),(0,10)]) (.split 3 (.conflict 3 9) (.split 27 (.pack .left [(21,3),(21,2),(0,7),(6,7)]) (.pack .left [(0,10),(6,8),(23,1)])))) (.split 14 (.pack .left [(0,7),(7,7),(2,4),(20,1),(25,2)]) (.split 23 (.pack .left [(20,3),(21,2),(21,1),(3,3)]) (.pack .left [(25,2),(3,3),(22,2)])))))) (.split 14 (.pack .left [(0,7),(7,7),(2,4),(3,9),(20,1),(1,4)]) (.split 30 (.pack .left [(3,9),(21,3),(0,10),(1,4),(22,3)]) (.pack .core [(20,1),(24,1)]))))

theorem branch110 : Branch [21, 7, 13, 10, 12] [19, 4, 17, 15, 16, 11, 8, 18] :=
  sound part110 _ _ (by decide +kernel)

private def part111 : Cert := (.split 20 (.split 27 (.split 6 (.conflict 6 7) (.split 34 (.conflict 13 7) (.split 28 (.pack .right [(12,8),(25,1),(27,1),(20,4),(23,4)]) (.pack .left [(0,10),(23,2),(3,2),(20,2)])))) (.split 28 (.split 36 (.conflict 12 8) (.split 30 (.pack .left [(0,10),(28,1),(24,2),(1,2),(2,4)]) (.pack .core [(22,3),(20,3)]))) (.pack .left [(0,10),(1,2),(20,2),(2,4)]))) (.split 24 (.split 25 (.pack .left [(22,1),(24,1),(1,2),(2,4),(28,1)]) (.split 28 (.pack .left [(22,2),(27,1),(1,2),(2,4)]) (.pack .core [(6,8)]))) (.pack .core [(25,1),(6,8)])))

theorem branch111 : Branch [7, 13, 10, 12] [21, 19, 4, 17, 15, 16, 11, 8, 18] :=
  sound part111 _ _ (by decide +kernel)

private def part112 : Cert := (.split 21 (.pack .left [(13,4),(9,4),(3,9),(17,2),(5,8),(12,5),(10,7),(4,8),(2,4)]) (.split 24 (.split 31 (.conflict 10 7) (.split 3 (.conflict 3 7) (.pack .left [(5,4),(12,5),(1,9),(2,4),(23,1),(0,10)]))) (.split 27 (.pack .core [(12,5),(6,7),(25,1),(19,4)]) (.pack .core [(17,3),(13,6),(6,8)]))))

theorem branch112 : Branch [17, 13, 10, 12] [7, 15, 16, 11, 8, 18] :=
  sound part112 _ _ (by decide +kernel)

private def part113 : Cert := (.split 19 (.split 25 (.pack .left [(19,3),(13,6),(1,9),(25,1),(19,2),(4,8),(3,3),(14,5)]) (.split 20 (.pack .left [(4,8),(1,9),(19,1),(5,7),(6,7),(0,10),(9,5)]) (.split 26 (.pack .left [(1,9),(5,7),(26,1),(24,2),(2,4),(4,9)]) (.pack .core [(27,1),(9,5)])))) (.split 20 (.split 27 (.pack .core [(6,7),(25,1),(27,1),(20,1)]) (.split 36 (.conflict 12 8) (.split 4 (.conflict 4 8) (.split 30 (.pack .left [(0,10),(28,1),(24,2),(3,9),(1,4)]) (.pack .core [(20,3),(22,3)]))))) (.pack .core [(25,1),(28,1),(21,1)])))

theorem branch113 : Branch [28, 13, 10, 12] [17, 7, 15, 16, 11, 8, 18] :=
  sound part113 _ _ (by decide +kernel)

private def part114 : Cert := (.split 19 (.split 26 (.split 33 (.conflict 12 7) (.split 5 (.conflict 5 7) (.split 25 (.pack .core [(13,6),(24,1),(19,2),(6,8)]) (.pack .core [(19,1),(19,4),(9,5)])))) (.pack .core [(13,6),(19,1),(9,5)])) (.split 21 (.split 29 (.split 37 (.conflict 13 8) (.split 5 (.conflict 5 8) (.split 23 (.pack .left [(21,2),(20,3),(21,1),(3,9),(2,4)]) (.pack .left [(3,9),(25,2),(2,4),(20,2)])))) (.pack .left [(3,9),(20,1),(1,4),(2,4),(24,1)])) (.pack .core [(6,7),(22,1)])))

theorem branch114 : Branch [13, 10, 12] [28, 17, 7, 15, 16, 11, 8, 18] :=
  sound part114 _ _ (by decide +kernel)

private def part115 : Cert := (.conflict 10 2)

theorem branch115 : Branch [14, 16, 10, 12] [13, 8, 18] :=
  sound part115 _ _ (by decide +kernel)

private def part116 : Cert := (.conflict 10 6)

theorem branch116 : Branch [28, 22, 16, 10, 12] [14, 13, 8, 18] :=
  sound part116 _ _ (by decide +kernel)

private def part117 : Cert := (.split 27 (.conflict 12 5) (.split 7 (.conflict 7 5) (.split 24 (.pack .left [(12,4),(4,6),(3,7),(10,7),(9,1),(21,1),(16,3),(0,5)]) (.split 4 (.conflict 4 6) (.split 23 (.pack .core [(17,3),(9,7),(17,2),(11,6)]) (.pack .left [(9,1),(16,3),(16,5),(5,5),(0,1)]))))))

theorem branch117 : Branch [17, 22, 16, 10, 12] [28, 14, 13, 8, 18] :=
  sound part117 _ _ (by decide +kernel)

private def part118 : Cert := (.conflict 4 6)

theorem branch118 : Branch [4, 22, 16, 10, 12] [17, 28, 14, 13, 8, 18] :=
  sound part118 _ _ (by decide +kernel)

private def part119 : Cert := (.split 24 (.conflict 12 4) (.split 15 (.split 25 (.conflict 10 5) (.split 21 (.pack .left [(19,1),(20,1),(5,5),(9,1),(16,5),(3,9)]) (.pack .left [(5,5),(6,3),(0,10),(15,4),(2,9)]))) (.split 21 (.pack .core [(19,1),(20,1),(9,1),(16,5)]) (.pack .left [(9,1),(16,3),(0,10),(20,3),(1,2)]))))

theorem branch119 : Branch [20, 22, 16, 10, 12] [4, 17, 28, 14, 13, 8, 18] :=
  sound part119 _ _ (by decide +kernel)

private def part120 : Cert := (.split 11 (.split 9 (.conflict 9 1) (.split 21 (.pack .left [(6,5),(11,5),(21,1),(16,3),(3,9),(1,10)]) (.split 19 (.pack .left [(16,3),(7,4),(1,5),(5,7),(3,8)]) (.split 6 (.split 1 (.conflict 1 5) (.split 26 (.split 36 (.conflict 6 10) (.pack .core [(24,1),(7,8)])) (.pack .left [(22,1),(3,4)]))) (.pack .core [(22,1)]))))) (.split 25 (.pack .core [(16,3),(22,1),(25,2),(6,3)]) (.split 23 (.pack .core [(21,1),(9,7),(15,4)]) (.pack .core [(6,3),(16,5)]))))

theorem branch120 : Branch [22, 16, 10, 12] [20, 4, 17, 28, 14, 13, 8, 18] :=
  sound part120 _ _ (by decide +kernel)

private def part121 : Cert := (.conflict 12 4)

theorem branch121 : Branch [24, 20, 16, 10, 12] [22, 14, 13, 8, 18] :=
  sound part121 _ _ (by decide +kernel)

end FourTermInterval.Mixed38
