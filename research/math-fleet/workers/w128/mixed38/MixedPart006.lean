import MixedCheck

namespace FourTermInterval.Mixed38

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part85 : Cert := (.split 9 (.conflict 8 1) (.split 13 (.conflict 10 1) (.split 4 (.conflict 4 4) (.split 24 (.split 0 (.conflict 0 8) (.split 17 (.pack .left [(3,7),(10,7),(2,3),(11,5),(11,6),(7,4)]) (.pack .left [(2,3),(11,5),(3,4),(1,9),(23,2)]))) (.split 26 (.pack .core [(11,5),(25,1),(7,4),(11,6)]) (.split 19 (.pack .left [(2,3),(7,4),(3,8),(1,9),(17,2)]) (.pack .left [(2,3),(3,4),(11,6),(1,10)])))))))

theorem branch85 : Branch [11, 16, 8, 10, 12] [22, 20, 6, 14, 18] :=
  sound part85 _ _ (by decide +kernel)

private def part86 : Cert := (.conflict 4 4)

theorem branch86 : Branch [4, 16, 8, 10, 12] [11, 22, 20, 6, 14, 18] :=
  sound part86 _ _ (by decide +kernel)

private def part87 : Cert := (.conflict 0 8)

theorem branch87 : Branch [0, 24, 16, 8, 10, 12] [4, 11, 22, 20, 6, 14, 18] :=
  sound part87 _ _ (by decide +kernel)

private def part88 : Cert := (.conflict 8 8)

theorem branch88 : Branch [32, 24, 16, 8, 10, 12] [0, 4, 11, 22, 20, 6, 14, 18] :=
  sound part88 _ _ (by decide +kernel)

private def part89 : Cert := (.split 17 (.split 31 (.conflict 10 7) (.split 7 (.pack .left [(7,1),(7,3),(2,5),(3,7),(23,1),(15,2)]) (.split 19 (.pack .left [(10,3),(3,7),(15,2),(5,7),(1,9)]) (.pack .left [(3,7),(23,1),(21,3),(5,4)])))) (.split 13 (.split 19 (.conflict 10 3) (.split 7 (.conflict 7 3) (.split 23 (.split 30 (.pack .left [(9,7),(23,1),(21,3),(28,1)]) (.pack .left [(23,1),(2,7),(5,8)])) (.pack .left [(24,1),(1,4),(3,9)])))) (.split 9 (.pack .left [(7,1),(2,7),(24,1),(3,6),(1,9)]) (.split 26 (.pack .left [(23,1),(24,2),(16,5),(5,7)]) (.pack .left [(21,3),(1,9),(7,8)])))))

theorem branch89 : Branch [24, 16, 8, 10, 12] [32, 0, 4, 11, 22, 20, 6, 14, 18] :=
  sound part89 _ _ (by decide +kernel)

private def part90 : Cert := (.split 7 (.pack .left [(7,1),(7,3),(2,5),(0,5),(1,9),(3,9),(23,2)]) (.split 19 (.split 13 (.conflict 10 3) (.split 26 (.pack .core [(16,5),(25,1),(9,7)]) (.pack .left [(1,9),(3,9),(0,5),(2,7)]))) (.split 23 (.pack .core [(9,7),(23,2),(16,5)]) (.pack .left [(0,5),(16,5),(27,1),(1,8)]))))

theorem branch90 : Branch [16, 8, 10, 12] [24, 4, 11, 22, 20, 6, 14, 18] :=
  sound part90 _ _ (by decide +kernel)

private def part91 : Cert := (.conflict 8 1)

theorem branch91 : Branch [9, 11, 8, 10, 12] [16, 6, 14, 18] :=
  sound part91 _ _ (by decide +kernel)

private def part92 : Cert := (.conflict 10 1)

theorem branch92 : Branch [13, 11, 8, 10, 12] [9, 16, 6, 14, 18] :=
  sound part92 _ _ (by decide +kernel)

private def part93 : Cert := (.split 15 (.pack .left [(7,4),(11,4),(15,2),(2,3),(0,4),(10,5),(1,7),(3,8),(28,1)]) (.split 28 (.split 26 (.pack .left [(5,7),(1,9),(3,8),(19,3),(0,4),(24,2),(2,9),(17,2)]) (.pack .left [(1,9),(2,3),(19,3),(0,4),(3,8),(28,1),(17,2)])) (.split 27 (.pack .left [(3,8),(5,7),(0,4),(12,5),(19,4),(21,3),(2,9)]) (.split 26 (.split 5 (.conflict 5 7) (.split 33 (.conflict 12 7) (.split 17 (.pack .core [(17,2),(7,5),(10,7)]) (.pack .core [(19,1),(23,1)])))) (.pack .core [(19,1),(11,6)])))))

theorem branch93 : Branch [19, 11, 8, 10, 12] [13, 9, 16, 6, 14, 18] :=
  sound part93 _ _ (by decide +kernel)

private def part94 : Cert := (.split 17 (.split 22 (.pack .left [(7,5),(12,5),(2,3),(0,4),(11,6),(1,7),(3,7),(22,3)]) (.split 23 (.pack .left [(5,6),(11,6),(17,3),(0,4),(2,5),(3,7),(21,2)]) (.split 24 (.pack .left [(3,7),(10,7),(0,4),(2,3),(24,2),(17,4)]) (.pack .left [(2,3),(0,4),(10,5),(3,9),(26,1)])))) (.split 20 (.split 15 (.pack .left [(5,5),(10,5),(0,4),(3,4),(1,7),(2,9),(24,2)]) (.pack .core [(20,1),(24,1),(28,1)])) (.pack .left [(2,3),(0,4),(3,4),(1,10),(22,1),(26,1)])))

theorem branch94 : Branch [11, 8, 10, 12] [19, 13, 9, 16, 6, 14, 18] :=
  sound part94 _ _ (by decide +kernel)

private def part95 : Cert := (.conflict 7 1)

theorem branch95 : Branch [9, 7, 8, 10, 12] [11, 16, 6, 14, 18] :=
  sound part95 _ _ (by decide +kernel)

private def part96 : Cert := (.split 22 (.conflict 7 5) (.split 2 (.conflict 2 5) (.split 24 (.pack .left [(10,7),(3,7),(0,4),(1,9),(5,5),(23,1),(21,3)]) (.split 19 (.pack .left [(13,2),(17,2),(1,3),(5,7),(0,10),(25,2)]) (.pack .left [(1,3),(17,3),(13,4),(0,5),(27,1)])))))

theorem branch96 : Branch [17, 7, 8, 10, 12] [9, 11, 16, 6, 14, 18] :=
  sound part96 _ _ (by decide +kernel)

private def part97 : Cert := (.split 13 (.conflict 4 3) (.split 1 (.conflict 1 3) (.split 0 (.conflict 0 4) (.split 28 (.pack .left [(4,8),(2,1),(25,1),(28,1),(21,1)]) (.split 15 (.pack .left [(5,5),(8,7),(7,8),(3,9)]) (.pack .left [(2,1),(19,1),(23,1)]))))))

theorem branch97 : Branch [4, 7, 8, 10, 12] [17, 9, 11, 16, 6, 14, 18] :=
  sound part97 _ _ (by decide +kernel)

private def part98 : Cert := (.split 19 (.split 28 (.split 25 (.pack .left [(19,3),(7,6),(1,9),(25,1),(19,2),(10,5),(28,1)]) (.split 1 (.conflict 1 9) (.split 26 (.pack .left [(5,7),(26,1),(22,2),(7,8),(3,9)]) (.pack .core [(19,1),(27,1),(7,8)])))) (.split 25 (.pack .left [(7,6),(19,2),(10,5),(5,7),(25,2),(0,1)]) (.split 26 (.split 5 (.conflict 5 7) (.split 33 (.conflict 12 7) (.split 22 (.pack .left [(19,1),(1,6),(8,7),(19,4)]) (.pack .left [(1,6),(20,3),(3,9)])))) (.pack .core [(19,1),(15,4)])))) (.split 15 (.pack .left [(0,5),(10,5),(1,7),(7,8),(3,9),(26,1)]) (.pack .core [(20,1),(24,1),(28,1)])))

theorem branch98 : Branch [7, 8, 10, 12] [4, 17, 9, 11, 16, 6, 14, 18] :=
  sound part98 _ _ (by decide +kernel)

private def part99 : Cert := (.split 19 (.split 25 (.pack .left [(19,3),(10,5),(4,8),(1,9),(25,1),(19,2),(13,6),(0,10),(3,7)]) (.split 26 (.pack .left [(4,8),(5,7),(1,9),(26,1),(0,10),(20,2),(17,3),(3,6)]) (.pack .left [(4,8),(1,9),(19,1),(5,5),(0,10),(19,4),(3,7)]))) (.split 4 (.conflict 4 8) (.split 30 (.pack .left [(0,10),(10,5),(28,1),(24,2),(3,9),(12,5),(1,4)]) (.pack .core [(10,5),(20,1),(26,1),(10,7)]))))

theorem branch99 : Branch [20, 28, 8, 10, 12] [7, 11, 16, 6, 14, 18] :=
  sound part99 _ _ (by decide +kernel)

end FourTermInterval.Mixed38
