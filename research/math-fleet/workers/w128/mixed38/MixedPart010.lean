import MixedCheck

namespace FourTermInterval.Mixed38

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part133 : Cert := (.split 19 (.split 28 (.split 26 (.split 24 (.pack .left [(22,2),(24,2),(9,5),(5,7),(1,9),(23,1),(26,1),(4,8)]) (.pack .right [(10,9),(12,7),(19,3),(12,8),(26,2),(26,1),(14,7)])) (.pack .core [(19,3),(9,5),(27,1),(7,8)])) (.split 26 (.split 5 (.conflict 5 7) (.split 33 (.conflict 12 7) (.split 24 (.pack .core [(9,5),(23,1),(20,2),(21,3)]) (.split 23 (.pack .left [(19,2),(20,3),(15,4),(4,5),(0,1)]) (.pack .left [(4,5),(19,1),(0,1),(25,2)]))))) (.pack .core [(9,5),(19,1),(15,4)]))) (.split 20 (.split 15 (.pack .left [(5,5),(10,5),(3,6),(4,8),(0,10),(20,2),(7,8)]) (.pack .core [(20,1),(24,1),(28,1)])) (.pack .core [(9,6),(22,1),(28,1)])))

theorem branch133 : Branch [9, 10, 12] [17, 6, 11, 16, 13, 8, 18] :=
  sound part133 _ _ (by decide +kernel)

private def part134 : Cert := (.split 26 (.split 24 (.pack .left [(20,2),(24,2),(5,7),(4,8),(1,9),(23,1),(26,1),(3,7),(2,4),(7,4)]) (.pack .left [(5,7),(4,8),(1,9),(19,1),(25,1),(17,3),(0,10),(2,4),(7,4)])) (.pack .left [(4,8),(1,9),(19,3),(5,5),(0,10),(3,7),(2,9),(19,4),(7,7)]))

theorem branch134 : Branch [19, 28, 20, 10, 12] [9, 16, 13, 8, 18] :=
  sound part134 _ _ (by decide +kernel)

private def part135 : Cert := (.split 25 (.split 15 (.conflict 10 5) (.split 26 (.pack .left [(25,1),(24,2),(4,8),(0,10),(28,1),(17,3),(3,9),(2,4)]) (.pack .left [(0,10),(4,8),(3,9),(22,3),(27,1),(2,4),(5,6)]))) (.split 24 (.pack .left [(24,2),(4,8),(0,10),(27,1),(5,5),(3,7),(20,1),(2,4)]) (.split 29 (.pack .left [(27,1),(28,1),(4,8),(0,10),(20,3),(5,5),(2,9)]) (.split 36 (.conflict 12 8) (.pack .left [(4,8),(0,10),(5,5),(3,9),(2,4),(17,3)])))))

theorem branch135 : Branch [30, 28, 20, 10, 12] [19, 9, 16, 13, 8, 18] :=
  sound part135 _ _ (by decide +kernel)

private def part136 : Cert := (.split 36 (.conflict 12 8) (.split 4 (.conflict 4 8) (.split 15 (.split 25 (.conflict 10 5) (.split 5 (.conflict 5 5) (.split 24 (.split 17 (.pack .left [(3,7),(10,7),(20,2),(11,3),(2,5)]) (.pack .right [(20,4),(20,2),(6,9),(28,3),(7,7)])) (.pack .left [(20,1),(26,1),(11,3),(0,1)])))) (.split 17 (.pack .left [(11,3),(17,3),(2,5),(12,5),(3,7),(17,4)]) (.pack .core [(20,3),(7,7),(22,3)])))))

theorem branch136 : Branch [28, 20, 10, 12] [30, 19, 9, 16, 13, 8, 18] :=
  sound part136 _ _ (by decide +kernel)

private def part137 : Cert := (.split 25 (.conflict 10 5) (.split 5 (.conflict 5 5) (.split 17 (.pack .left [(15,2),(11,3),(17,3),(2,5),(12,5),(3,7),(0,10)]) (.split 23 (.pack .left [(20,1),(20,3),(11,4),(7,8),(0,10),(2,4)]) (.split 30 (.pack .left [(0,10),(3,9),(20,2),(1,3),(2,4)]) (.pack .core [(7,4),(20,2)]))))))

theorem branch137 : Branch [15, 20, 10, 12] [28, 9, 16, 13, 8, 18] :=
  sound part137 _ _ (by decide +kernel)

private def part138 : Cert := (.split 17 (.pack .left [(0,10),(11,3),(10,7),(12,5),(2,5),(17,3),(17,4),(3,1)]) (.split 30 (.split 0 (.conflict 0 10) (.split 21 (.pack .left [(3,9),(19,1),(21,3),(1,3),(20,3),(2,4)]) (.split 26 (.pack .left [(20,2),(20,3),(5,7),(1,3),(2,4)]) (.pack .left [(1,3),(2,4),(22,1),(3,8)])))) (.split 26 (.split 19 (.pack .left [(5,7),(19,1),(20,3),(24,1),(1,3),(2,4)]) (.pack .core [(20,2),(20,3)])) (.pack .core [(19,1),(23,2)]))))

theorem branch138 : Branch [20, 10, 12] [15, 28, 9, 16, 13, 8, 18] :=
  sound part138 _ _ (by decide +kernel)

private def part139 : Cert := (.split 26 (.split 27 (.pack .left [(26,1),(1,9),(5,7),(25,1),(3,8),(22,2),(15,4),(7,7),(0,2)]) (.split 24 (.pack .left [(22,2),(24,2),(5,7),(1,9),(23,1),(14,5),(3,7),(7,4)]) (.pack .core [(19,3),(17,2),(28,1),(7,4)]))) (.split 37 (.conflict 10 9) (.split 1 (.conflict 1 9) (.split 22 (.pack .core [(19,3),(12,5),(7,7),(11,4),(28,1)]) (.split 21 (.pack .core [(15,2),(19,2),(7,7),(27,1)]) (.pack .core [(27,1),(7,4),(10,7)]))))))

theorem branch139 : Branch [28, 19, 10, 12] [20, 9, 16, 13, 8, 18] :=
  sound part139 _ _ (by decide +kernel)

private def part140 : Cert := (.split 26 (.split 33 (.conflict 12 7) (.split 5 (.conflict 5 7) (.split 23 (.pack .core [(23,1),(17,2),(11,4),(19,4),(6,8)]) (.split 17 (.split 24 (.pack .left [(3,7),(10,7),(24,1),(15,2),(2,5),(14,5)]) (.pack .core [(15,2),(7,5),(25,2)])) (.pack .core [(24,1),(7,4),(6,8)]))))) (.split 23 (.pack .core [(17,2),(11,4),(19,4),(22,1)]) (.pack .core [(12,5),(7,4),(14,5)])))

theorem branch140 : Branch [19, 10, 12] [28, 20, 9, 16, 13, 8, 18] :=
  sound part140 _ _ (by decide +kernel)

private def part141 : Cert := (.split 22 (.pack .core [(7,5),(12,5),(10,7),(17,4),(6,8)]) (.split 24 (.split 31 (.conflict 10 7) (.pack .core [(24,1),(11,6),(7,7)])) (.split 7 (.split 2 (.conflict 2 5) (.split 27 (.split 37 (.conflict 7 10) (.split 29 (.pack .left [(26,1),(23,2),(1,3),(3,4),(0,7)]) (.pack .left [(1,3),(25,1),(3,4),(0,7)]))) (.pack .core [(17,4),(7,8)]))) (.split 29 (.pack .left [(17,4),(11,6),(26,1),(2,4),(0,5)]) (.pack .left [(2,4),(0,5),(3,9),(25,1)])))))

theorem branch141 : Branch [17, 10, 12] [19, 20, 9, 16, 13, 8, 18] :=
  sound part141 _ _ (by decide +kernel)

private def part142 : Cert := (.split 30 (.split 21 (.split 3 (.conflict 3 9) (.split 27 (.pack .left [(21,3),(27,1),(21,2),(1,3),(2,4),(0,5)]) (.pack .left [(21,1),(28,1),(1,3),(2,4),(0,5)]))) (.pack .core [(27,1),(6,8),(23,1)])) (.split 23 (.pack .core [(21,1),(23,2),(7,8)]) (.pack .core [(24,1),(7,7)])))

theorem branch142 : Branch [10, 12] [17, 19, 20, 9, 16, 13, 8, 18] :=
  sound part142 _ _ (by decide +kernel)

private def part143 : Cert := (.conflict 12 5)

theorem branch143 : Branch [27, 22, 17, 12] [10, 18] :=
  sound part143 _ _ (by decide +kernel)

private def part144 : Cert := (.conflict 7 5)

theorem branch144 : Branch [7, 22, 17, 12] [27, 10, 18] :=
  sound part144 _ _ (by decide +kernel)

private def part145 : Cert := (.conflict 20 1)

theorem branch145 : Branch [21, 20, 23, 22, 17, 12] [7, 27, 10, 18] :=
  sound part145 _ _ (by decide +kernel)

private def part146 : Cert := (.conflict 17 3)

theorem branch146 : Branch [26, 20, 23, 22, 17, 12] [21, 7, 27, 10, 18] :=
  sound part146 _ _ (by decide +kernel)

private def part147 : Cert := (.conflict 14 3)

theorem branch147 : Branch [14, 20, 23, 22, 17, 12] [26, 21, 7, 27, 10, 18] :=
  sound part147 _ _ (by decide +kernel)

end FourTermInterval.Mixed38
