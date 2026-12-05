import MixedCheck

namespace FourTermInterval.Mixed38

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part122 : Cert := (.split 25 (.conflict 10 5) (.split 5 (.conflict 5 5) (.split 9 (.split 6 (.conflict 6 3) (.split 11 (.conflict 9 1) (.split 23 (.pack .left [(2,7),(9,7),(17,3),(15,4),(3,6)]) (.pack .left [(3,6),(4,8),(0,10),(2,5)])))) (.split 28 (.split 19 (.pack .left [(4,8),(1,9),(15,2),(7,4),(15,4),(0,10)]) (.pack .core [(26,1),(6,5),(7,8)])) (.split 23 (.pack .left [(17,3),(11,4),(7,8),(0,10),(1,1)]) (.pack .left [(0,10),(15,2),(1,3),(2,9)]))))))

theorem branch122 : Branch [15, 20, 16, 10, 12] [24, 22, 14, 13, 8, 18] :=
  sound part122 _ _ (by decide +kernel)

private def part123 : Cert := (.split 28 (.split 30 (.split 29 (.pack .left [(27,1),(28,1),(4,8),(0,10),(9,1),(20,3),(1,9),(3,9)]) (.pack .left [(4,8),(0,10),(9,1),(1,9),(3,9),(25,1),(2,5)])) (.split 4 (.conflict 4 8) (.split 36 (.conflict 12 8) (.split 19 (.split 26 (.pack .left [(5,7),(1,9),(9,1),(25,1),(17,3),(16,5)]) (.pack .core [(9,1),(17,2),(25,2)])) (.split 11 (.pack .left [(9,1),(1,5),(11,5),(2,9),(5,6)]) (.split 26 (.pack .left [(25,1),(17,3),(16,5),(3,3)]) (.pack .left [(3,3),(2,5),(21,2)]))))))) (.split 11 (.pack .left [(9,1),(1,5),(11,5),(2,9),(0,10),(5,6),(3,8)]) (.split 30 (.pack .left [(0,10),(9,7),(3,9),(1,3),(5,7),(25,2)]) (.pack .core [(17,3),(25,2)]))))

theorem branch123 : Branch [20, 16, 10, 12] [15, 24, 22, 14, 13, 8, 18] :=
  sound part123 _ _ (by decide +kernel)

private def part124 : Cert := (.split 11 (.conflict 9 1) (.split 23 (.pack .core [(9,7),(6,3),(10,7),(19,2),(26,1)]) (.split 6 (.split 15 (.conflict 6 3) (.split 3 (.conflict 3 3) (.split 26 (.split 36 (.conflict 6 10) (.pack .right [(16,5),(12,7),(26,3),(24,2),(7,9)])) (.pack .core [(10,7),(27,1)])))) (.split 17 (.pack .left [(3,7),(2,5),(1,8),(5,7),(9,6),(28,1)]) (.pack .core [(16,5),(27,1)])))))

theorem branch124 : Branch [9, 16, 10, 12] [20, 22, 14, 13, 8, 18] :=
  sound part124 _ _ (by decide +kernel)

private def part125 : Cert := (.split 26 (.split 21 (.pack .core [(11,5),(16,5),(23,1),(26,1),(15,2)]) (.split 19 (.split 28 (.pack .right [(12,7),(10,9),(25,1),(24,2),(6,10),(23,3),(7,4)]) (.split 33 (.conflict 12 7) (.split 5 (.conflict 5 7) (.split 23 (.pack .core [(23,1),(11,4),(19,4)]) (.pack .core [(24,1),(7,4)]))))) (.split 24 (.pack .core [(23,1),(24,2),(10,7)]) (.pack .core [(25,1),(11,6)])))) (.split 23 (.split 19 (.split 27 (.pack .left [(15,4),(19,4),(17,2),(23,2),(3,8),(1,9),(4,1)]) (.pack .core [(17,2),(11,4),(28,1)])) (.pack .core [(21,2),(11,6),(7,8)])) (.pack .core [(6,5),(10,7),(27,1)])))

theorem branch125 : Branch [16, 10, 12] [9, 20, 22, 14, 13, 8, 18] :=
  sound part125 _ _ (by decide +kernel)

private def part126 : Cert := (.conflict 9 1)

theorem branch126 : Branch [11, 9, 10, 12] [16, 13, 8, 18] :=
  sound part126 _ _ (by decide +kernel)

private def part127 : Cert := (.conflict 6 3)

theorem branch127 : Branch [15, 6, 9, 10, 12] [11, 16, 13, 8, 18] :=
  sound part127 _ _ (by decide +kernel)

private def part128 : Cert := (.conflict 3 3)

theorem branch128 : Branch [3, 6, 9, 10, 12] [15, 11, 16, 13, 8, 18] :=
  sound part128 _ _ (by decide +kernel)

private def part129 : Cert := (.split 19 (.pack .left [(2,4),(4,5),(9,5),(5,7),(6,8),(1,9),(17,2),(25,2)]) (.split 2 (.conflict 2 4) (.split 22 (.pack .core [(6,8),(7,5),(20,1),(22,2),(25,2)]) (.split 28 (.pack .core [(7,7),(25,1),(28,1),(14,3)]) (.split 23 (.split 17 (.pack .left [(14,3),(10,7),(1,8),(4,1)]) (.pack .left [(4,1),(23,1),(0,10)])) (.pack .left [(4,1),(10,7),(0,10)]))))))

theorem branch129 : Branch [14, 6, 9, 10, 12] [3, 15, 11, 16, 13, 8, 18] :=
  sound part129 _ _ (by decide +kernel)

private def part130 : Cert := (.split 19 (.split 26 (.pack .left [(5,7),(1,9),(25,1),(22,2),(4,8),(28,1),(17,2)]) (.split 37 (.conflict 10 9) (.split 1 (.conflict 1 9) (.split 20 (.pack .left [(4,8),(19,1),(0,10),(19,4),(2,5)]) (.pack .left [(19,3),(4,1),(27,1),(17,2)]))))) (.split 20 (.split 36 (.conflict 12 8) (.split 4 (.conflict 4 8) (.split 30 (.pack .left [(0,10),(27,1),(24,2),(20,1),(2,5)]) (.pack .core [(20,1),(25,1),(10,7)])))) (.pack .core [(25,1),(28,1),(7,5)])))

theorem branch130 : Branch [28, 6, 9, 10, 12] [14, 3, 15, 11, 16, 13, 8, 18] :=
  sound part130 _ _ (by decide +kernel)

private def part131 : Cert := (.split 17 (.pack .left [(2,5),(12,5),(10,7),(1,8),(17,2),(0,10)]) (.split 26 (.split 19 (.split 33 (.conflict 12 7) (.split 5 (.conflict 5 7) (.split 23 (.pack .left [(23,1),(20,3),(19,4),(0,2)]) (.pack .left [(19,1),(24,1),(0,2)])))) (.pack .core [(24,1),(20,3)])) (.pack .left [(4,1),(0,10),(21,1),(25,2)])))

theorem branch131 : Branch [6, 9, 10, 12] [28, 14, 3, 15, 11, 16, 13, 8, 18] :=
  sound part131 _ _ (by decide +kernel)

private def part132 : Cert := (.split 25 (.split 24 (.pack .left [(3,7),(10,7),(1,8),(22,1),(24,1),(17,4),(2,5),(9,5),(10,5)]) (.split 33 (.conflict 9 8) (.split 22 (.pack .core [(7,5),(12,5),(19,3),(17,4),(10,5)]) (.split 1 (.conflict 1 8) (.split 20 (.pack .left [(10,5),(14,3),(17,4),(2,5),(4,8),(0,10)]) (.pack .left [(17,4),(2,5),(25,1),(0,5),(4,5)])))))) (.pack .core [(7,5),(10,7),(15,2),(14,3),(26,1)]))

theorem branch132 : Branch [17, 9, 10, 12] [6, 11, 16, 13, 8, 18] :=
  sound part132 _ _ (by decide +kernel)

end FourTermInterval.Mixed38
