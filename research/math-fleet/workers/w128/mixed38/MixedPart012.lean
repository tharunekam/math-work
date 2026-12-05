import MixedCheck

namespace FourTermInterval.Mixed38

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part159 : Cert := (.split 26 (.conflict 17 3) (.split 14 (.conflict 14 3) (.split 16 (.pack .core [(8,4),(12,4),(17,2),(9,7),(23,2),(7,8)]) (.split 21 (.pack .core [(17,2),(17,4),(9,4),(7,8),(21,3)]) (.split 28 (.split 36 (.conflict 12 8) (.split 4 (.conflict 4 8) (.split 27 (.pack .right [(27,1),(15,4),(20,4),(23,4),(6,7),(7,10)]) (.pack .core [(28,1),(13,2),(6,1)])))) (.pack .core [(13,2),(23,2),(6,1)]))))))

theorem branch159 : Branch [20, 23, 17, 12] [11, 22, 10, 18] :=
  sound part159 _ _ (by decide +kernel)

private def part160 : Cert := (.split 19 (.conflict 17 2) (.split 25 (.pack .left [(21,2),(13,4),(17,4),(23,1),(2,5),(1,8),(3,9),(14,1),(0,4)]) (.split 9 (.split 13 (.conflict 9 4) (.split 15 (.pack .left [(6,3),(3,6),(9,6),(14,1),(2,5),(0,4),(28,1)]) (.pack .core [(9,7),(6,1),(26,1)]))) (.split 7 (.split 14 (.pack .left [(2,5),(0,7),(7,7),(12,1),(3,9),(4,1),(16,5)]) (.pack .left [(2,5),(7,8),(3,9),(4,1),(26,1),(0,8)])) (.pack .core [(12,1),(21,3),(16,5)])))))

theorem branch160 : Branch [21, 23, 17, 12] [20, 11, 22, 10, 18] :=
  sound part160 _ _ (by decide +kernel)

private def part161 : Cert := (.conflict 17 6)

theorem branch161 : Branch [35, 29, 23, 17, 12] [21, 20, 11, 22, 10, 18] :=
  sound part161 _ _ (by decide +kernel)

private def part162 : Cert := (.split 25 (.conflict 23 2) (.split 19 (.pack .left [(15,4),(19,4),(5,7),(27,1),(14,5),(2,5),(3,3),(4,4)]) (.split 30 (.pack .right [(27,1),(29,1),(24,3),(9,7),(7,10),(12,1)]) (.pack .core [(26,1),(12,1),(6,1)]))))

theorem branch162 : Branch [27, 29, 23, 17, 12] [35, 21, 20, 11, 22, 10, 18] :=
  sound part162 _ _ (by decide +kernel)

private def part163 : Cert := (.split 9 (.split 16 (.split 30 (.conflict 9 7) (.split 2 (.conflict 2 7) (.split 15 (.pack .left [(14,1),(6,3),(13,2),(4,4),(1,8),(7,8)]) (.pack .left [(3,3),(4,4),(5,4),(1,8),(9,5)])))) (.pack .left [(3,3),(5,4),(2,5),(1,8),(28,1),(0,4),(9,5)])) (.split 26 (.pack .right [(23,3),(23,1),(12,7),(12,1),(28,1),(6,10)]) (.split 7 (.split 2 (.conflict 2 5) (.split 15 (.pack .left [(7,8),(14,1),(13,2),(1,2),(0,4)]) (.pack .core [(28,1),(14,5)]))) (.pack .core [(12,1),(28,1)]))))

theorem branch163 : Branch [29, 23, 17, 12] [27, 35, 21, 20, 11, 22, 10, 18] :=
  sound part163 _ _ (by decide +kernel)

private def part164 : Cert := (.split 9 (.split 16 (.pack .left [(2,7),(9,7),(14,1),(3,3),(4,4),(5,4),(1,8),(19,4)]) (.pack .left [(3,3),(5,4),(2,5),(1,8),(0,4),(15,4),(24,2)])) (.split 7 (.split 2 (.conflict 2 5) (.split 15 (.pack .left [(7,8),(15,4),(12,1),(0,4),(1,2),(23,1)]) (.split 27 (.split 37 (.conflict 7 10) (.split 31 (.split 19 (.conflict 19 4) (.split 35 (.conflict 23 4) (.split 24 (.pack .right [(23,1),(24,3),(24,4)]) (.pack .core [(25,1)])))) (.pack .left [(0,4),(7,6),(1,2),(24,2)]))) (.pack .left [(7,6),(1,2),(0,4),(24,2)])))) (.pack .core [(12,1),(23,1),(19,4)])))

theorem branch164 : Branch [23, 17, 12] [29, 21, 20, 11, 22, 10, 18] :=
  sound part164 _ _ (by decide +kernel)

private def part165 : Cert := (.split 14 (.conflict 12 1) (.split 19 (.conflict 13 2) (.split 9 (.pack .left [(9,2),(6,3),(5,4),(9,4),(2,5),(1,8),(0,4),(12,4),(26,1)]) (.split 11 (.conflict 11 2) (.split 25 (.split 21 (.conflict 13 4) (.split 20 (.pack .core [(15,5),(8,4),(6,7)]) (.pack .core [(24,1),(28,1)]))) (.split 20 (.pack .core [(8,4),(6,7),(28,1)]) (.pack .core [(16,5),(27,1)])))))))

theorem branch165 : Branch [15, 13, 17, 12] [23, 22, 10, 18] :=
  sound part165 _ _ (by decide +kernel)

private def part166 : Cert := (.split 21 (.conflict 9 4) (.split 5 (.conflict 5 4) (.split 25 (.split 7 (.split 19 (.conflict 7 6) (.pack .left [(1,8),(2,5),(7,2),(3,3),(25,2),(0,4),(12,4)])) (.split 1 (.conflict 1 8) (.split 33 (.conflict 9 8) (.pack .left [(3,3),(11,1),(13,6),(0,4),(12,4),(25,1)])))) (.split 7 (.split 11 (.conflict 7 2) (.pack .left [(2,5),(3,3),(1,6),(0,4),(12,4),(27,1)])) (.split 14 (.pack .core [(11,1),(9,5),(8,4),(26,1)]) (.split 6 (.pack .left [(3,3),(6,7),(0,2),(1,5),(28,1)]) (.pack .core [(8,4),(26,1)])))))))

theorem branch166 : Branch [9, 13, 17, 12] [15, 23, 22, 10, 18] :=
  sound part166 _ _ (by decide +kernel)

private def part167 : Cert := (.pack .core [(13,4),(11,1),(7,6),(24,1),(8,4),(28,1)])

theorem branch167 : Branch [25, 13, 17, 12] [9, 15, 23, 22, 10, 18] :=
  sound part167 _ _ (by decide +kernel)

private def part168 : Cert := (.split 20 (.split 14 (.pack .core [(11,1),(8,4),(6,7),(14,5),(7,7)]) (.split 28 (.split 24 (.split 16 (.conflict 12 4) (.split 36 (.conflict 12 8) (.split 27 (.pack .left [(6,7),(4,8),(26,1),(21,3),(2,5),(3,8)]) (.split 32 (.conflict 20 4) (.split 4 (.conflict 4 8) (.split 26 (.pack .left [(24,2),(2,5),(5,7),(1,10)]) (.pack .core [(28,1)]))))))) (.pack .left [(4,8),(8,4),(2,5),(6,7),(28,1),(5,7)])) (.pack .left [(2,5),(6,7),(12,4),(5,7),(0,4),(3,9)]))) (.split 7 (.pack .left [(2,5),(11,1),(1,6),(4,1),(3,9),(26,1),(0,8)]) (.pack .core [(11,1),(27,1),(16,5)])))

theorem branch168 : Branch [13, 17, 12] [25, 9, 15, 23, 22, 10, 18] :=
  sound part168 _ _ (by decide +kernel)

private def part169 : Cert := (.conflict 2 5)

theorem branch169 : Branch [2, 7, 17, 12] [13, 23, 22, 10, 18] :=
  sound part169 _ _ (by decide +kernel)

end FourTermInterval.Mixed38
