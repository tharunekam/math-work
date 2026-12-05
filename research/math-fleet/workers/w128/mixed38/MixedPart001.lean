import MixedCheck

namespace FourTermInterval.Mixed38

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part16 : Cert := (.split 11 (.split 10 (.conflict 9 1) (.split 13 (.pack .left [(11,1),(7,2),(1,4),(3,5),(13,5),(4,7),(0,9),(17,1)]) (.split 25 (.pack .left [(4,7),(23,1),(5,2),(9,5),(1,8),(0,9),(2,9)]) (.split 19 (.pack .core [(9,5),(17,1),(19,4)]) (.pack .core [(8,3),(26,1)]))))) (.split 19 (.pack .right [(9,5),(17,1),(19,5),(12,7),(9,9),(7,1),(13,5),(19,6)]) (.split 27 (.split 36 (.conflict 9 9) (.split 0 (.conflict 0 9) (.split 25 (.pack .left [(24,1),(25,2),(1,8),(8,5),(3,2),(4,8)]) (.pack .core [(7,1),(26,1),(14,3)])))) (.split 17 (.pack .left [(5,4),(2,5),(3,7),(1,8),(14,3),(0,4)]) (.pack .core [(7,1),(23,1)])))))

theorem branch16 : Branch [9, 24, 18, 12] [15, 22, 21, 16, 6, 30] :=
  sound part16 _ _ (by decide +kernel)

private def part17 : Cert := (.split 13 (.split 23 (.pack .core [(8,5),(13,5),(10,1),(12,1),(23,1),(17,1)]) (.split 11 (.pack .core [(10,1),(11,1),(11,2),(7,6),(26,1)]) (.pack .core [(12,1),(10,7),(7,6),(26,1)]))) (.split 26 (.pack .core [(23,1),(8,6),(26,1),(10,7),(7,4)]) (.split 28 (.split 20 (.split 36 (.conflict 12 8) (.split 4 (.conflict 4 8) (.split 32 (.conflict 20 4) (.split 17 (.pack .core [(17,1),(11,3),(10,7),(23,2)]) (.pack .core [(8,2),(23,2),(7,4)]))))) (.pack .core [(8,2),(23,2),(7,4)])) (.pack .core [(17,1),(8,2),(23,2)]))))

theorem branch17 : Branch [24, 18, 12] [9, 22, 21, 16, 6, 30] :=
  sound part17 _ _ (by decide +kernel)

private def part18 : Cert := (.conflict 9 3)

theorem branch18 : Branch [9, 15, 18, 12] [24] :=
  sound part18 _ _ (by decide +kernel)

private def part19 : Cert := (.conflict 12 3)

theorem branch19 : Branch [21, 15, 18, 12] [9, 24] :=
  sound part19 _ _ (by decide +kernel)

private def part20 : Cert := (.conflict 12 2)

theorem branch20 : Branch [16, 14, 15, 18, 12] [21, 9, 24] :=
  sound part20 _ _ (by decide +kernel)

private def part21 : Cert := (.conflict 12 1)

theorem branch21 : Branch [13, 14, 15, 18, 12] [16, 21, 9, 24] :=
  sound part21 _ _ (by decide +kernel)

private def part22 : Cert := (.split 6 (.conflict 6 4) (.split 22 (.conflict 10 4) (.split 8 (.conflict 8 2) (.split 20 (.pack .left [(5,5),(10,5),(17,1),(2,8),(4,8),(0,10),(3,4)]) (.split 26 (.split 19 (.pack .core [(7,4),(15,4),(28,1)]) (.pack .left [(2,8),(0,5),(25,1),(1,3),(11,6)])) (.pack .core [(7,4),(27,1)]))))))

theorem branch22 : Branch [10, 14, 15, 18, 12] [13, 16, 21, 9, 24] :=
  sound part22 _ _ (by decide +kernel)

private def part23 : Cert := (.pack .core [(14,4),(12,5),(8,7),(6,8),(22,3),(7,4)])

theorem branch23 : Branch [22, 14, 15, 18, 12] [10, 13, 16, 21, 9, 24] :=
  sound part23 _ _ (by decide +kernel)

private def part24 : Cert := (.split 17 (.pack .left [(17,1),(11,3),(14,3),(2,5),(15,5),(0,6),(8,6),(4,8)]) (.split 26 (.pack .left [(8,6),(20,3),(15,5),(0,6),(5,7),(4,8),(3,4)]) (.pack .left [(15,5),(0,6),(2,6),(4,8),(3,4),(15,4)])))

theorem branch24 : Branch [20, 14, 15, 18, 12] [22, 10, 13, 16, 21, 9, 24] :=
  sound part24 _ _ (by decide +kernel)

private def part25 : Cert := (.split 19 (.pack .left [(7,4),(11,4),(5,3),(0,6),(4,7),(3,8),(28,1)]) (.pack .core [(8,3),(7,8),(25,1)]))

theorem branch25 : Branch [11, 14, 15, 18, 12] [20, 22, 10, 13, 16, 21, 9, 24] :=
  sound part25 _ _ (by decide +kernel)

private def part26 : Cert := (.split 27 (.pack .core [(15,4),(23,2),(7,8)]) (.split 31 (.pack .left [(7,8),(0,6),(28,1),(5,7),(1,1)]) (.split 6 (.split 0 (.conflict 0 6) (.split 5 (.pack .left [(3,1),(5,1),(5,7)]) (.split 28 (.split 33 (.conflict 18 5) (.split 34 (.pack .left [(1,11),(2,2)]) (.pack .right [(26,2),(17,6)]))) (.pack .left [(2,2)])))) (.pack .left [(0,4),(2,5),(5,7)]))))

theorem branch26 : Branch [23, 14, 15, 18, 12] [11, 20, 22, 10, 13, 16, 21, 9, 24] :=
  sound part26 _ _ (by decide +kernel)

private def part27 : Cert := (.split 6 (.split 0 (.conflict 0 6) (.split 26 (.split 19 (.split 5 (.conflict 5 7) (.split 33 (.conflict 12 7) (.split 28 (.pack .left [(25,1),(28,1),(2,2)]) (.pack .left [(2,2),(25,2)])))) (.pack .left [(3,1),(25,1),(2,5)])) (.pack .left [(3,1),(2,5),(27,1)]))) (.pack .left [(0,4),(2,5),(5,7),(27,1)]))

theorem branch27 : Branch [14, 15, 18, 12] [23, 11, 20, 22, 10, 13, 16, 21, 9, 24] :=
  sound part27 _ _ (by decide +kernel)

private def part28 : Cert := (.split 16 (.conflict 15 1) (.split 19 (.split 13 (.conflict 13 2) (.split 20 (.conflict 17 1) (.split 7 (.pack .left [(7,4),(2,5),(7,5),(15,4),(0,6),(5,7),(1,3),(28,1)]) (.pack .core [(11,4),(12,5),(6,2),(28,1)])))) (.split 22 (.pack .left [(7,5),(12,5),(18,4),(8,7),(0,6),(11,2),(5,5),(22,3),(1,1)]) (.pack .core [(11,2),(15,5),(6,2),(7,8),(26,1)]))))

theorem branch28 : Branch [17, 15, 18, 12] [14, 21, 9, 24] :=
  sound part28 _ _ (by decide +kernel)

private def part29 : Cert := (.split 20 (.split 25 (.conflict 10 5) (.split 8 (.pack .left [(6,2),(8,4),(5,5),(10,1),(0,4),(1,7),(2,8),(15,4),(28,1)]) (.split 28 (.pack .left [(5,5),(4,8),(10,1),(16,2),(0,6),(2,8),(1,9),(27,1)]) (.pack .left [(5,5),(10,1),(16,2),(0,6),(2,8),(1,3),(15,4)])))) (.split 26 (.split 19 (.pack .right [(12,7),(10,8),(10,3),(10,9),(15,4),(6,2),(7,4),(18,4),(26,3)]) (.pack .core [(10,1),(6,2),(18,4),(25,1),(7,8)])) (.split 8 (.split 6 (.conflict 6 2) (.split 13 (.pack .left [(10,1),(3,5),(8,5),(4,3),(10,3),(0,5),(1,7)]) (.split 22 (.pack .left [(1,7),(8,7),(0,4),(10,6),(2,3),(15,4)]) (.pack .core [(7,4),(27,1)])))) (.split 11 (.pack .left [(10,1),(3,4),(11,4),(0,5),(4,7),(1,5),(27,1)]) (.pack .core [(7,3),(15,4),(28,1)])))))

theorem branch29 : Branch [10, 15, 18, 12] [17, 14, 21, 9, 24] :=
  sound part29 _ _ (by decide +kernel)

end FourTermInterval.Mixed38
