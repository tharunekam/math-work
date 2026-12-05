import MixedCheck

namespace FourTermInterval.Mixed38

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part218 : Cert := (.split 3 (.conflict 3 9) (.split 24 (.split 27 (.conflict 21 3) (.split 28 (.pack .left [(24,2),(21,1),(28,1),(7,7),(0,4),(6,5),(1,4)]) (.pack .core [(21,1),(11,1),(16,5),(6,1)]))) (.split 31 (.pack .core [(28,1),(16,5),(11,1),(21,2),(6,1)]) (.split 16 (.split 23 (.pack .left [(9,7),(21,2),(4,4),(6,5),(0,7),(5,8)]) (.pack .left [(4,4),(6,5),(27,1),(0,7),(1,4)])) (.pack .core [(11,1),(27,1),(6,1)])))))

theorem branch218 : Branch [21, 30, 12] [15, 19, 20, 17, 10, 18] :=
  sound part218 _ _ (by decide +kernel)

private def part219 : Cert := (.split 28 (.pack .core [(27,1),(24,2),(11,1),(22,3),(9,7)]) (.split 23 (.split 16 (.split 9 (.conflict 9 7) (.split 37 (.conflict 16 7) (.split 8 (.split 4 (.conflict 4 4) (.split 24 (.pack .right [(8,8),(22,1),(24,3),(11,1),(6,10)]) (.pack .left [(5,1),(11,1),(23,2),(0,1)]))) (.pack .core [(11,1),(22,1)])))) (.pack .core [(11,1),(22,1),(6,1)])) (.pack .core [(11,1),(6,1),(24,1)])))

theorem branch219 : Branch [30, 12] [21, 15, 19, 20, 17, 10, 18] :=
  sound part219 _ _ (by decide +kernel)

private def part220 : Cert := (.split 16 (.split 4 (.conflict 4 4) (.split 24 (.split 0 (.conflict 0 8) (.split 32 (.conflict 8 8) (.split 11 (.split 21 (.pack .left [(6,5),(11,5),(11,1),(21,1),(2,3),(1,10)]) (.pack .left [(11,1),(2,3),(1,5),(22,1),(26,1)])) (.split 25 (.split 23 (.pack .left [(22,1),(23,1),(21,2),(2,7),(5,1)]) (.pack .left [(24,1),(22,3),(3,3),(5,8)])) (.pack .core [(6,1),(21,1),(26,1)]))))) (.pack .core [(6,1),(11,1),(16,5),(23,2)]))) (.pack .core [(6,1),(11,1),(21,1),(25,1)]))

theorem branch220 : Branch [8, 12] [30, 15, 19, 20, 17, 10, 18] :=
  sound part220 _ _ (by decide +kernel)

private def part221 : Cert := (.split 23 (.split 25 (.pack .core [(22,1),(23,2),(11,1),(16,5)]) (.pack .core [(11,1),(21,1),(26,1)])) (.split 31 (.pack .core [(11,1),(25,2),(16,5)]) (.pack .core [(11,1),(24,1)])))

theorem branch221 : Branch [12] [8, 30, 15, 19, 20, 17, 10, 18] :=
  sound part221 _ _ (by decide +kernel)

private def part222 : Cert := (.conflict 13 6)

theorem branch222 : Branch [31, 13, 19, 25] [12] :=
  sound part222 _ _ (by decide +kernel)

private def part223 : Cert := (.conflict 7 6)

theorem branch223 : Branch [7, 13, 19, 25] [31, 12] :=
  sound part223 _ _ (by decide +kernel)

private def part224 : Cert := (.conflict 13 4)

theorem branch224 : Branch [21, 17, 13, 19, 25] [7, 31, 12] :=
  sound part224 _ _ (by decide +kernel)

private def part225 : Cert := (.conflict 13 2)

theorem branch225 : Branch [15, 17, 13, 19, 25] [21, 7, 31, 12] :=
  sound part225 _ _ (by decide +kernel)

private def part226 : Cert := (.split 22 (.conflict 13 3) (.split 18 (.conflict 16 1) (.split 10 (.conflict 10 3) (.split 9 (.split 23 (.pack .left [(5,4),(2,7),(9,7),(1,8),(23,1),(23,2),(14,3)]) (.pack .left [(5,4),(1,8),(4,5),(24,1),(0,3),(2,9)])) (.pack .core [(23,1),(8,3),(6,7)])))))

theorem branch226 : Branch [16, 17, 13, 19, 25] [15, 21, 7, 31, 12] :=
  sound part226 _ _ (by decide +kernel)

private def part227 : Cert := (.split 9 (.split 1 (.conflict 1 8) (.split 14 (.pack .left [(5,4),(4,5),(9,5),(17,1),(8,3),(19,3),(23,2),(0,3)]) (.split 33 (.conflict 9 8) (.split 18 (.pack .left [(17,1),(5,4),(19,3),(3,5),(4,7),(0,9),(23,1)]) (.pack .core [(19,3),(8,1),(23,1),(6,7)]))))) (.split 20 (.pack .core [(17,1),(11,3),(17,3),(19,3),(6,7)]) (.split 28 (.pack .core [(19,3),(25,1),(13,5),(8,3)]) (.pack .core [(23,2),(8,3),(18,4)]))))

theorem branch227 : Branch [17, 13, 19, 25] [16, 15, 21, 7, 31, 12] :=
  sound part227 _ _ (by decide +kernel)

private def part228 : Cert := (.split 16 (.conflict 13 3) (.split 28 (.conflict 19 3) (.split 23 (.pack .core [(22,1),(19,2),(23,2),(11,4),(8,5),(6,8)]) (.split 20 (.pack .core [(19,1),(18,2),(10,5),(6,7),(8,6)]) (.split 29 (.split 21 (.split 37 (.conflict 13 8) (.pack .right [(21,4),(19,5),(15,7),(26,3),(6,8),(8,1)])) (.pack .left [(14,5),(8,7),(1,4),(18,4),(3,8),(0,2)])) (.pack .core [(24,1),(9,2),(10,4)]))))))

theorem branch228 : Branch [22, 13, 19, 25] [17, 7, 31, 12] :=
  sound part228 _ _ (by decide +kernel)

private def part229 : Cert := (.split 21 (.conflict 19 2) (.split 27 (.pack .core [(23,2),(15,4),(23,1),(10,3),(8,5),(6,7)]) (.split 18 (.pack .core [(8,5),(13,5),(23,1),(10,3),(11,4)]) (.split 15 (.pack .core [(11,4),(13,1),(23,1),(10,5)]) (.split 24 (.pack .core [(23,1),(10,3),(9,5)]) (.pack .core [(10,3),(20,3)]))))))

theorem branch229 : Branch [23, 13, 19, 25] [22, 17, 7, 31, 12] :=
  sound part229 _ _ (by decide +kernel)

private def part230 : Cert := (.split 16 (.conflict 10 3) (.split 20 (.pack .left [(10,5),(18,1),(6,7),(1,9),(0,10),(8,1),(14,5),(2,1)]) (.split 28 (.split 37 (.conflict 10 9) (.split 1 (.conflict 1 9) (.split 27 (.pack .left [(25,1),(27,1),(3,8),(4,2),(18,3),(0,5)]) (.pack .core [(8,1),(24,2),(6,4)])))) (.pack .core [(8,1),(24,1),(6,4)]))))

theorem branch230 : Branch [10, 13, 19, 25] [23, 22, 17, 7, 31, 12] :=
  sound part230 _ _ (by decide +kernel)

private def part231 : Cert := (.split 27 (.split 24 (.pack .core [(24,1),(18,3),(9,5),(6,7),(27,1)]) (.split 11 (.pack .right [(11,8),(25,1),(9,2),(6,7),(11,7),(27,3),(13,8)]) (.pack .core [(25,1),(6,7),(13,1)]))) (.split 14 (.split 24 (.pack .left [(9,5),(14,5),(13,1),(18,1),(24,2),(5,3),(0,1)]) (.split 15 (.pack .left [(13,1),(9,2),(15,5),(3,5),(5,8),(0,2)]) (.split 20 (.pack .core [(18,1),(8,6)]) (.pack .left [(4,5),(5,8),(3,5),(1,5)])))) (.pack .core [(18,1),(9,2),(24,2)])))

theorem branch231 : Branch [13, 19, 25] [10, 23, 22, 17, 7, 31, 12] :=
  sound part231 _ _ (by decide +kernel)

private def part232 : Cert := (.conflict 19 3)

theorem branch232 : Branch [28, 22, 19, 25] [13, 12] :=
  sound part232 _ _ (by decide +kernel)

private def part233 : Cert := (.conflict 16 3)

theorem branch233 : Branch [16, 22, 19, 25] [28, 13, 12] :=
  sound part233 _ _ (by decide +kernel)

end FourTermInterval.Mixed38
