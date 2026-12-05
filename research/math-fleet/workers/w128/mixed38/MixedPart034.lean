import MixedCheck

namespace FourTermInterval.Mixed38

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part435 : Cert := (.split 22 (.pack .core [(18,2),(8,7),(6,1),(19,4)]) (.split 6 (.split 7 (.pack .core [(6,1),(7,4),(17,3)]) (.split 15 (.split 33 (.conflict 6 9) (.split 4 (.split 2 (.conflict 2 2) (.pack .right [(4,11),(19,5),(18,6),(23,4)])) (.split 19 (.pack .left [(15,4),(2,3),(17,1),(0,3)]) (.pack .left [(0,3),(2,3),(17,3)])))) (.pack .core [(17,1)]))) (.pack .core [(17,1),(7,8)])))

theorem branch435 : Branch [8, 24] [10, 16, 21, 28, 14, 13, 25, 12] :=
  sound part435 _ _ (by decide +kernel)

private def part436 : Cert := (.split 10 (.split 31 (.conflict 10 7) (.split 3 (.conflict 3 7) (.split 18 (.pack .left [(15,1),(17,1),(2,8),(1,3),(5,6),(0,9)]) (.split 23 (.pack .left [(17,3),(5,6),(1,3),(15,4),(2,7)]) (.pack .core [(20,2),(7,4)]))))) (.split 23 (.pack .core [(17,3),(11,6),(15,1),(19,4)]) (.split 18 (.pack .core [(15,1),(17,1),(18,4)]) (.pack .core [(20,2),(7,4)]))))

theorem branch436 : Branch [17, 24] [8, 21, 28, 14, 13, 25, 12] :=
  sound part436 _ _ (by decide +kernel)

private def part437 : Cert := (.split 30 (.split 18 (.pack .right [(18,6),(18,2),(24,3),(29,1),(9,7),(10,8),(7,4)]) (.pack .core [(20,2),(9,7),(7,4)])) (.split 22 (.split 20 (.pack .left [(18,2),(20,2),(5,5),(2,9),(0,3),(19,4)]) (.split 15 (.pack .right [(15,7),(6,9),(7,4),(22,5),(10,8)]) (.pack .left [(4,6),(0,1),(5,2),(19,4)]))) (.pack .core [(20,3),(7,4)])))

theorem branch437 : Branch [24] [17, 8, 21, 28, 14, 13, 25, 12] :=
  sound part437 _ _ (by decide +kernel)

private def part438 : Cert := (.split 11 (.conflict 11 6) (.split 26 (.split 20 (.conflict 17 3) (.split 35 (.conflict 17 6) (.split 32 (.conflict 23 3) (.split 27 (.pack .right [(26,1),(17,2),(27,2),(7,10),(15,1),(22,4)]) (.pack .core [(17,2),(15,1),(28,1),(6,1)]))))) (.split 35 (.conflict 17 6) (.split 19 (.pack .core [(17,2),(16,1),(15,4),(28,1),(6,1)]) (.pack .core [(15,1),(20,1),(27,1),(6,1)])))))

theorem branch438 : Branch [29, 17, 23] [24, 14, 13, 25, 12] :=
  sound part438 _ _ (by decide +kernel)

private def part439 : Cert := (.split 19 (.pack .core [(17,2),(16,1),(17,3),(11,4),(19,4),(6,1)]) (.split 26 (.split 20 (.conflict 17 3) (.split 16 (.pack .core [(15,1),(11,5),(9,7),(10,6)]) (.pack .core [(18,4),(7,8),(8,1)]))) (.split 11 (.split 5 (.conflict 5 6) (.split 16 (.pack .core [(15,1),(6,5),(9,7),(10,6)]) (.pack .core [(8,1),(20,1),(7,8)]))) (.pack .core [(15,1),(20,1),(6,1)]))))

theorem branch439 : Branch [17, 23] [29, 24, 14, 13, 25, 12] :=
  sound part439 _ _ (by decide +kernel)

private def part440 : Cert := (.split 19 (.conflict 19 4) (.split 35 (.conflict 23 4) (.split 29 (.pack .right [(27,2),(29,1),(7,8),(20,3),(28,3),(9,9),(6,5)]) (.split 15 (.split 7 (.conflict 7 8) (.split 21 (.pack .left [(9,6),(20,1),(16,5),(1,10),(0,5),(2,2)]) (.split 30 (.pack .core [(9,7),(18,4)]) (.pack .core [(8,1)])))) (.split 16 (.pack .core [(16,5),(9,7),(16,2)]) (.pack .core [(20,1),(6,1)]))))))

theorem branch440 : Branch [31, 27, 23] [17, 24, 14, 13, 25, 12] :=
  sound part440 _ _ (by decide +kernel)

private def part441 : Cert := (.split 15 (.split 19 (.conflict 15 4) (.split 9 (.pack .core [(9,6),(9,7),(6,1),(26,1)]) (.split 22 (.pack .left [(8,7),(20,1),(10,6),(18,4),(3,4),(0,2)]) (.pack .core [(26,1),(6,5)])))) (.split 9 (.pack .core [(9,7),(6,1),(20,1),(26,1)]) (.split 26 (.split 29 (.pack .left [(26,1),(20,3),(18,4),(11,5),(0,1),(4,1)]) (.pack .core [(11,5),(18,4)])) (.pack .core [(20,1),(27,1)]))))

theorem branch441 : Branch [27, 23] [31, 17, 24, 14, 13, 25, 12] :=
  sound part441 _ _ (by decide +kernel)

private def part442 : Cert := (.split 16 (.split 30 (.split 9 (.conflict 9 7) (.split 37 (.conflict 16 7) (.split 26 (.pack .core [(20,3),(18,4),(11,5),(7,8)]) (.pack .core [(20,1),(28,1),(11,4)])))) (.pack .core [(20,3),(11,4),(10,6),(6,1)])) (.pack .core [(20,1),(11,4),(6,1),(28,1)]))

theorem branch442 : Branch [23] [27, 17, 24, 14, 13, 25, 12] :=
  sound part442 _ _ (by decide +kernel)

private def part443 : Cert := (.split 7 (.conflict 7 1) (.split 11 (.conflict 8 1) (.split 15 (.split 22 (.pack .left [(1,7),(8,7),(4,2),(0,5),(3,6),(10,6),(18,4)]) (.pack .core [(9,6),(15,1),(28,1)])) (.split 6 (.split 4 (.conflict 4 2) (.split 26 (.pack .core [(26,1),(18,4),(16,5)]) (.pack .core [(10,6),(17,1)]))) (.pack .core [(10,6),(17,1)])))))

theorem branch443 : Branch [9, 8, 10] [23, 24, 14, 13, 25, 12] :=
  sound part443 _ _ (by decide +kernel)

private def part444 : Cert := (.conflict 4 2)

theorem branch444 : Branch [4, 6, 8, 10] [9, 23, 24, 14, 13, 25, 12] :=
  sound part444 _ _ (by decide +kernel)

end FourTermInterval.Mixed38
