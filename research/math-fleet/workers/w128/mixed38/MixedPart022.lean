import MixedCheck

namespace FourTermInterval.Mixed38

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part290 : Cert := (.split 16 (.split 14 (.conflict 14 1) (.pack .core [(15,1),(11,5),(10,5),(9,7),(22,3),(6,1)])) (.split 20 (.pack .core [(10,5),(15,5),(20,1),(11,3),(15,3),(6,1)]) (.split 3 (.conflict 3 6) (.split 24 (.pack .left [(15,3),(10,7),(21,1),(8,3),(24,2),(0,2)]) (.split 7 (.pack .left [(6,1),(5,2),(0,7),(7,8),(18,4)]) (.split 11 (.pack .left [(8,1),(5,6),(4,7),(22,3)]) (.pack .left [(22,3),(0,5),(2,2)])))))))

theorem branch290 : Branch [15, 9, 21, 17, 25] [33, 1, 29, 13, 27, 19, 12] :=
  sound part290 _ _ (by decide +kernel)

private def part291 : Cert := (.split 14 (.split 20 (.pack .core [(11,3),(14,3),(14,2),(8,6),(7,7),(10,7)]) (.pack .core [(8,3),(7,7),(21,1),(6,4),(16,5)])) (.split 23 (.split 24 (.pack .core [(21,1),(23,1),(9,7),(10,7),(6,1)]) (.split 16 (.pack .left [(2,7),(9,7),(20,1),(6,5),(16,5),(7,1)]) (.split 20 (.pack .left [(20,1),(17,3),(5,6),(6,1),(0,10)]) (.pack .left [(5,6),(6,1),(22,3),(2,8)])))) (.split 11 (.split 16 (.pack .left [(6,5),(11,5),(8,1),(5,2),(4,7),(22,3)]) (.pack .left [(8,1),(5,2),(4,7),(0,3),(22,3)])) (.pack .core [(16,5),(7,1),(18,2)]))))

theorem branch291 : Branch [9, 21, 17, 25] [15, 33, 1, 29, 13, 27, 19, 12] :=
  sound part291 _ _ (by decide +kernel)

private def part292 : Cert := (.split 14 (.pack .core [(14,3),(7,7),(8,3),(14,1),(6,8),(10,7)]) (.split 24 (.pack .core [(21,1),(15,3),(10,7),(24,2),(6,5)]) (.split 11 (.split 16 (.pack .core [(6,5),(11,5),(15,1),(20,1)]) (.split 18 (.split 4 (.conflict 4 7) (.split 32 (.conflict 11 7) (.split 31 (.pack .left [(1,10),(22,3),(5,6),(3,4),(2,8)]) (.pack .left [(5,6),(10,5),(18,4),(0,1)])))) (.pack .left [(1,10),(5,6),(3,4),(0,10),(2,2)]))) (.split 20 (.pack .core [(20,1),(10,5),(16,5)]) (.pack .core [(15,1),(22,3)])))))

theorem branch292 : Branch [21, 17, 25] [9, 29, 13, 27, 19, 12] :=
  sound part292 _ _ (by decide +kernel)

private def part293 : Cert := (.conflict 1 8)

theorem branch293 : Branch [1, 9, 17, 25] [21, 27, 19, 12] :=
  sound part293 _ _ (by decide +kernel)

private def part294 : Cert := (.conflict 9 8)

theorem branch294 : Branch [33, 9, 17, 25] [1, 21, 27, 19, 12] :=
  sound part294 _ _ (by decide +kernel)

private def part295 : Cert := (.split 15 (.conflict 9 2) (.split 7 (.conflict 7 2) (.split 23 (.pack .left [(5,4),(11,6),(8,1),(22,1),(11,3),(13,5),(2,7),(0,3)]) (.split 8 (.pack .left [(8,1),(8,3),(5,4),(3,5),(2,2),(22,3),(0,8)]) (.split 5 (.conflict 5 4) (.split 18 (.pack .left [(4,7),(11,3),(0,3),(22,3),(2,8)]) (.pack .left [(11,3),(3,7),(22,3),(0,2)])))))))

theorem branch295 : Branch [13, 11, 9, 17, 25] [33, 1, 21, 27, 19, 12] :=
  sound part295 _ _ (by decide +kernel)

private def part296 : Cert := (.split 23 (.pack .left [(5,6),(11,6),(8,1),(22,1),(11,3),(2,7),(4,7),(0,3),(7,8)]) (.split 8 (.pack .left [(8,1),(8,3),(6,1),(2,3),(4,7),(22,3),(15,5),(0,8)]) (.split 18 (.pack .left [(4,7),(15,1),(5,2),(11,3),(0,3),(22,3),(2,8)]) (.split 20 (.pack .left [(11,3),(5,2),(10,5),(2,9),(20,2),(0,3)]) (.split 7 (.split 5 (.conflict 5 2) (.split 16 (.split 34 (.conflict 7 9) (.pack .left [(14,1),(22,3),(3,7),(0,2)])) (.pack .left [(3,4),(22,3),(0,2)]))) (.pack .core [(14,1),(22,3)]))))))

theorem branch296 : Branch [11, 9, 17, 25] [13, 33, 1, 21, 27, 19, 12] :=
  sound part296 _ _ (by decide +kernel)

private def part297 : Cert := (.split 30 (.conflict 9 7) (.split 24 (.pack .left [(22,1),(23,1),(2,7),(14,1),(5,4),(16,4),(3,7),(0,8)]) (.split 14 (.pack .right [(14,1),(14,3),(7,9),(17,6),(6,10),(8,5),(10,6)]) (.pack .left [(2,7),(15,1),(17,3),(5,4),(6,1),(22,3)]))))

theorem branch297 : Branch [16, 23, 9, 17, 25] [11, 33, 1, 21, 27, 19, 12] :=
  sound part297 _ _ (by decide +kernel)

private def part298 : Cert := (.split 26 (.split 20 (.conflict 17 3) (.split 24 (.conflict 23 1) (.split 29 (.split 35 (.conflict 17 6) (.split 32 (.conflict 23 3) (.split 13 (.split 18 (.pack .left [(5,4),(8,5),(13,5),(14,4),(2,8),(0,3)]) (.pack .right [(6,1),(28,1),(15,7)])) (.pack .core [(6,1),(28,1),(14,4)])))) (.split 8 (.pack .core [(6,1),(8,5),(22,3)]) (.pack .left [(5,4),(0,3),(22,3),(2,8)]))))) (.split 20 (.pack .core [(14,3),(22,1),(10,5),(6,1),(13,5)]) (.split 24 (.pack .core [(22,1),(10,7),(6,1),(13,5)]) (.pack .core [(7,8),(8,5),(6,8)]))))

theorem branch298 : Branch [23, 9, 17, 25] [16, 11, 33, 1, 21, 27, 19, 12] :=
  sound part298 _ _ (by decide +kernel)

private def part299 : Cert := (.split 15 (.split 20 (.conflict 10 5) (.split 16 (.pack .left [(14,1),(15,1),(7,1),(5,4),(4,6),(3,7),(28,1)]) (.split 24 (.pack .left [(3,7),(10,7),(7,1),(5,4),(22,2),(2,4)]) (.pack .left [(7,1),(5,4),(0,3),(22,3),(2,8)])))) (.split 24 (.pack .left [(3,7),(10,7),(7,1),(5,4),(18,2),(24,2),(2,4)]) (.split 7 (.pack .left [(7,1),(3,2),(4,3),(22,3),(2,4),(0,10)]) (.pack .left [(5,4),(4,2),(22,3),(2,8),(0,10)]))))

theorem branch299 : Branch [10, 9, 17, 25] [23, 11, 33, 1, 21, 27, 19, 12] :=
  sound part299 _ _ (by decide +kernel)

private def part300 : Cert := (.conflict 5 4)

theorem branch300 : Branch [5, 13, 9, 17, 25] [10, 23, 11, 33, 1, 21, 27, 19, 12] :=
  sound part300 _ _ (by decide +kernel)

private def part301 : Cert := (.split 15 (.pack .core [(13,1),(15,1),(15,5),(6,1),(22,3)]) (.split 28 (.split 22 (.pack .core [(22,3),(16,2),(22,2),(6,1)]) (.pack .left [(16,4),(28,1),(3,5),(0,2)])) (.split 8 (.pack .left [(6,1),(3,5),(0,8),(2,6)]) (.pack .left [(14,2),(0,3),(4,9)]))))

theorem branch301 : Branch [16, 13, 9, 17, 25] [5, 10, 23, 11, 33, 1, 21, 27, 19, 12] :=
  sound part301 _ _ (by decide +kernel)

end FourTermInterval.Mixed38
