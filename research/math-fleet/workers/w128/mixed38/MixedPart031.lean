import MixedCheck

namespace FourTermInterval.Mixed38

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part401 : Cert := (.split 22 (.conflict 14 4) (.split 16 (.conflict 14 2) (.split 17 (.pack .core [(17,1),(11,3),(14,3),(6,4),(26,1),(15,3)]) (.split 10 (.pack .right [(6,4),(14,6),(10,8),(18,1),(20,3),(24,2),(9,9),(31,2)]) (.split 32 (.conflict 14 6) (.split 21 (.pack .left [(18,1),(18,3),(7,7),(20,3),(3,6),(1,10),(0,2)]) (.pack .core [(20,3),(24,2),(7,4)])))))))

theorem branch401 : Branch [18, 26, 20, 14] [8, 13, 25, 12] :=
  sound part401 _ _ (by decide +kernel)

private def part402 : Cert := (.split 17 (.conflict 14 3) (.split 29 (.conflict 20 3) (.split 32 (.conflict 14 6) (.split 22 (.pack .core [(20,1),(20,2),(6,8),(11,4),(10,6)]) (.split 21 (.split 16 (.pack .left [(11,5),(16,5),(16,4),(0,7),(2,7),(15,4),(3,1)]) (.pack .core [(7,7),(21,3),(11,4)])) (.split 19 (.pack .left [(11,4),(19,4),(4,5),(24,2),(2,4),(1,2)]) (.pack .core [(24,2),(7,8)])))))))

theorem branch402 : Branch [23, 26, 20, 14] [18, 8, 13, 25, 12] :=
  sound part402 _ _ (by decide +kernel)

private def part403 : Cert := (.split 32 (.conflict 14 6) (.split 24 (.split 22 (.conflict 20 2) (.split 28 (.pack .core [(24,2),(16,4),(26,1),(11,3),(9,5)]) (.split 19 (.pack .core [(9,5),(14,5),(11,3),(21,3)]) (.split 17 (.pack .core [(11,3),(14,1),(10,7)]) (.split 21 (.pack .left [(21,3),(11,5),(0,7),(2,4),(3,6)]) (.split 4 (.pack .right [(4,10),(4,11),(24,3)]) (.split 6 (.pack .left [(2,4),(0,3),(1,5)]) (.pack .left [(5,5),(2,9)])))))))) (.split 21 (.pack .core [(19,1),(11,3),(16,5),(7,7),(9,6)]) (.split 11 (.pack .core [(11,3),(26,1),(7,4),(6,8)]) (.pack .core [(14,1),(26,1),(6,8)])))))

theorem branch403 : Branch [26, 20, 14] [23, 18, 8, 13, 25, 12] :=
  sound part403 _ _ (by decide +kernel)

private def part404 : Cert := (.split 11 (.conflict 11 3) (.split 23 (.conflict 14 3) (.split 18 (.split 16 (.conflict 14 2) (.split 19 (.conflict 17 1) (.split 10 (.pack .left [(6,4),(10,4),(5,5),(2,6),(3,7),(0,10),(1,3)]) (.split 24 (.pack .left [(18,2),(15,3),(2,6),(0,9),(3,1),(28,1)]) (.pack .core [(7,7),(6,8)]))))) (.pack .core [(14,1),(19,1),(10,7),(6,1),(27,1)]))))

theorem branch404 : Branch [17, 20, 14] [26, 13, 25, 12] :=
  sound part404 _ _ (by decide +kernel)

private def part405 : Cert := (.split 16 (.conflict 14 2) (.split 10 (.split 22 (.conflict 10 4) (.split 6 (.conflict 6 4) (.pack .core [(18,1),(8,1),(7,8),(27,1)]))) (.split 21 (.pack .left [(18,1),(20,1),(15,3),(2,6),(0,7),(1,10),(3,1),(27,1)]) (.pack .core [(18,2),(6,1),(27,1),(11,4)]))))

theorem branch405 : Branch [18, 20, 14] [17, 26, 13, 25, 12] :=
  sound part405 _ _ (by decide +kernel)

private def part406 : Cert := (.conflict 2 6)

theorem branch406 : Branch [2, 8, 20, 14] [18, 17, 26, 13, 25, 12] :=
  sound part406 _ _ (by decide +kernel)

private def part407 : Cert := (.split 28 (.conflict 16 4) (.split 19 (.pack .left [(9,5),(14,5),(0,8),(19,1),(5,3),(4,2),(15,4)]) (.split 0 (.conflict 0 8) (.split 32 (.conflict 8 8) (.split 11 (.pack .left [(5,3),(8,1),(1,5),(20,1),(3,4)]) (.pack .core [(6,1),(8,7),(21,3)]))))))

theorem branch407 : Branch [16, 24, 8, 20, 14] [2, 18, 17, 26, 13, 25, 12] :=
  sound part407 _ _ (by decide +kernel)

private def part408 : Cert := (.split 19 (.pack .core [(9,5),(14,5),(19,1),(7,4),(19,4)]) (.split 28 (.split 32 (.conflict 20 4) (.split 21 (.pack .left [(7,7),(20,1),(5,3),(21,3),(4,2),(3,6)]) (.split 6 (.split 7 (.pack .left [(5,1),(6,1),(4,2),(6,8),(3,4)]) (.pack .left [(4,2),(5,3),(6,8),(0,3)])) (.pack .left [(5,3),(7,1),(27,1),(1,7)])))) (.split 11 (.split 5 (.conflict 5 3) (.pack .left [(8,1),(1,10),(6,8),(3,4)])) (.pack .core [(6,1),(20,1)]))))

theorem branch408 : Branch [24, 8, 20, 14] [16, 2, 18, 17, 26, 13, 25, 12] :=
  sound part408 _ _ (by decide +kernel)

private def part409 : Cert := (.split 11 (.split 5 (.conflict 5 3) (.split 10 (.pack .left [(8,1),(0,10),(4,2),(1,9),(3,4),(20,1)]) (.split 21 (.pack .left [(19,1),(6,5),(0,7),(1,10),(3,6)]) (.pack .core [(6,1),(11,4),(27,1)])))) (.split 7 (.pack .core [(6,1),(7,7),(8,7),(19,4)]) (.split 22 (.pack .core [(19,1),(8,7),(6,8)]) (.pack .core [(9,6),(28,1)]))))

theorem branch409 : Branch [8, 20, 14] [24, 2, 18, 17, 26, 13, 25, 12] :=
  sound part409 _ _ (by decide +kernel)

private def part410 : Cert := (.split 21 (.split 28 (.pack .core [(7,7),(19,1),(16,4),(28,1),(9,6)]) (.pack .core [(19,1),(21,3),(6,5),(7,8)])) (.split 24 (.pack .core [(16,4),(9,5),(6,8),(7,8)]) (.split 10 (.pack .left [(2,4),(5,5),(0,10),(1,3),(10,6),(19,4)]) (.pack .core [(6,8),(7,4)]))))

theorem branch410 : Branch [20, 14] [8, 18, 17, 26, 13, 25, 12] :=
  sound part410 _ _ (by decide +kernel)

private def part411 : Cert := (.split 9 (.conflict 9 5) (.split 29 (.conflict 14 5) (.split 21 (.pack .core [(15,2),(21,1),(7,7),(21,3),(11,5),(6,4)]) (.split 10 (.split 18 (.pack .core [(6,4),(10,4),(16,1),(24,2),(7,4)]) (.split 28 (.pack .core [(10,6),(24,2),(10,7),(11,4)]) (.pack .core [(10,7),(7,4),(6,8)]))) (.pack .core [(7,4),(22,2),(16,1),(19,4)])))))

theorem branch411 : Branch [19, 24, 14] [20, 13, 25, 12] :=
  sound part411 _ _ (by decide +kernel)

private def part412 : Cert := (.split 18 (.pack .core [(15,3),(18,3),(21,1),(6,4),(7,7),(8,3),(16,5)]) (.split 28 (.split 7 (.conflict 7 7) (.split 30 (.pack .core [(24,2),(21,3),(21,1),(28,1),(14,1)]) (.pack .core [(21,1),(14,1),(26,1),(8,1)]))) (.pack .core [(21,1),(21,3),(10,7),(11,5),(6,1)])))

theorem branch412 : Branch [21, 24, 14] [19, 20, 13, 25, 12] :=
  sound part412 _ _ (by decide +kernel)

end FourTermInterval.Mixed38
