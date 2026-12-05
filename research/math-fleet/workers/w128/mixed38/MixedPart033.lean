import MixedCheck

namespace FourTermInterval.Mixed38

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part424 : Cert := (.split 30 (.conflict 24 2) (.split 22 (.conflict 22 2) (.split 20 (.split 16 (.conflict 16 4) (.split 32 (.conflict 20 4) (.split 23 (.pack .core [(17,3),(20,3),(18,1),(7,8),(8,1)]) (.pack .core [(26,1),(10,7),(18,1),(6,1)])))) (.split 29 (.split 27 (.conflict 26 1) (.split 32 (.pack .core [(23,3),(8,8),(15,3),(10,7)]) (.pack .right [(19,5),(29,2),(15,3),(11,6),(6,10),(7,1)]))) (.split 10 (.pack .right [(24,4),(10,7),(10,8),(10,9),(7,1),(11,5),(6,9)]) (.pack .core [(15,3),(6,1),(19,4)]))))))

theorem branch424 : Branch [26, 28, 24] [14, 13, 25, 12] :=
  sound part424 _ _ (by decide +kernel)

private def part425 : Cert := (.split 16 (.conflict 16 4) (.split 32 (.conflict 20 4) (.split 18 (.split 22 (.conflict 18 2) (.split 21 (.pack .core [(18,1),(15,3),(18,3),(28,1),(6,1)]) (.split 19 (.pack .right [(17,1),(18,5),(19,5),(18,6),(10,9),(7,4)]) (.pack .core [(27,1),(10,7),(6,1)])))) (.split 10 (.split 19 (.pack .left [(1,9),(19,1),(5,5),(3,7),(0,10),(7,1),(19,4),(2,9)]) (.pack .core [(10,7),(7,1),(20,1),(27,1)])) (.split 21 (.pack .core [(19,1),(21,3),(6,1),(11,6)]) (.pack .core [(27,1),(6,1),(11,4)]))))))

theorem branch425 : Branch [20, 28, 24] [26, 14, 13, 25, 12] :=
  sound part425 _ _ (by decide +kernel)

private def part426 : Cert := (.split 27 (.split 30 (.split 21 (.conflict 21 3) (.pack .right [(27,1),(24,3),(28,2),(18,6),(11,8),(16,7),(10,7),(6,1)])) (.split 21 (.pack .core [(18,3),(21,1),(9,6),(6,5),(10,7)]) (.split 19 (.pack .right [(15,4),(24,4),(19,5),(11,8),(10,9),(16,1),(6,1)]) (.pack .core [(10,6),(6,1),(11,6)])))) (.split 10 (.split 19 (.split 1 (.conflict 1 9) (.split 17 (.pack .left [(3,7),(10,7),(16,1),(15,2),(7,1),(5,6),(0,2)]) (.pack .core [(10,6),(7,1),(28,1),(15,3)]))) (.pack .core [(10,6),(10,7),(7,1),(15,3)])) (.pack .core [(21,1),(28,1),(6,1),(15,1)])))

theorem branch426 : Branch [28, 24] [20, 26, 14, 13, 25, 12] :=
  sound part426 _ _ (by decide +kernel)

private def part427 : Cert := (.split 18 (.conflict 18 3) (.split 30 (.conflict 21 3) (.split 15 (.split 9 (.conflict 9 6) (.split 19 (.pack .left [(15,2),(15,4),(19,1),(7,4),(0,5),(16,5),(1,1)]) (.pack .core [(21,1),(6,5),(10,7)]))) (.split 23 (.pack .core [(21,1),(17,2),(20,3),(6,5)]) (.pack .core [(19,1),(6,5),(10,7)])))))

theorem branch427 : Branch [27, 21, 24] [28, 14, 13, 25, 12] :=
  sound part427 _ _ (by decide +kernel)

private def part428 : Cert := (.split 22 (.pack .core [(21,1),(19,1),(15,3),(11,5),(10,7),(6,1)]) (.split 15 (.split 18 (.conflict 15 3) (.split 17 (.pack .core [(15,2),(10,7),(17,3),(6,5)]) (.split 6 (.pack .core [(6,5),(6,1),(20,3)]) (.pack .core [(7,4),(16,5)])))) (.pack .core [(18,1),(11,5),(10,7),(6,1)])))

theorem branch428 : Branch [21, 24] [27, 28, 14, 13, 25, 12] :=
  sound part428 _ _ (by decide +kernel)

private def part429 : Cert := (.conflict 8 8)

theorem branch429 : Branch [32, 16, 8, 24] [21, 28, 14, 13, 25, 12] :=
  sound part429 _ _ (by decide +kernel)

private def part430 : Cert := (.conflict 0 8)

theorem branch430 : Branch [0, 16, 8, 24] [32, 21, 28, 14, 13, 25, 12] :=
  sound part430 _ _ (by decide +kernel)

private def part431 : Cert := (.split 9 (.conflict 6 1) (.split 5 (.conflict 5 1) (.split 15 (.split 11 (.pack .left [(3,4),(7,4),(1,5),(15,1),(2,2),(8,7)]) (.split 22 (.pack .left [(1,7),(8,7),(15,1),(2,2),(20,2)]) (.pack .right [(6,9),(15,1),(7,8),(6,10),(19,5)]))) (.pack .left [(2,2),(1,5),(18,2),(3,7),(19,4)]))))

theorem branch431 : Branch [7, 6, 16, 8, 24] [0, 32, 21, 28, 14, 13, 25, 12] :=
  sound part431 _ _ (by decide +kernel)

private def part432 : Cert := (.split 10 (.pack .right [(8,1),(10,7),(6,9),(6,10),(16,2),(19,5),(16,7)]) (.split 15 (.split 22 (.pack .left [(1,7),(8,7),(15,1),(2,2),(20,2),(11,4)]) (.split 33 (.conflict 6 9) (.split 17 (.pack .right [(15,1),(8,9),(16,7),(19,5)]) (.split 11 (.split 1 (.conflict 1 5) (.split 23 (.pack .left [(11,4),(2,2),(9,7)]) (.pack .left [(2,2),(3,8)]))) (.pack .core [(15,4)]))))) (.pack .left [(2,2),(1,5),(16,1),(20,2),(9,7)])))

theorem branch432 : Branch [6, 16, 8, 24] [7, 0, 32, 21, 28, 14, 13, 25, 12] :=
  sound part432 _ _ (by decide +kernel)

private def part433 : Cert := (.split 22 (.split 20 (.pack .core [(16,2),(20,2),(8,7),(7,1),(19,4)]) (.split 15 (.pack .left [(1,7),(8,7),(15,1),(4,6),(2,3),(15,4)]) (.split 10 (.pack .left [(4,6),(7,1),(3,7),(2,3),(18,4)]) (.pack .core [(16,1),(9,7)])))) (.split 17 (.split 10 (.pack .left [(3,7),(10,7),(7,1),(15,1),(2,3),(17,3)]) (.split 18 (.pack .core [(15,1),(16,1),(17,3)]) (.pack .core [(17,3),(7,4)]))) (.split 9 (.pack .right [(7,1),(9,7),(19,5),(9,9),(31,2)]) (.pack .core [(20,3),(7,4)]))))

theorem branch433 : Branch [16, 8, 24] [6, 0, 32, 21, 28, 14, 13, 25, 12] :=
  sound part433 _ _ (by decide +kernel)

private def part434 : Cert := (.split 17 (.split 31 (.conflict 10 7) (.split 3 (.conflict 3 7) (.split 9 (.pack .core [(7,1),(8,1),(17,1),(8,7)]) (.pack .left [(4,2),(5,6),(0,10),(8,7),(2,8)])))) (.split 9 (.pack .left [(8,1),(7,1),(4,2),(0,10),(8,7),(2,8),(19,4)]) (.split 6 (.split 4 (.conflict 4 2) (.split 15 (.pack .left [(5,1),(1,7),(11,4),(2,8),(0,10)]) (.pack .left [(5,1),(18,2),(0,1),(19,4)]))) (.pack .left [(0,10),(8,7),(1,3),(2,3),(19,4)]))))

theorem branch434 : Branch [10, 8, 24] [16, 21, 28, 14, 13, 25, 12] :=
  sound part434 _ _ (by decide +kernel)

end FourTermInterval.Mixed38
