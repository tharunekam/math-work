import MixedCheck

namespace FourTermInterval.Mixed38

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part413 : Cert := (.split 6 (.split 18 (.conflict 6 4) (.split 8 (.pack .left [(4,2),(2,4),(5,1),(8,1),(3,7),(0,8),(6,8),(26,1)]) (.split 2 (.conflict 2 4) (.split 17 (.pack .left [(3,7),(10,7),(14,1),(6,8),(4,1),(11,6)]) (.pack .left [(6,8),(3,1),(1,5),(26,1),(7,8)]))))) (.split 17 (.pack .core [(10,7),(14,1),(8,3),(10,4),(24,2)]) (.pack .core [(10,4),(24,2),(8,1),(7,8)])))

theorem branch413 : Branch [10, 24, 14] [21, 19, 20, 13, 25, 12] :=
  sound part413 _ _ (by decide +kernel)

private def part414 : Cert := (.split 28 (.split 26 (.conflict 24 2) (.pack .right [(28,2),(24,3),(28,1),(6,8),(18,6),(9,7),(8,3)])) (.split 22 (.pack .core [(6,8),(14,4),(9,7),(8,3)]) (.split 27 (.split 33 (.conflict 24 3) (.split 18 (.split 36 (.conflict 18 6) (.split 16 (.split 23 (.pack .right [(9,7),(16,7),(14,1),(23,4)]) (.pack .core [(14,1),(6,1)])) (.pack .core [(8,3),(7,8)]))) (.pack .core [(14,1),(6,1)]))) (.pack .core [(14,1),(6,1)]))))

theorem branch414 : Branch [30, 24, 14] [10, 21, 19, 20, 13, 25, 12] :=
  sound part414 _ _ (by decide +kernel)

private def part415 : Cert := (.split 11 (.split 17 (.conflict 8 3) (.split 5 (.conflict 5 3) (.split 16 (.pack .left [(0,8),(1,5),(22,2),(3,4),(2,7)]) (.pack .core [(6,1),(22,2)])))) (.pack .core [(6,1),(14,1),(22,2)]))

theorem branch415 : Branch [8, 24, 14] [30, 10, 21, 19, 20, 13, 25, 12] :=
  sound part415 _ _ (by decide +kernel)

private def part416 : Cert := (.split 4 (.split 34 (.conflict 4 10) (.split 6 (.split 5 (.pack .core [(4,1),(14,1),(22,2)]) (.split 15 (.pack .core [(14,1),(22,2),(7,8)]) (.pack .core [(22,2),(11,6)]))) (.pack .core [(14,1),(22,2)]))) (.split 22 (.split 26 (.pack .left [(22,2),(14,4),(14,1),(0,1),(5,2)]) (.split 15 (.pack .core [(14,1),(7,8)]) (.pack .core [(11,6)]))) (.pack .left [(14,1),(0,1),(26,1),(5,2)])))

theorem branch416 : Branch [24, 14] [8, 30, 10, 21, 19, 20, 13, 25, 12] :=
  sound part416 _ _ (by decide +kernel)

private def part417 : Cert := (.conflict 6 4)

theorem branch417 : Branch [18, 10, 6, 14] [24, 20, 13, 25, 12] :=
  sound part417 _ _ (by decide +kernel)

private def part418 : Cert := (.conflict 2 4)

theorem branch418 : Branch [2, 10, 6, 14] [18, 24, 20, 13, 25, 12] :=
  sound part418 _ _ (by decide +kernel)

private def part419 : Cert := (.split 7 (.pack .left [(5,1),(6,1),(4,2),(8,3),(0,7),(6,8),(7,8),(1,9)]) (.split 11 (.pack .left [(8,1),(4,2),(5,3),(8,3),(1,5),(6,8),(11,4)]) (.split 4 (.conflict 4 2) (.split 22 (.pack .left [(6,8),(10,6),(1,7),(0,3),(17,2)]) (.split 28 (.pack .left [(1,9),(14,1),(26,1),(0,3)]) (.pack .left [(14,1),(0,3),(19,4)]))))))

theorem branch419 : Branch [8, 10, 6, 14] [2, 18, 24, 20, 13, 25, 12] :=
  sound part419 _ _ (by decide +kernel)

private def part420 : Cert := (.split 22 (.split 30 (.conflict 6 8) (.split 16 (.pack .left [(4,6),(10,6),(14,1),(1,5),(0,3),(16,5)]) (.split 7 (.split 21 (.pack .left [(0,7),(7,7),(4,1),(15,2),(1,10)]) (.pack .left [(4,1),(0,3),(7,4),(26,1)])) (.pack .left [(3,1),(1,9),(9,6),(11,6)])))) (.split 21 (.pack .core [(7,7),(6,5),(9,6),(17,2)]) (.split 19 (.split 28 (.pack .core [(26,1),(7,4),(9,7)]) (.pack .left [(4,5),(14,1),(19,4),(1,2)])) (.pack .core [(14,1),(26,1)]))))

theorem branch420 : Branch [10, 6, 14] [8, 2, 18, 24, 20, 13, 25, 12] :=
  sound part420 _ _ (by decide +kernel)

private def part421 : Cert := (.split 22 (.split 30 (.conflict 6 8) (.split 11 (.split 8 (.pack .left [(5,3),(8,3),(6,1),(2,2),(14,4),(1,5),(8,7),(3,8)]) (.pack .core [(14,4),(6,5),(7,4),(11,6)])) (.pack .core [(14,4),(6,1),(14,1),(19,4)]))) (.split 7 (.split 21 (.split 28 (.conflict 7 7) (.split 11 (.pack .left [(6,5),(0,7),(4,1),(6,1),(3,4),(1,10),(17,2)]) (.pack .core [(6,1),(14,1),(19,4)]))) (.pack .core [(6,1),(7,8),(26,1),(16,1)])) (.split 11 (.pack .core [(8,3),(6,5),(11,4),(26,1)]) (.split 16 (.pack .core [(14,1),(16,5),(9,7)]) (.pack .core [(26,1),(15,2)])))))

theorem branch421 : Branch [6, 14] [10, 24, 20, 13, 25, 12] :=
  sound part421 _ _ (by decide +kernel)

private def part422 : Cert := (.split 8 (.split 17 (.conflict 8 3) (.split 5 (.conflict 5 3) (.split 10 (.pack .core [(8,1),(10,4),(7,4),(11,5),(27,1)]) (.split 15 (.split 19 (.pack .left [(7,4),(11,4),(4,5),(1,7),(3,8),(11,5)]) (.pack .core [(8,7),(11,5),(7,8)])) (.pack .core [(14,4),(7,7),(19,4)]))))) (.split 19 (.split 15 (.pack .core [(7,4),(11,4),(14,1),(10,4),(9,6)]) (.split 27 (.pack .core [(19,4),(11,5),(10,4),(27,1)]) (.pack .core [(10,4),(17,2),(28,1)]))) (.split 21 (.pack .left [(11,5),(0,7),(1,10),(10,4),(3,6),(5,6),(27,1)]) (.pack .core [(14,1),(10,4),(26,1)]))))

theorem branch422 : Branch [11, 14] [6, 24, 20, 13, 25, 12] :=
  sound part422 _ _ (by decide +kernel)

private def part423 : Cert := (.split 28 (.split 21 (.pack .core [(7,7),(28,1),(10,6),(9,6),(17,2)]) (.pack .core [(14,4),(28,1),(14,1),(7,1)])) (.pack .core [(14,4),(14,1),(7,1),(19,4)]))

theorem branch423 : Branch [14] [11, 6, 24, 20, 13, 25, 12] :=
  sound part423 _ _ (by decide +kernel)

end FourTermInterval.Mixed38
