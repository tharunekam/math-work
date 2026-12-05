import MixedCheck

namespace FourTermInterval.Mixed38

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part207 : Cert := (.split 28 (.split 30 (.conflict 24 2) (.pack .core [(22,2),(14,5),(19,4),(11,5),(6,1)])) (.split 14 (.pack .core [(14,5),(9,5),(11,1),(19,4),(6,8)]) (.split 16 (.pack .core [(13,3),(11,5),(19,4),(6,1)]) (.split 29 (.pack .right [(19,5),(23,3),(21,5),(11,8),(6,1)]) (.pack .left [(21,1),(3,3),(0,4),(1,6)])))))

theorem branch207 : Branch [24, 26, 19, 12] [15, 25, 5, 33, 20, 17, 10, 18] :=
  sound part207 _ _ (by decide +kernel)

private def part208 : Cert := (.split 16 (.split 21 (.pack .left [(11,5),(16,5),(13,3),(4,4),(3,9),(26,1),(0,7)]) (.split 22 (.split 13 (.conflict 13 3) (.split 30 (.pack .left [(4,4),(9,7),(6,8),(26,1),(0,1)]) (.pack .left [(4,4),(1,5),(26,1),(2,7)]))) (.pack .core [(11,1),(26,1),(9,7)]))) (.split 27 (.pack .left [(26,1),(19,4),(3,8),(0,4),(1,6),(6,8)]) (.pack .core [(11,1),(6,1),(28,1)])))

theorem branch208 : Branch [26, 19, 12] [24, 15, 25, 5, 33, 20, 17, 10, 18] :=
  sound part208 _ _ (by decide +kernel)

private def part209 : Cert := (.split 13 (.pack .core [(7,6),(13,6),(11,1),(19,2),(13,3),(6,3),(27,1)]) (.split 22 (.pack .core [(16,3),(19,3),(22,1),(25,2),(7,4),(6,8)]) (.split 23 (.pack .core [(19,2),(19,4),(11,4),(14,5),(9,7)]) (.split 31 (.split 37 (.conflict 19 6) (.split 29 (.pack .core [(25,2),(28,1),(14,5),(6,3)]) (.split 9 (.pack .right [(6,3),(25,3),(9,5),(30,1),(11,8)]) (.pack .core [(7,4),(21,3)])))) (.pack .core [(7,4),(9,5),(27,1)])))))

theorem branch209 : Branch [25, 19, 12] [26, 20, 17, 10, 18] :=
  sound part209 _ _ (by decide +kernel)

private def part210 : Cert := (.split 15 (.split 11 (.pack .core [(7,4),(11,4),(11,1),(6,3),(8,7),(21,3)]) (.split 9 (.split 6 (.conflict 6 3) (.pack .core [(9,5),(15,4),(13,3),(28,1)])) (.split 13 (.pack .core [(12,1),(13,3),(15,4),(28,1)]) (.pack .core [(15,4),(8,7),(7,7)])))) (.split 24 (.split 14 (.pack .core [(14,5),(9,5),(11,1),(19,4),(7,7)]) (.split 27 (.pack .core [(21,3),(19,4),(13,3),(6,1)]) (.pack .core [(21,1),(6,1),(28,1)]))) (.split 11 (.split 27 (.pack .left [(3,8),(11,1),(19,4),(27,1),(5,2),(0,4),(1,5)]) (.pack .core [(11,1),(6,5),(28,1)])) (.pack .core [(13,3),(19,4),(6,1)]))))

theorem branch210 : Branch [19, 12] [25, 26, 20, 17, 10, 18] :=
  sound part210 _ _ (by decide +kernel)

private def part211 : Cert := (.conflict 6 3)

theorem branch211 : Branch [6, 9, 15, 12] [19, 20, 17, 10, 18] :=
  sound part211 _ _ (by decide +kernel)

private def part212 : Cert := (.split 11 (.conflict 9 2) (.pack .core [(12,1),(9,6),(7,8),(8,7),(24,2)]))

theorem branch212 : Branch [13, 9, 15, 12] [6, 19, 20, 17, 10, 18] :=
  sound part212 _ _ (by decide +kernel)

private def part213 : Cert := (.split 27 (.conflict 9 6) (.split 3 (.conflict 3 6) (.split 22 (.pack .core [(21,1),(8,7),(22,3),(11,5)]) (.split 31 (.pack .left [(16,5),(7,8),(1,10),(28,1),(0,4)]) (.pack .left [(5,2),(0,4),(2,7),(24,2)])))))

theorem branch213 : Branch [21, 9, 15, 12] [13, 6, 19, 20, 17, 10, 18] :=
  sound part213 _ _ (by decide +kernel)

private def part214 : Cert := (.split 22 (.split 8 (.split 29 (.conflict 8 7) (.split 1 (.conflict 1 7) (.split 16 (.pack .left [(4,4),(2,7),(0,8),(3,2),(22,3)]) (.split 11 (.split 7 (.pack .left [(5,2),(3,4),(0,4),(7,8)]) (.pack .left [(2,3),(0,4),(22,1)])) (.pack .left [(0,4),(22,1),(3,2)]))))) (.split 29 (.pack .core [(22,2),(25,2),(9,7)]) (.split 23 (.pack .core [(22,1),(9,7)]) (.pack .core [(22,2)])))) (.split 23 (.pack .core [(9,7),(7,8),(23,1)]) (.pack .core [(24,1),(28,1)])))

theorem branch214 : Branch [9, 15, 12] [21, 13, 6, 19, 20, 17, 10, 18] :=
  sound part214 _ _ (by decide +kernel)

private def part215 : Cert := (.split 13 (.conflict 12 1) (.split 21 (.split 28 (.pack .core [(7,7),(21,1),(25,1),(28,1),(6,5)]) (.split 27 (.pack .core [(21,2),(21,3),(6,5),(8,7)]) (.pack .core [(8,7),(6,5),(7,8)]))) (.split 22 (.pack .core [(6,8),(8,7),(22,2),(7,8)]) (.split 24 (.split 6 (.split 33 (.conflict 6 9) (.split 4 (.pack .core [(4,4),(23,1),(27,1)]) (.split 25 (.split 26 (.pack .left [(23,1),(24,1),(24,2),(5,1),(1,5)]) (.pack .core [(7,8),(27,1)])) (.pack .core [(24,2),(7,8)])))) (.pack .core [(23,1),(27,1)])) (.pack .core [(7,8),(25,1)])))))

theorem branch215 : Branch [14, 15, 12] [9, 19, 20, 17, 10, 18] :=
  sound part215 _ _ (by decide +kernel)

private def part216 : Cert := (.split 29 (.split 8 (.conflict 8 7) (.split 36 (.conflict 15 7) (.split 31 (.pack .core [(28,1),(25,2),(7,8),(16,5)]) (.pack .core [(22,2),(23,2),(6,5)])))) (.split 8 (.split 1 (.conflict 1 7) (.split 24 (.pack .left [(22,1),(0,8),(22,2),(5,1),(21,3),(4,9)]) (.split 4 (.pack .left [(0,4),(4,4),(2,2),(4,9),(3,4)]) (.split 32 (.pack .left [(2,10),(5,1),(26,2),(21,2)]) (.pack .core [(7,8),(6,5),(25,1)]))))) (.split 24 (.split 23 (.pack .core [(21,1),(22,1),(22,2)]) (.pack .core [(22,2),(21,3)])) (.pack .core [(22,3),(6,5)]))))

theorem branch216 : Branch [22, 15, 12] [14, 9, 19, 20, 17, 10, 18] :=
  sound part216 _ _ (by decide +kernel)

private def part217 : Cert := (.split 31 (.split 23 (.pack .core [(7,8),(23,1),(28,1),(6,5)]) (.split 29 (.pack .core [(28,1),(25,2),(16,5)]) (.split 21 (.pack .core [(16,5),(21,3)]) (.pack .core [(24,1)])))) (.pack .core [(23,1),(27,1),(6,5)]))

theorem branch217 : Branch [15, 12] [22, 14, 9, 19, 20, 17, 10, 18] :=
  sound part217 _ _ (by decide +kernel)

end FourTermInterval.Mixed38
