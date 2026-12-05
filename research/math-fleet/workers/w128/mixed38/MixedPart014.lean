import MixedCheck

namespace FourTermInterval.Mixed38

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part184 : Cert := (.split 22 (.split 23 (.conflict 20 1) (.split 19 (.conflict 19 1) (.split 30 (.pack .core [(21,3),(6,8),(15,5),(28,1),(7,2)]) (.pack .core [(7,7),(22,3),(6,7),(8,7)])))) (.split 14 (.pack .right [(7,7),(14,7),(11,1),(21,3),(9,5),(25,3),(6,9)]) (.split 27 (.pack .right [(21,3),(21,2),(9,6),(6,7),(27,2),(11,8)]) (.split 30 (.split 3 (.conflict 3 9) (.split 25 (.pack .core [(15,5),(28,1),(19,2),(6,1)]) (.pack .left [(28,1),(6,3),(2,3),(1,6)]))) (.split 29 (.pack .right [(21,4),(19,5),(13,8),(6,3)]) (.pack .core [(19,2),(6,3)]))))))

theorem branch184 : Branch [21, 24, 28, 20, 12] [32, 4, 36, 26, 16, 17, 10, 18] :=
  sound part184 _ _ (by decide +kernel)

private def part185 : Cert := (.split 31 (.pack .right [(22,3),(25,3),(13,6),(25,2),(15,5),(31,2),(6,1)]) (.pack .core [(19,3),(15,5),(11,1),(23,2),(6,1)]))

theorem branch185 : Branch [25, 24, 28, 20, 12] [21, 32, 4, 36, 26, 16, 17, 10, 18] :=
  sound part185 _ _ (by decide +kernel)

private def part186 : Cert := (.split 13 (.split 14 (.pack .left [(11,1),(12,1),(9,5),(2,6),(6,7),(28,1),(1,2)]) (.split 27 (.pack .core [(6,7),(27,1),(7,2),(15,4)]) (.split 9 (.pack .core [(7,2),(6,3),(28,1)]) (.pack .core [(28,1),(7,4)])))) (.split 29 (.split 19 (.pack .right [(14,5),(19,5),(27,1),(29,2),(6,3)]) (.split 30 (.pack .left [(27,1),(28,1),(2,9),(3,3),(8,7)]) (.split 11 (.split 2 (.conflict 2 9) (.split 15 (.pack .left [(6,3),(3,4),(8,7)]) (.pack .left [(3,3),(5,3)]))) (.pack .left [(3,3),(2,6),(7,8)])))) (.split 6 (.pack .core [(6,3),(6,8),(19,4)]) (.pack .core [(9,5),(7,8)]))))

theorem branch186 : Branch [24, 28, 20, 12] [25, 21, 32, 4, 36, 26, 16, 17, 10, 18] :=
  sound part186 _ _ (by decide +kernel)

private def part187 : Cert := (.conflict 4 8)

theorem branch187 : Branch [4, 28, 20, 12] [24, 17, 10, 18] :=
  sound part187 _ _ (by decide +kernel)

private def part188 : Cert := (.conflict 12 8)

theorem branch188 : Branch [36, 28, 20, 12] [4, 24, 17, 10, 18] :=
  sound part188 _ _ (by decide +kernel)

private def part189 : Cert := (.split 22 (.conflict 22 3) (.split 29 (.pack .core [(28,1),(25,2),(20,3),(8,4),(13,6),(6,3),(7,7)]) (.split 34 (.conflict 25 3) (.split 19 (.split 13 (.conflict 13 6) (.pack .right [(19,6),(12,7),(19,4),(15,5),(8,4),(14,7)])) (.split 30 (.pack .right [(15,5),(20,5),(25,1),(30,1),(8,4),(11,1)]) (.pack .core [(25,1),(8,4),(11,1),(6,3)]))))))

theorem branch189 : Branch [31, 25, 28, 20, 12] [36, 4, 24, 17, 10, 18] :=
  sound part189 _ _ (by decide +kernel)

private def part190 : Cert := (.split 30 (.split 15 (.conflict 15 5) (.split 26 (.pack .right [(25,1),(20,5),(26,2),(8,6),(22,4),(20,3),(12,7),(11,5)]) (.split 21 (.pack .right [(20,5),(20,1),(8,4),(7,7),(28,2),(21,4),(6,7)]) (.pack .core [(27,1),(19,3),(8,4),(11,1)])))) (.split 19 (.pack .core [(19,3),(25,1),(19,2),(8,4),(7,6),(6,3)]) (.pack .core [(25,1),(8,4),(11,1),(20,1),(6,3)])))

theorem branch190 : Branch [25, 28, 20, 12] [31, 36, 4, 24, 17, 10, 18] :=
  sound part190 _ _ (by decide +kernel)

private def part191 : Cert := (.split 26 (.conflict 8 6) (.split 16 (.conflict 8 4) (.split 21 (.pack .core [(7,7),(11,1),(19,1),(27,1),(6,3)]) (.split 2 (.conflict 2 6) (.split 13 (.pack .left [(11,1),(12,1),(6,7),(28,1),(1,4)]) (.pack .left [(5,3),(6,1),(27,1),(1,7)]))))))

theorem branch191 : Branch [8, 14, 28, 20, 12] [25, 36, 4, 24, 17, 10, 18] :=
  sound part191 _ _ (by decide +kernel)

private def part192 : Cert := (.split 21 (.pack .right [(7,7),(14,7),(11,1),(19,1),(14,6),(27,1),(6,3),(28,3)]) (.split 13 (.pack .core [(11,1),(12,1),(6,7),(28,1),(13,3)]) (.split 26 (.split 32 (.conflict 14 6) (.split 29 (.pack .left [(26,1),(20,3),(28,1),(5,7),(2,9),(3,3)]) (.pack .right [(12,7),(6,3),(16,6),(23,4)]))) (.split 30 (.pack .left [(27,1),(6,8),(9,7),(0,1),(7,4)]) (.pack .left [(6,3),(2,9),(1,2),(19,4)])))))

theorem branch192 : Branch [14, 28, 20, 12] [8, 25, 36, 4, 24, 17, 10, 18] :=
  sound part192 _ _ (by decide +kernel)

private def part193 : Cert := (.split 29 (.split 26 (.pack .core [(26,1),(20,3),(28,1),(8,4),(19,1),(6,3)]) (.split 30 (.pack .left [(27,1),(28,1),(8,4),(2,9),(3,9),(6,3),(1,6)]) (.pack .core [(8,4),(20,1),(6,7),(7,4)]))) (.split 16 (.split 8 (.conflict 8 4) (.split 22 (.pack .right [(16,6),(13,3),(20,1),(26,2),(6,3),(31,2)]) (.pack .core [(6,3),(11,5),(19,4)]))) (.split 19 (.split 26 (.pack .right [(12,7),(19,1),(26,2),(6,3),(28,3),(11,8)]) (.pack .core [(19,1),(6,3),(19,4)])) (.pack .right [(26,2),(20,1),(13,7),(6,3),(31,2)]))))

theorem branch193 : Branch [28, 20, 12] [14, 25, 36, 4, 24, 17, 10, 18] :=
  sound part193 _ _ (by decide +kernel)

private def part194 : Cert := (.conflict 8 4)

theorem branch194 : Branch [8, 16, 20, 12] [28, 17, 10, 18] :=
  sound part194 _ _ (by decide +kernel)

private def part195 : Cert := (.split 24 (.conflict 12 4) (.split 13 (.split 14 (.pack .core [(11,1),(12,1),(13,3),(6,7),(16,5),(9,7)]) (.pack .core [(13,3),(6,7),(7,2),(20,3),(15,5)])) (.split 23 (.split 21 (.pack .core [(20,1),(19,2),(20,3),(6,5),(9,7)]) (.pack .core [(20,3),(9,7),(16,3),(7,8)])) (.split 26 (.split 21 (.pack .core [(11,5),(16,5),(19,1),(6,3)]) (.split 19 (.split 33 (.conflict 12 7) (.split 5 (.conflict 5 7) (.split 25 (.pack .left [(16,3),(15,5),(25,2),(4,5),(1,5)]) (.pack .right [(14,6),(6,10),(7,4),(22,4)])))) (.pack .core [(6,3),(25,2)]))) (.pack .core [(19,1),(6,3),(25,2)])))))

theorem branch195 : Branch [16, 20, 12] [8, 28, 17, 10, 18] :=
  sound part195 _ _ (by decide +kernel)

end FourTermInterval.Mixed38
