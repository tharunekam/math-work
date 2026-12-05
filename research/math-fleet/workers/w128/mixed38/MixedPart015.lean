import MixedCheck

namespace FourTermInterval.Mixed38

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part196 : Cert := (.split 8 (.conflict 8 6) (.split 19 (.split 24 (.pack .core [(20,2),(9,5),(14,5),(11,1),(23,1),(21,3)]) (.split 13 (.pack .left [(11,1),(12,1),(5,7),(19,1),(20,3),(4,5),(1,6),(13,6)]) (.split 32 (.conflict 14 6) (.pack .right [(12,7),(19,1),(20,3),(19,6),(11,8),(6,3)])))) (.split 32 (.conflict 14 6) (.split 13 (.pack .core [(11,1),(12,1),(20,2),(20,3),(6,7)]) (.split 24 (.pack .core [(20,2),(23,1),(6,3),(21,3)]) (.split 23 (.pack .core [(20,3),(20,1),(6,3)]) (.pack .core [(6,3),(25,2)])))))))

theorem branch196 : Branch [14, 26, 20, 12] [16, 28, 17, 10, 18] :=
  sound part196 _ _ (by decide +kernel)

private def part197 : Cert := (.split 23 (.pack .left [(20,3),(5,7),(19,1),(23,1),(11,4),(19,4),(3,3),(0,4),(1,6)]) (.split 33 (.conflict 12 7) (.split 5 (.conflict 5 7) (.split 22 (.pack .left [(19,1),(20,2),(1,6),(15,5),(0,4),(2,9),(3,3)]) (.split 25 (.pack .left [(24,1),(15,5),(7,6),(3,3),(0,4),(2,9)]) (.pack .left [(2,9),(3,3),(1,6),(0,4),(21,3)]))))))

theorem branch197 : Branch [19, 26, 20, 12] [14, 16, 28, 17, 10, 18] :=
  sound part197 _ _ (by decide +kernel)

private def part198 : Cert := (.split 23 (.split 29 (.conflict 20 3) (.split 22 (.pack .core [(20,2),(20,1),(15,5),(6,7)]) (.split 25 (.pack .core [(23,1),(21,2),(15,5)]) (.pack .core [(6,3),(21,3)])))) (.split 22 (.split 24 (.conflict 20 2) (.split 30 (.split 34 (.conflict 22 4) (.split 15 (.pack .left [(15,5),(6,3),(1,7),(3,9),(2,9),(4,9)]) (.pack .right [(20,5),(29,1),(27,3),(6,1)]))) (.pack .core [(6,3),(25,2)]))) (.split 6 (.split 9 (.pack .left [(3,3),(6,3),(6,1),(6,7),(0,2),(1,10)]) (.pack .core [(6,7),(15,5)])) (.pack .left [(24,1),(0,4),(2,9),(3,9),(1,4)]))))

theorem branch198 : Branch [26, 20, 12] [19, 14, 16, 28, 17, 10, 18] :=
  sound part198 _ _ (by decide +kernel)

private def part199 : Cert := (.split 27 (.split 6 (.conflict 6 7) (.split 34 (.conflict 13 7) (.split 15 (.pack .core [(12,1),(9,2),(15,4),(15,5),(8,7)]) (.split 11 (.pack .left [(11,1),(7,2),(2,9),(3,8),(1,10),(0,4),(22,1)]) (.split 25 (.pack .core [(21,2),(25,2),(7,6)]) (.pack .core [(19,4),(21,3)])))))) (.split 14 (.split 11 (.conflict 11 1) (.pack .core [(12,1),(13,6),(20,1),(6,1)])) (.split 25 (.split 19 (.pack .left [(7,6),(13,6),(19,1),(15,5),(3,3),(0,4),(2,9)]) (.pack .core [(15,5),(20,1),(7,2)])) (.split 9 (.pack .core [(7,2),(6,3),(19,1)]) (.pack .core [(19,1),(7,8)])))))

theorem branch199 : Branch [13, 20, 12] [26, 16, 28, 17, 10, 18] :=
  sound part199 _ _ (by decide +kernel)

private def part200 : Cert := (.split 22 (.split 23 (.conflict 20 1) (.split 19 (.conflict 19 1) (.split 30 (.pack .left [(3,9),(21,3),(15,5),(6,8),(0,4),(2,9)]) (.pack .core [(6,3),(25,2)])))) (.split 30 (.split 3 (.conflict 3 9) (.split 25 (.pack .core [(15,5),(19,2),(21,3),(6,1)]) (.split 27 (.pack .left [(21,3),(9,6),(0,4),(19,4),(2,9)]) (.pack .core [(6,3),(14,5)])))) (.split 15 (.split 9 (.pack .left [(6,3),(3,6),(9,6),(5,2),(19,2),(0,4)]) (.pack .core [(21,2),(7,4)])) (.pack .core [(19,2),(6,1)]))))

theorem branch200 : Branch [21, 20, 12] [13, 26, 16, 28, 17, 10, 18] :=
  sound part200 _ _ (by decide +kernel)

private def part201 : Cert := (.split 15 (.pack .core [(6,3),(15,5),(7,4),(8,7)]) (.split 8 (.split 14 (.pack .core [(6,8),(9,5),(23,2)]) (.pack .core [(6,1),(22,1)])) (.pack .core [(19,4),(6,8)])))

theorem branch201 : Branch [20, 12] [21, 13, 26, 16, 28, 17, 10, 18] :=
  sound part201 _ _ (by decide +kernel)

private def part202 : Cert := (.conflict 12 7)

theorem branch202 : Branch [33, 26, 19, 12] [20, 17, 10, 18] :=
  sound part202 _ _ (by decide +kernel)

private def part203 : Cert := (.conflict 5 7)

theorem branch203 : Branch [5, 26, 19, 12] [33, 20, 17, 10, 18] :=
  sound part203 _ _ (by decide +kernel)

private def part204 : Cert := (.split 24 (.conflict 23 1) (.split 21 (.conflict 19 2) (.split 27 (.pack .left [(25,1),(23,2),(15,4),(19,4),(16,3),(7,6),(3,8),(0,4)]) (.split 13 (.pack .core [(7,6),(13,6),(11,1),(13,3),(6,3)]) (.pack .core [(16,3),(11,4),(6,1),(28,1)])))))

theorem branch204 : Branch [23, 25, 26, 19, 12] [5, 33, 20, 17, 10, 18] :=
  sound part204 _ _ (by decide +kernel)

private def part205 : Cert := (.split 28 (.split 22 (.conflict 19 3) (.split 27 (.conflict 25 1) (.split 31 (.pack .right [(25,3),(13,6),(19,6),(28,1),(16,5),(6,3),(24,4)]) (.pack .core [(24,2),(7,6),(6,3),(11,5)])))) (.split 13 (.pack .left [(7,6),(13,6),(11,1),(24,1),(16,3),(6,3),(0,4),(3,9)]) (.split 16 (.pack .right [(16,3),(24,1),(11,5),(19,6),(7,9),(6,10),(26,3)]) (.split 24 (.split 27 (.conflict 24 1) (.split 14 (.pack .left [(9,5),(14,5),(0,4),(7,4),(6,8)]) (.split 29 (.pack .right [(19,5),(26,3),(19,6),(6,3)]) (.pack .left [(3,3),(0,4),(7,4)])))) (.split 31 (.pack .right [(19,6),(25,2),(21,5),(6,3),(22,4)]) (.pack .core [(7,4),(6,8)]))))))

theorem branch205 : Branch [25, 26, 19, 12] [23, 5, 33, 20, 17, 10, 18] :=
  sound part205 _ _ (by decide +kernel)

private def part206 : Cert := (.split 11 (.pack .core [(11,4),(7,4),(6,3),(11,1),(11,5),(24,2),(8,7)]) (.pack .core [(6,3),(15,4),(12,1),(8,7),(24,2),(16,5)]))

theorem branch206 : Branch [15, 26, 19, 12] [25, 5, 33, 20, 17, 10, 18] :=
  sound part206 _ _ (by decide +kernel)

end FourTermInterval.Mixed38
