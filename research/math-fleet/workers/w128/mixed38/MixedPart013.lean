import MixedCheck

namespace FourTermInterval.Mixed38

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part170 : Cert := (.split 8 (.conflict 6 1) (.split 15 (.conflict 6 3) (.split 3 (.conflict 3 3) (.split 25 (.pack .left [(1,8),(5,2),(17,4),(25,1),(4,5),(12,4)]) (.split 11 (.split 5 (.conflict 5 2) (.split 16 (.pack .left [(1,5),(6,5),(11,3),(26,1)]) (.pack .left [(11,3),(1,10),(26,1)]))) (.pack .left [(4,1),(12,4),(0,7),(26,1)]))))))

theorem branch170 : Branch [6, 9, 7, 17, 12] [2, 13, 23, 22, 10, 18] :=
  sound part170 _ _ (by decide +kernel)

private def part171 : Cert := (.split 25 (.split 33 (.conflict 9 8) (.split 1 (.conflict 1 8) (.split 21 (.pack .left [(17,4),(15,2),(7,7),(5,2),(3,9),(0,4),(24,1)]) (.split 16 (.split 20 (.pack .left [(8,4),(12,4),(14,1),(3,2),(4,8),(25,2)]) (.pack .left [(14,1),(3,2),(4,4),(24,1),(28,1)])) (.pack .left [(3,2),(24,1),(11,3),(0,4),(28,1)]))))) (.split 11 (.split 5 (.conflict 5 2) (.split 14 (.pack .left [(8,3),(11,3),(14,1),(4,5),(0,7),(26,1)]) (.pack .left [(3,4),(0,4),(12,4),(1,10),(26,1)]))) (.pack .core [(9,5),(9,6),(8,4),(28,1)])))

theorem branch171 : Branch [9, 7, 17, 12] [6, 2, 13, 23, 22, 10, 18] :=
  sound part171 _ _ (by decide +kernel)

private def part172 : Cert := (.split 14 (.pack .left [(0,7),(7,7),(8,3),(15,2),(3,9),(17,4),(12,4),(4,1)]) (.split 27 (.pack .right [(7,10),(21,3),(15,2),(17,4),(6,5),(12,8),(8,9),(31,1)]) (.pack .left [(15,2),(17,4),(3,9),(4,1),(8,4),(1,10)])))

theorem branch172 : Branch [21, 7, 17, 12] [9, 2, 13, 23, 22, 10, 18] :=
  sound part172 _ _ (by decide +kernel)

private def part173 : Cert := (.split 8 (.split 16 (.split 20 (.conflict 8 4) (.pack .left [(4,4),(14,1),(0,8),(5,1),(3,8),(28,1)])) (.split 26 (.pack .left [(5,1),(8,6),(0,4),(24,1),(7,4),(28,1)]) (.split 11 (.pack .left [(8,3),(5,1),(0,4),(3,4),(27,1)]) (.split 6 (.split 5 (.conflict 5 1) (.pack .left [(0,4),(14,5),(15,5)])) (.pack .left [(0,4),(1,2),(27,1)]))))) (.split 27 (.split 37 (.conflict 7 10) (.split 28 (.pack .right [(25,1),(27,1),(12,8),(14,1),(11,8),(31,1)]) (.pack .right [(14,1),(24,1),(27,2),(11,8),(30,2)]))) (.split 20 (.pack .left [(11,3),(12,4),(4,8),(1,2),(15,5)]) (.pack .core [(14,1),(28,1)]))))

theorem branch173 : Branch [7, 17, 12] [21, 9, 2, 13, 23, 22, 10, 18] :=
  sound part173 _ _ (by decide +kernel)

private def part174 : Cert := (.split 16 (.split 8 (.conflict 8 4) (.split 24 (.conflict 12 4) (.split 28 (.pack .core [(14,1),(25,1),(28,1),(6,5)]) (.pack .core [(11,3),(15,5),(16,5)])))) (.split 28 (.split 36 (.conflict 12 8) (.pack .right [(20,4),(11,3),(9,8),(28,3),(27,1),(8,9),(15,2)])) (.split 14 (.pack .core [(11,3),(8,6),(15,2),(25,2)]) (.split 25 (.pack .core [(17,4),(15,5),(24,1)]) (.pack .left [(0,4),(3,9),(2,9),(6,3),(5,7)])))))

theorem branch174 : Branch [20, 17, 12] [7, 13, 23, 22, 10, 18] :=
  sound part174 _ _ (by decide +kernel)

private def part175 : Cert := (.split 19 (.split 33 (.conflict 12 7) (.split 5 (.conflict 5 7) (.split 21 (.split 15 (.conflict 15 2) (.split 16 (.pack .left [(11,5),(16,5),(4,4),(17,4),(3,9),(9,5)]) (.pack .left [(3,9),(17,4),(1,10),(9,5),(0,4)]))) (.split 8 (.pack .left [(4,4),(8,3),(24,1),(6,3),(28,1),(0,1)]) (.pack .core [(14,1),(24,1),(28,1)]))))) (.pack .core [(8,3),(17,4),(6,3),(24,2)]))

theorem branch175 : Branch [26, 17, 12] [20, 7, 13, 23, 22, 10, 18] :=
  sound part175 _ _ (by decide +kernel)

private def part176 : Cert := (.split 9 (.split 25 (.split 33 (.conflict 9 8) (.split 1 (.conflict 1 8) (.split 6 (.split 15 (.conflict 6 3) (.split 3 (.conflict 3 3) (.split 29 (.pack .left [(17,4),(25,2),(0,2),(8,3)]) (.pack .left [(0,2),(8,3),(21,3)])))) (.split 21 (.pack .left [(17,4),(9,6),(3,9),(4,4),(9,5)]) (.pack .core [(14,1),(25,2)]))))) (.pack .core [(6,3),(8,3),(27,1)])) (.split 21 (.pack .core [(15,2),(17,4),(8,3)]) (.pack .core [(14,1),(27,1)])))

theorem branch176 : Branch [17, 12] [26, 20, 7, 13, 23, 22, 10, 18] :=
  sound part176 _ _ (by decide +kernel)

private def part177 : Cert := (.conflict 12 4)

theorem branch177 : Branch [16, 24, 28, 20, 12] [17, 10, 18] :=
  sound part177 _ _ (by decide +kernel)

private def part178 : Cert := (.conflict 20 2)

theorem branch178 : Branch [22, 26, 24, 28, 20, 12] [16, 17, 10, 18] :=
  sound part178 _ _ (by decide +kernel)

private def part179 : Cert := (.conflict 24 2)

theorem branch179 : Branch [30, 26, 24, 28, 20, 12] [22, 16, 17, 10, 18] :=
  sound part179 _ _ (by decide +kernel)

private def part180 : Cert := (.split 32 (.conflict 20 4) (.split 27 (.pack .core [(24,1),(26,1),(8,6),(6,7),(9,6),(19,4)]) (.split 36 (.conflict 12 8) (.split 4 (.conflict 4 8) (.split 19 (.split 14 (.pack .left [(9,5),(14,5),(8,6),(5,7),(11,1),(23,1),(7,7)]) (.split 33 (.conflict 12 7) (.split 5 (.conflict 5 7) (.split 23 (.pack .left [(23,1),(20,3),(11,4),(3,3),(1,6)]) (.pack .right [(19,5),(6,3),(7,6)]))))) (.split 14 (.pack .core [(8,6),(11,1),(23,1),(7,7)]) (.split 23 (.pack .left [(23,1),(20,3),(3,3),(7,8),(2,3)]) (.pack .right [(6,3),(25,3),(13,8)]))))))))

theorem branch180 : Branch [26, 24, 28, 20, 12] [30, 22, 16, 17, 10, 18] :=
  sound part180 _ _ (by decide +kernel)

private def part181 : Cert := (.conflict 12 8)

theorem branch181 : Branch [36, 24, 28, 20, 12] [26, 16, 17, 10, 18] :=
  sound part181 _ _ (by decide +kernel)

private def part182 : Cert := (.conflict 4 8)

theorem branch182 : Branch [4, 24, 28, 20, 12] [36, 26, 16, 17, 10, 18] :=
  sound part182 _ _ (by decide +kernel)

private def part183 : Cert := (.conflict 20 4)

theorem branch183 : Branch [32, 24, 28, 20, 12] [4, 36, 26, 16, 17, 10, 18] :=
  sound part183 _ _ (by decide +kernel)

end FourTermInterval.Mixed38
