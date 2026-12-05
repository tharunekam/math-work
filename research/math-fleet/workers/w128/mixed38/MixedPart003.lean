import MixedCheck

namespace FourTermInterval.Mixed38

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part46 : Cert := (.split 6 (.pack .left [(0,6),(3,3),(6,8),(5,3),(7,7),(2,9),(19,4)]) (.split 8 (.split 5 (.conflict 5 3) (.split 20 (.split 2 (.conflict 2 6) (.split 28 (.pack .left [(4,8),(7,7),(3,8),(28,1)]) (.split 21 (.pack .left [(18,1),(20,1),(0,4)]) (.pack .left [(0,4),(3,8)])))) (.pack .core [(7,7),(19,4)]))) (.pack .core [(18,1),(27,1)])))

theorem branch46 : Branch [11, 14, 18, 12] [26, 25, 17, 13, 10, 16, 15, 24] :=
  sound part46 _ _ (by decide +kernel)

private def part47 : Cert := (.conflict 14 4)

theorem branch47 : Branch [22, 26, 14, 18, 12] [11, 10, 16, 15, 24] :=
  sound part47 _ _ (by decide +kernel)

private def part48 : Cert := (.split 8 (.conflict 8 6) (.split 23 (.split 17 (.conflict 14 3) (.split 29 (.conflict 20 3) (.split 28 (.pack .left [(13,5),(4,8),(18,1),(25,1),(0,6),(1,2)]) (.pack .core [(18,1),(6,7)])))) (.split 19 (.pack .left [(17,1),(18,1),(5,7),(4,5),(0,6),(25,1),(1,6)]) (.pack .left [(0,6),(4,8),(2,5),(3,9),(25,2),(1,4)]))))

theorem branch48 : Branch [20, 26, 14, 18, 12] [22, 11, 10, 16, 15, 24] :=
  sound part48 _ _ (by decide +kernel)

private def part49 : Cert := (.split 33 (.conflict 12 7) (.split 5 (.conflict 5 7) (.split 21 (.split 23 (.pack .left [(17,2),(19,2),(19,4),(4,5),(8,5),(0,6),(7,7)]) (.split 28 (.pack .core [(7,7),(25,1),(28,1),(9,4)]) (.split 9 (.pack .left [(4,5),(3,3),(9,4),(0,7),(25,2)]) (.pack .left [(0,7),(3,9),(17,4),(2,2)])))) (.split 9 (.pack .left [(4,5),(3,3),(0,9),(2,5),(8,5),(28,1)]) (.split 13 (.pack .left [(3,5),(13,5),(0,6),(1,6),(13,6)]) (.split 29 (.pack .right [(26,1),(23,3),(19,6),(8,9)]) (.pack .left [(0,6),(25,1),(2,5)])))))))

theorem branch49 : Branch [19, 26, 14, 18, 12] [20, 22, 11, 10, 16, 15, 24] :=
  sound part49 _ _ (by decide +kernel)

private def part50 : Cert := (.split 28 (.pack .core [(25,1),(13,5),(7,7),(28,1)]) (.split 6 (.split 0 (.conflict 0 6) (.split 9 (.pack .core [(6,1),(9,4),(23,2)]) (.pack .left [(3,1),(2,5),(8,5),(25,2)]))) (.pack .left [(0,4),(2,5),(3,9),(23,2),(1,4)])))

theorem branch50 : Branch [26, 14, 18, 12] [19, 20, 22, 11, 10, 16, 15, 24] :=
  sound part50 _ _ (by decide +kernel)

private def part51 : Cert := (.split 28 (.split 13 (.conflict 13 5) (.split 20 (.pack .left [(14,3),(4,8),(18,1),(0,6),(2,6),(27,1),(22,3),(1,2)]) (.split 21 (.pack .core [(7,7),(17,2),(21,2),(28,1)]) (.pack .core [(27,1),(19,3),(6,1)])))) (.split 17 (.pack .core [(14,3),(17,2),(7,5),(8,5),(23,2)]) (.pack .core [(8,5),(18,1),(23,2),(6,8)])))

theorem branch51 : Branch [23, 14, 18, 12] [26, 11, 10, 16, 15, 24] :=
  sound part51 _ _ (by decide +kernel)

private def part52 : Cert := (.split 6 (.split 0 (.conflict 0 6) (.split 9 (.split 3 (.conflict 3 3) (.split 7 (.pack .left [(6,1),(4,1),(2,5),(7,7),(6,8),(1,6)]) (.pack .left [(4,5),(6,8),(1,4),(2,6),(25,2)]))) (.pack .core [(6,8),(17,1),(7,7),(25,2)]))) (.split 21 (.pack .core [(18,1),(7,7),(9,4),(25,2)]) (.pack .core [(12,5),(7,6),(28,1)])))

theorem branch52 : Branch [14, 18, 12] [23, 26, 11, 10, 16, 15, 24] :=
  sound part52 _ _ (by decide +kernel)

private def part53 : Cert := (.conflict 6 2)

theorem branch53 : Branch [10, 8, 6, 18, 12] [14, 15, 24] :=
  sound part53 _ _ (by decide +kernel)

private def part54 : Cert := (.conflict 0 6)

theorem branch54 : Branch [0, 8, 6, 18, 12] [10, 14, 15, 24] :=
  sound part54 _ _ (by decide +kernel)

private def part55 : Cert := (.split 20 (.conflict 8 4) (.split 4 (.conflict 4 4) (.split 9 (.split 7 (.conflict 6 1) (.pack .left [(3,3),(6,5),(2,7),(16,1),(1,4),(18,4),(25,2)])) (.split 11 (.pack .left [(1,5),(6,5),(5,1),(16,1),(3,5),(18,4),(23,2)]) (.split 13 (.pack .left [(3,5),(8,5),(5,1),(16,1),(18,4),(25,2)]) (.split 26 (.pack .left [(5,1),(16,1),(18,4),(16,5),(25,1)]) (.pack .left [(5,1),(16,1),(3,9),(23,2)])))))))

theorem branch55 : Branch [16, 8, 6, 18, 12] [0, 10, 14, 15, 24] :=
  sound part55 _ _ (by decide +kernel)

private def part56 : Cert := (.split 23 (.conflict 8 5) (.split 3 (.conflict 3 5) (.split 7 (.pack .left [(5,1),(6,1),(2,2),(7,5),(1,6),(6,7),(28,1)]) (.split 20 (.split 27 (.conflict 6 7) (.pack .left [(18,1),(4,8),(2,3),(18,4),(1,8)])) (.split 25 (.pack .left [(2,2),(13,4),(13,6),(25,1),(1,4)]) (.split 26 (.pack .left [(2,2),(18,4),(5,7),(26,1)]) (.pack .left [(2,2),(1,4),(12,5)])))))))

theorem branch56 : Branch [13, 8, 6, 18, 12] [16, 0, 10, 14, 15, 24] :=
  sound part56 _ _ (by decide +kernel)

private def part57 : Cert := (.split 9 (.conflict 6 1) (.split 5 (.conflict 5 1) (.split 17 (.pack .left [(7,5),(2,5),(17,1),(3,9),(4,7),(26,1)]) (.split 28 (.split 20 (.split 4 (.conflict 4 8) (.split 36 (.conflict 12 8) (.split 23 (.split 33 (.conflict 18 5) (.split 21 (.pack .left [(18,1),(20,1),(21,2),(20,3)]) (.pack .right [(20,3),(28,2),(19,3),(23,4)]))) (.pack .left [(18,1),(25,1),(28,1)])))) (.split 25 (.pack .left [(25,1),(2,2),(19,3),(28,1)]) (.pack .left [(2,2),(26,1),(3,9)]))) (.pack .left [(2,2),(18,1),(18,4),(23,2)])))))

theorem branch57 : Branch [7, 8, 6, 18, 12] [13, 16, 0, 10, 14, 15, 24] :=
  sound part57 _ _ (by decide +kernel)

private def part58 : Cert := (.split 26 (.pack .left [(2,2),(3,3),(18,4),(5,7),(25,1),(17,3),(1,10)]) (.split 25 (.split 11 (.pack .left [(4,7),(2,3),(3,3),(17,1),(21,2),(22,3)]) (.pack .left [(2,2),(3,3),(17,1),(21,2),(22,3)])) (.pack .left [(2,2),(3,3),(17,1),(27,1),(1,10)])))

theorem branch58 : Branch [8, 6, 18, 12] [7, 13, 16, 0, 10, 14, 15, 24] :=
  sound part58 _ _ (by decide +kernel)

private def part59 : Cert := (.conflict 0 6)

theorem branch59 : Branch [0, 6, 18, 12] [8, 14, 15, 24] :=
  sound part59 _ _ (by decide +kernel)

end FourTermInterval.Mixed38
