import MixedCheck

namespace FourTermInterval.Mixed38

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part0 : Cert := (.conflict 12 6)

theorem branch0 : Branch [30, 24, 18, 12] [] :=
  sound part0 _ _ (by decide +kernel)

private def part1 : Cert := (.conflict 6 6)

theorem branch1 : Branch [6, 24, 18, 12] [30] :=
  sound part1 _ _ (by decide +kernel)

private def part2 : Cert := (.conflict 12 4)

theorem branch2 : Branch [20, 16, 24, 18, 12] [6, 30] :=
  sound part2 _ _ (by decide +kernel)

private def part3 : Cert := (.conflict 12 2)

theorem branch3 : Branch [14, 16, 24, 18, 12] [20, 6, 30] :=
  sound part3 _ _ (by decide +kernel)

private def part4 : Cert := (.split 21 (.conflict 12 3) (.split 17 (.conflict 15 1) (.split 9 (.conflict 9 3) (.split 8 (.split 22 (.pack .left [(4,4),(1,7),(8,7),(0,8),(22,1),(22,2),(13,3),(2,3)]) (.split 0 (.conflict 0 8) (.split 13 (.pack .left [(4,4),(3,5),(8,5),(10,1),(24,1),(1,6)]) (.split 32 (.conflict 8 8) (.split 4 (.conflict 4 4) (.pack .left [(24,1),(7,8),(2,3),(1,9)])))))) (.split 19 (.pack .core [(10,3),(16,3),(7,4),(15,4)]) (.pack .core [(10,1),(22,1),(26,1)]))))))

theorem branch4 : Branch [15, 16, 24, 18, 12] [14, 20, 6, 30] :=
  sound part4 _ _ (by decide +kernel)

private def part5 : Cert := (.split 23 (.conflict 8 5) (.split 10 (.pack .left [(10,1),(7,3),(10,3),(4,4),(3,5),(0,8),(18,3),(10,6),(10,7)]) (.split 0 (.conflict 0 8) (.split 19 (.pack .left [(16,1),(13,3),(4,4),(3,5),(18,3),(1,6),(13,6)]) (.split 32 (.conflict 8 8) (.split 4 (.conflict 4 4) (.pack .left [(3,5),(18,3),(22,2),(2,5),(1,4)])))))))

theorem branch5 : Branch [13, 8, 16, 24, 18, 12] [15, 14, 20, 6, 30] :=
  sound part5 _ _ (by decide +kernel)

private def part6 : Cert := (.conflict 0 8)

theorem branch6 : Branch [0, 8, 16, 24, 18, 12] [13, 15, 14, 20, 6, 30] :=
  sound part6 _ _ (by decide +kernel)

private def part7 : Cert := (.split 32 (.conflict 8 8) (.split 4 (.conflict 4 4) (.split 17 (.split 19 (.conflict 16 1) (.pack .left [(2,5),(10,7),(18,3),(22,2),(11,6),(1,8)])) (.split 26 (.split 21 (.pack .left [(18,3),(11,5),(16,5),(21,1),(5,7),(2,8)]) (.split 25 (.pack .left [(23,1),(24,1),(22,2),(5,7),(2,8)]) (.pack .core [(22,2),(7,1),(19,4)]))) (.split 27 (.split 21 (.conflict 18 3) (.split 9 (.pack .left [(7,1),(2,7),(25,2),(3,8)]) (.pack .left [(22,1),(2,3),(1,9)]))) (.split 22 (.pack .left [(21,1),(16,3),(10,6),(2,3)]) (.pack .left [(7,1),(2,3),(19,2)])))))))

theorem branch7 : Branch [8, 16, 24, 18, 12] [0, 13, 15, 14, 20, 6, 30] :=
  sound part7 _ _ (by decide +kernel)

private def part8 : Cert := (.split 19 (.split 17 (.conflict 16 1) (.split 25 (.pack .core [(16,3),(18,3),(7,6),(23,1),(9,1)]) (.split 13 (.pack .core [(10,3),(13,3),(18,3),(13,5)]) (.pack .core [(18,3),(9,1),(22,2)])))) (.split 27 (.pack .core [(18,3),(24,1),(12,5),(9,1),(13,5)]) (.split 10 (.pack .core [(9,1),(7,3),(10,6),(10,7)]) (.pack .core [(16,5),(7,5),(13,5)]))))

theorem branch8 : Branch [16, 24, 18, 12] [8, 15, 14, 20, 6, 30] :=
  sound part8 _ _ (by decide +kernel)

private def part9 : Cert := (.conflict 12 3)

theorem branch9 : Branch [15, 21, 24, 18, 12] [16, 6, 30] :=
  sound part9 _ _ (by decide +kernel)

private def part10 : Cert := (.conflict 18 3)

theorem branch10 : Branch [27, 21, 24, 18, 12] [15, 16, 6, 30] :=
  sound part10 _ _ (by decide +kernel)

private def part11 : Cert := (.split 20 (.conflict 18 2) (.split 23 (.conflict 21 1) (.split 14 (.pack .core [(10,4),(14,4),(11,1),(7,5),(9,5)]) (.pack .core [(22,2),(7,5),(9,1),(13,6)]))))

theorem branch11 : Branch [22, 21, 24, 18, 12] [27, 15, 16, 6, 30] :=
  sound part11 _ _ (by decide +kernel)

private def part12 : Cert := (.split 20 (.conflict 18 1) (.split 14 (.pack .left [(9,5),(14,5),(11,1),(8,2),(17,2),(0,7),(5,7),(1,1)]) (.split 23 (.pack .core [(17,2),(19,2),(8,5),(9,1)]) (.split 26 (.split 10 (.pack .left [(5,7),(2,8),(9,1),(3,7),(1,9),(4,3)]) (.pack .right [(12,7),(19,5),(21,5),(9,4),(11,7)])) (.pack .core [(9,1),(13,4)])))))

theorem branch12 : Branch [19, 21, 24, 18, 12] [22, 27, 15, 16, 6, 30] :=
  sound part12 _ _ (by decide +kernel)

private def part13 : Cert := (.split 13 (.split 17 (.pack .left [(13,4),(9,4),(2,5),(13,5),(10,7),(3,5),(11,1),(5,8)]) (.split 11 (.pack .left [(10,1),(11,1),(7,2),(3,5),(13,5),(4,7),(5,8)]) (.split 23 (.pack .left [(8,5),(13,5),(23,1),(5,8),(4,3),(0,1)]) (.pack .left [(5,8),(3,5),(0,7),(2,8),(4,8)])))) (.split 28 (.split 20 (.pack .right [(20,4),(12,8),(18,5),(7,7),(9,1),(25,3),(8,9)]) (.pack .core [(7,7),(9,1),(23,1)])) (.split 10 (.pack .core [(9,1),(8,2),(10,7)]) (.pack .core [(23,1),(8,3)]))))

theorem branch13 : Branch [21, 24, 18, 12] [19, 22, 27, 15, 16, 6, 30] :=
  sound part13 _ _ (by decide +kernel)

private def part14 : Cert := (.split 20 (.conflict 18 2) (.split 26 (.split 14 (.conflict 14 4) (.split 28 (.conflict 22 2) (.split 25 (.pack .left [(22,1),(24,1),(9,3),(7,5),(4,7),(5,7),(2,8),(3,5)]) (.pack .core [(9,3),(7,5),(10,1),(19,4)])))) (.split 17 (.split 27 (.conflict 12 5) (.pack .core [(7,5),(9,3),(22,1),(10,7),(8,3)])) (.split 14 (.pack .core [(10,4),(11,1),(22,1),(9,3),(14,5)]) (.split 25 (.pack .core [(22,1),(9,3),(19,3),(10,1)]) (.pack .core [(9,3),(10,1),(19,4)]))))))

theorem branch14 : Branch [22, 24, 18, 12] [21, 16, 6, 30] :=
  sound part14 _ _ (by decide +kernel)

private def part15 : Cert := (.conflict 9 3)

theorem branch15 : Branch [15, 9, 24, 18, 12] [22, 21, 16, 6, 30] :=
  sound part15 _ _ (by decide +kernel)

end FourTermInterval.Mixed38
