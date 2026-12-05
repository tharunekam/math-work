import MixedCheck

namespace FourTermInterval.Mixed38

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part148 : Cert := (.split 16 (.pack .core [(8,4),(12,4),(13,3),(11,6),(9,7)]) (.split 11 (.split 29 (.conflict 11 6) (.split 15 (.pack .left [(11,2),(11,4),(5,6),(22,1),(6,3),(1,7)]) (.split 5 (.conflict 5 6) (.split 28 (.split 25 (.pack .left [(22,1),(19,3),(22,3),(4,8)]) (.split 4 (.conflict 4 8) (.split 36 (.conflict 12 8) (.split 32 (.pack .left [(20,4),(2,10)]) (.split 33 (.pack .left [(0,11),(3,10)]) (.pack .right [(28,3)])))))) (.pack .left [(22,1),(3,3),(0,4)]))))) (.pack .core [(22,1),(13,2),(28,1)])))

theorem branch148 : Branch [20, 23, 22, 17, 12] [14, 26, 21, 7, 27, 10, 18] :=
  sound part148 _ _ (by decide +kernel)

private def part149 : Cert := (.split 19 (.conflict 17 2) (.split 24 (.conflict 21 1) (.split 29 (.pack .core [(17,4),(11,6),(9,4),(8,7),(28,1)]) (.split 13 (.pack .core [(9,4),(13,4),(11,1),(16,5)]) (.pack .core [(11,5),(22,3),(6,3)])))))

theorem branch149 : Branch [21, 23, 22, 17, 12] [20, 7, 27, 10, 18] :=
  sound part149 _ _ (by decide +kernel)

private def part150 : Cert := (.split 11 (.split 29 (.conflict 11 6) (.split 13 (.split 15 (.conflict 11 2) (.split 14 (.conflict 11 1) (.split 5 (.conflict 5 6) (.split 25 (.pack .left [(22,1),(13,3),(22,3),(1,8),(0,4)]) (.pack .left [(13,3),(4,9),(22,2),(3,3)]))))) (.pack .core [(22,1),(8,3),(11,4),(9,7)]))) (.split 25 (.split 24 (.conflict 22 1) (.split 19 (.pack .left [(16,3),(19,3),(13,2),(5,7),(1,8),(0,4),(6,8)]) (.pack .core [(22,3),(12,1),(9,7)]))) (.pack .core [(8,7),(13,3),(22,2),(6,8)])))

theorem branch150 : Branch [23, 22, 17, 12] [21, 20, 7, 27, 10, 18] :=
  sound part150 _ _ (by decide +kernel)

private def part151 : Cert := (.pack .core [(12,1),(11,2),(13,2),(6,3),(13,4),(8,7),(20,2)])

theorem branch151 : Branch [15, 13, 22, 17, 12] [23, 7, 27, 10, 18] :=
  sound part151 _ _ (by decide +kernel)

private def part152 : Cert := (.split 25 (.conflict 13 4) (.split 9 (.conflict 9 4) (.split 16 (.pack .left [(13,3),(11,1),(4,4),(12,4),(16,5),(5,8),(3,9)]) (.pack .left [(11,1),(19,1),(5,8),(3,9),(4,9),(22,2)]))))

theorem branch152 : Branch [21, 13, 22, 17, 12] [15, 23, 7, 27, 10, 18] :=
  sound part152 _ _ (by decide +kernel)

private def part153 : Cert := (.split 16 (.split 19 (.conflict 13 3) (.split 20 (.pack .core [(8,4),(12,4),(11,1),(22,3)]) (.split 8 (.split 4 (.conflict 4 4) (.split 11 (.pack .left [(11,1),(2,3),(1,5),(0,8),(22,3)]) (.pack .left [(5,4),(0,8),(22,3),(6,8)]))) (.pack .left [(11,1),(5,4),(4,9),(22,2),(0,1)])))) (.split 14 (.pack .left [(11,1),(5,4),(6,8),(4,9),(20,2),(19,3),(0,1)]) (.split 31 (.split 25 (.pack .left [(22,3),(13,6),(4,9),(5,4),(20,2),(0,1)]) (.pack .left [(4,9),(5,4),(28,1),(20,2),(0,1)])) (.pack .core [(20,2),(19,3)]))))

theorem branch153 : Branch [13, 22, 17, 12] [21, 15, 23, 7, 27, 10, 18] :=
  sound part153 _ _ (by decide +kernel)

private def part154 : Cert := (.split 20 (.pack .core [(19,1),(20,2),(11,3),(8,4),(6,3),(22,3)]) (.split 25 (.pack .core [(16,3),(22,3),(17,4),(6,3),(8,3)]) (.split 8 (.split 15 (.pack .left [(1,7),(8,7),(14,1),(15,2),(6,3),(0,4),(22,2)]) (.split 26 (.pack .left [(22,2),(8,3),(0,4),(5,7),(3,3),(16,5)]) (.pack .core [(8,3),(28,1)]))) (.pack .core [(22,2),(15,2),(6,8)]))))

theorem branch154 : Branch [22, 17, 12] [13, 23, 7, 27, 10, 18] :=
  sound part154 _ _ (by decide +kernel)

private def part155 : Cert := (.conflict 11 6)

theorem branch155 : Branch [29, 11, 23, 17, 12] [22, 10, 18] :=
  sound part155 _ _ (by decide +kernel)

private def part156 : Cert := (.split 20 (.conflict 11 3) (.split 13 (.conflict 11 1) (.split 8 (.conflict 8 3) (.split 19 (.pack .left [(17,2),(11,4),(5,6),(19,4),(2,5),(4,5),(23,1),(1,5)]) (.split 5 (.conflict 5 6) (.split 16 (.pack .core [(14,1),(6,5),(9,7),(23,1)]) (.pack .core [(23,1),(6,3),(7,7)])))))))

theorem branch156 : Branch [14, 11, 23, 17, 12] [29, 22, 10, 18] :=
  sound part156 _ _ (by decide +kernel)

private def part157 : Cert := (.split 15 (.conflict 11 4) (.split 21 (.conflict 17 2) (.split 5 (.conflict 5 6) (.split 27 (.split 31 (.conflict 19 4) (.split 26 (.pack .left [(17,3),(3,8),(23,1),(2,5),(0,4),(1,5)]) (.pack .left [(3,8),(2,5),(0,4),(12,4),(1,8)]))) (.split 26 (.pack .right [(17,3),(12,7),(23,1),(8,9),(7,2),(26,2),(6,10)]) (.pack .left [(2,5),(3,3),(0,4),(12,4),(13,6)]))))))

theorem branch157 : Branch [19, 11, 23, 17, 12] [14, 29, 22, 10, 18] :=
  sound part157 _ _ (by decide +kernel)

private def part158 : Cert := (.split 5 (.conflict 5 6) (.split 16 (.split 20 (.pack .left [(17,3),(8,4),(12,4),(11,2),(1,5),(2,5),(9,7),(4,8)]) (.split 9 (.pack .left [(2,7),(9,7),(7,2),(3,3),(4,4),(11,5),(1,8)]) (.split 21 (.pack .left [(6,5),(11,5),(11,2),(21,2),(4,4),(2,5)]) (.pack .left [(11,2),(4,4),(1,5),(2,5),(23,1)])))) (.split 13 (.split 15 (.conflict 11 2) (.split 9 (.pack .left [(7,2),(9,4),(3,3),(17,3),(1,8),(0,4)]) (.split 20 (.pack .left [(17,3),(13,4),(2,5),(6,7),(4,8)]) (.pack .left [(13,4),(2,5),(0,4),(24,2)])))) (.split 26 (.pack .left [(17,3),(23,1),(2,5),(3,3),(0,4),(1,10)]) (.split 7 (.pack .left [(2,5),(3,4),(6,1),(21,2),(4,8)]) (.pack .core [(21,2),(6,3)]))))))

theorem branch158 : Branch [11, 23, 17, 12] [19, 14, 29, 22, 10, 18] :=
  sound part158 _ _ (by decide +kernel)

end FourTermInterval.Mixed38
