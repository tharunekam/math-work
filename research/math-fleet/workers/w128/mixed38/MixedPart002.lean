import MixedCheck

namespace FourTermInterval.Mixed38

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part30 : Cert := (.split 23 (.split 19 (.split 27 (.conflict 15 4) (.pack .core [(11,4),(13,5),(7,8),(16,3),(20,3)])) (.pack .core [(13,5),(7,8),(18,4),(23,2),(8,4)])) (.split 22 (.pack .core [(18,4),(16,2),(8,7),(22,3),(7,4)]) (.split 25 (.split 11 (.pack .left [(4,7),(3,4),(15,5),(0,6),(25,1),(2,3),(13,6)]) (.pack .core [(15,5),(25,1),(7,6)])) (.pack .core [(7,4),(8,4),(26,1)]))))

theorem branch30 : Branch [15, 18, 12] [10, 17, 14, 21, 9, 24] :=
  sound part30 _ _ (by decide +kernel)

private def part31 : Cert := (.conflict 12 2)

theorem branch31 : Branch [16, 14, 18, 12] [15, 24] :=
  sound part31 _ _ (by decide +kernel)

private def part32 : Cert := (.conflict 6 4)

theorem branch32 : Branch [6, 10, 14, 18, 12] [16, 15, 24] :=
  sound part32 _ _ (by decide +kernel)

private def part33 : Cert := (.conflict 10 4)

theorem branch33 : Branch [22, 10, 14, 18, 12] [6, 16, 15, 24] :=
  sound part33 _ _ (by decide +kernel)

private def part34 : Cert := (.conflict 8 2)

theorem branch34 : Branch [8, 10, 14, 18, 12] [22, 6, 16, 15, 24] :=
  sound part34 _ _ (by decide +kernel)

private def part35 : Cert := (.split 13 (.conflict 10 1) (.split 9 (.conflict 9 1) (.split 26 (.split 20 (.pack .left [(11,3),(2,8),(18,1),(20,3),(4,7),(0,10),(1,2)]) (.split 19 (.pack .left [(5,7),(2,8),(4,7),(3,8),(1,9),(17,2)]) (.pack .left [(2,8),(4,7),(26,1),(5,6),(0,7)]))) (.pack .core [(11,3),(7,7),(23,2)]))))

theorem branch35 : Branch [11, 10, 14, 18, 12] [8, 22, 6, 16, 15, 24] :=
  sound part35 _ _ (by decide +kernel)

private def part36 : Cert := (.split 26 (.split 19 (.split 20 (.pack .left [(17,1),(18,1),(5,7),(2,8),(20,3),(4,5),(1,9),(0,10)]) (.pack .right [(12,7),(10,8),(10,9),(17,2),(26,3),(7,6),(9,9)])) (.split 34 (.conflict 10 8) (.split 2 (.conflict 2 8) (.split 20 (.split 23 (.pack .left [(14,3),(20,3),(13,5),(0,10),(21,2),(1,3)]) (.pack .left [(4,8),(0,10),(1,2),(25,2),(9,4)])) (.split 28 (.pack .core [(25,1),(13,5),(7,7)]) (.split 29 (.pack .core [(23,2),(9,4)]) (.pack .left [(1,3),(0,9),(3,9)]))))))) (.split 28 (.pack .core [(13,5),(7,7),(17,1),(27,1)]) (.split 17 (.pack .core [(17,1),(9,4),(23,2)]) (.pack .core [(18,1),(23,2)]))))

theorem branch36 : Branch [10, 14, 18, 12] [11, 8, 22, 6, 16, 15, 24] :=
  sound part36 _ _ (by decide +kernel)

private def part37 : Cert := (.conflict 11 1)

theorem branch37 : Branch [13, 11, 14, 18, 12] [10, 16, 15, 24] :=
  sound part37 _ _ (by decide +kernel)

private def part38 : Cert := (.split 20 (.conflict 11 3) (.split 8 (.conflict 8 3) (.split 22 (.pack .core [(14,4),(7,5),(12,5),(11,6),(6,8)]) (.split 23 (.split 29 (.conflict 11 6) (.split 5 (.conflict 5 6) (.split 25 (.pack .left [(4,7),(17,2),(2,5),(0,6),(1,8)]) (.split 21 (.pack .left [(17,2),(2,5),(0,6),(3,9)]) (.pack .left [(2,5),(0,6),(19,4)]))))) (.split 25 (.pack .left [(4,7),(17,4),(2,5),(0,6),(1,8),(25,1)]) (.pack .left [(2,5),(0,6),(4,5),(3,9),(26,1)]))))))

theorem branch38 : Branch [17, 11, 14, 18, 12] [13, 10, 16, 15, 24] :=
  sound part38 _ _ (by decide +kernel)

private def part39 : Cert := (.conflict 11 7)

theorem branch39 : Branch [32, 25, 11, 14, 18, 12] [17, 13, 10, 16, 15, 24] :=
  sound part39 _ _ (by decide +kernel)

private def part40 : Cert := (.conflict 4 7)

theorem branch40 : Branch [4, 25, 11, 14, 18, 12] [32, 17, 13, 10, 16, 15, 24] :=
  sound part40 _ _ (by decide +kernel)

private def part41 : Cert := (.split 22 (.conflict 14 4) (.split 19 (.split 27 (.pack .right [(25,1),(12,7),(11,8),(18,1),(23,2),(19,6),(9,9)]) (.split 5 (.conflict 5 7) (.split 21 (.pack .left [(18,1),(19,2),(0,6),(7,7),(3,9)]) (.split 33 (.conflict 12 7) (.split 20 (.pack .right [(8,6),(20,3),(20,5),(19,6)]) (.pack .core [(6,1),(28,1)])))))) (.split 27 (.pack .core [(25,1),(21,2),(25,2),(8,6)]) (.split 8 (.pack .core [(8,6),(6,1),(28,1)]) (.pack .left [(0,6),(5,2),(20,3),(3,9)])))))

theorem branch41 : Branch [26, 25, 11, 14, 18, 12] [4, 32, 17, 13, 10, 16, 15, 24] :=
  sound part41 _ _ (by decide +kernel)

private def part42 : Cert := (.pack .left [(18,1),(21,2),(5,3),(0,6),(7,7),(3,9),(1,10)])

theorem branch42 : Branch [21, 25, 11, 14, 18, 12] [26, 4, 32, 17, 13, 10, 16, 15, 24] :=
  sound part42 _ _ (by decide +kernel)

private def part43 : Cert := (.split 29 (.pack .left [(23,2),(25,2),(27,1),(5,3),(0,6),(3,8)]) (.split 19 (.pack .left [(3,8),(5,3),(19,3),(19,4),(0,6)]) (.pack .core [(22,3),(6,1)])))

theorem branch43 : Branch [27, 25, 11, 14, 18, 12] [21, 26, 4, 32, 17, 13, 10, 16, 15, 24] :=
  sound part43 _ _ (by decide +kernel)

private def part44 : Cert := (.split 6 (.pack .left [(0,6),(3,3),(5,3),(6,8),(2,9)]) (.split 8 (.split 5 (.conflict 5 3) (.split 20 (.split 2 (.conflict 2 6) (.split 28 (.pack .left [(19,3),(28,1)]) (.split 30 (.split 35 (.conflict 20 5) (.split 3 (.pack .right [(3,11),(25,4)]) (.pack .left []))) (.pack .left [])))) (.pack .left [(19,3),(0,1)]))) (.pack .left [(5,2),(19,3),(2,9)])))

theorem branch44 : Branch [25, 11, 14, 18, 12] [27, 21, 26, 4, 32, 17, 13, 10, 16, 15, 24] :=
  sound part44 _ _ (by decide +kernel)

private def part45 : Cert := (.split 22 (.conflict 14 4) (.split 20 (.split 8 (.conflict 8 6) (.split 19 (.pack .left [(18,1),(5,7),(20,3),(4,5),(0,6),(3,8)]) (.pack .left [(20,3),(0,6),(4,8),(5,2),(3,9)]))) (.split 19 (.split 5 (.conflict 5 7) (.split 27 (.pack .left [(3,8),(26,1),(19,4),(4,5),(0,6)]) (.split 33 (.conflict 12 7) (.split 6 (.pack .left [(0,6),(3,3),(2,2),(7,7)]) (.pack .left [(4,5),(0,7),(28,1)]))))) (.pack .core [(26,1),(6,1)]))))

theorem branch45 : Branch [26, 11, 14, 18, 12] [25, 17, 13, 10, 16, 15, 24] :=
  sound part45 _ _ (by decide +kernel)

end FourTermInterval.Mixed38
