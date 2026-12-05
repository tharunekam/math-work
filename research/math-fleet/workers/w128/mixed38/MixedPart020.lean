import MixedCheck

namespace FourTermInterval.Mixed38

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part265 : Cert := (.split 28 (.conflict 25 1) (.split 24 (.conflict 24 1) (.split 18 (.split 22 (.pack .left [(14,4),(18,4),(16,2),(4,7),(8,7),(2,8),(0,9),(1,2)]) (.split 9 (.split 11 (.pack .left [(4,7),(0,9),(8,1),(5,2),(9,2),(1,8),(2,9)]) (.pack .right [(9,9),(26,3),(25,4),(10,8),(6,1),(15,1)])) (.pack .right [(10,8),(11,7),(25,4),(15,5),(6,10),(8,9)]))) (.split 20 (.split 15 (.pack .core [(10,5),(15,5),(8,6),(6,7)]) (.pack .right [(6,7),(8,6),(20,5),(25,4),(7,9),(17,5)])) (.pack .right [(26,3),(25,4),(22,4),(6,10),(7,1),(11,2)])))))

theorem branch265 : Branch [26, 29, 27, 25] [21, 31, 23, 19, 12] :=
  sound part265 _ _ (by decide +kernel)

private def part266 : Cert := (.split 28 (.conflict 27 1) (.split 20 (.pack .core [(15,5),(6,7),(18,2),(11,3),(7,1)]) (.split 33 (.pack .core [(24,3),(9,8),(8,7),(7,3)]) (.split 18 (.split 9 (.split 36 (.conflict 9 9) (.split 11 (.pack .left [(4,7),(0,9),(8,1),(5,2),(9,2),(1,8),(6,8)]) (.pack .core [(6,1),(15,1),(10,4)]))) (.split 11 (.pack .right [(11,7),(18,6),(6,4),(8,7),(7,10)]) (.pack .core [(15,1),(6,4)]))) (.split 22 (.pack .core [(8,7),(6,8),(7,2)]) (.pack .core [(6,1),(13,1)]))))))

theorem branch266 : Branch [30, 29, 27, 25] [26, 21, 31, 23, 19, 12] :=
  sound part266 _ _ (by decide +kernel)

private def part267 : Cert := (.split 17 (.split 33 (.conflict 9 8) (.split 1 (.conflict 1 8) (.split 18 (.split 11 (.split 13 (.pack .left [(7,2),(9,2),(5,4),(4,7),(0,9),(8,1),(11,3)]) (.pack .left [(4,7),(0,9),(8,1),(15,1),(5,2),(11,3)])) (.pack .right [(9,9),(15,1),(17,5),(7,10),(6,4),(13,7)])) (.split 7 (.pack .right [(7,10),(6,1),(7,2),(17,5),(7,9),(10,5)]) (.pack .core [(8,1),(14,1),(6,7)]))))) (.split 18 (.split 11 (.pack .left [(4,7),(0,9),(8,1),(5,2),(9,2),(2,9),(1,5)]) (.pack .core [(6,4),(8,7),(16,4)])) (.pack .core [(6,1),(9,2),(16,4)])))

theorem branch267 : Branch [9, 29, 27, 25] [30, 26, 21, 31, 23, 19, 12] :=
  sound part267 _ _ (by decide +kernel)

private def part268 : Cert := (.split 15 (.split 22 (.split 8 (.conflict 8 7) (.split 36 (.conflict 15 7) (.split 20 (.pack .core [(10,5),(16,2),(6,7)]) (.pack .core [(10,6),(11,2)])))) (.split 20 (.pack .core [(10,5),(6,7),(14,1)]) (.split 16 (.pack .left [(13,1),(15,1),(3,4),(0,5),(2,2)]) (.pack .core [(11,2)])))) (.pack .core [(6,7),(8,3),(10,6)]))

theorem branch268 : Branch [29, 27, 25] [9, 30, 26, 21, 31, 23, 19, 12] :=
  sound part268 _ _ (by decide +kernel)

private def part269 : Cert := (.conflict 24 1)

theorem branch269 : Branch [24, 26, 27, 25] [29, 19, 12] :=
  sound part269 _ _ (by decide +kernel)

private def part270 : Cert := (.conflict 25 1)

theorem branch270 : Branch [28, 26, 27, 25] [24, 29, 19, 12] :=
  sound part270 _ _ (by decide +kernel)

private def part271 : Cert := (.split 23 (.conflict 21 2) (.split 15 (.split 9 (.conflict 9 6) (.split 16 (.pack .core [(11,5),(16,5),(13,1),(15,1),(10,5)]) (.split 20 (.pack .core [(10,5),(15,5),(13,4),(8,6)]) (.split 33 (.conflict 15 6) (.split 17 (.pack .core [(13,4),(8,3),(18,4)]) (.split 18 (.pack .left [(18,4),(4,7),(2,8),(0,7),(3,5)]) (.pack .core [(6,8)]))))))) (.split 16 (.pack .core [(11,5),(16,5),(13,4),(14,2),(6,1)]) (.split 17 (.pack .core [(13,4),(11,3),(18,4),(7,1)]) (.pack .core [(14,4),(6,7),(7,1)])))))

theorem branch271 : Branch [21, 26, 27, 25] [28, 24, 29, 19, 12] :=
  sound part271 _ _ (by decide +kernel)

private def part272 : Cert := (.split 14 (.conflict 14 4) (.split 30 (.conflict 18 4) (.split 9 (.pack .left [(0,9),(16,2),(1,8),(2,8),(4,7),(8,5),(3,2)]) (.split 10 (.split 34 (.conflict 10 8) (.pack .right [(11,7),(10,5),(23,4),(7,10),(6,10)])) (.pack .core [(16,2),(8,5)])))))

theorem branch272 : Branch [22, 18, 26, 27, 25] [21, 28, 24, 29, 19, 12] :=
  sound part272 _ _ (by decide +kernel)

private def part273 : Cert := (.split 9 (.split 17 (.pack .left [(1,8),(0,9),(15,1),(17,3),(5,4),(4,7),(2,8),(6,1)]) (.split 10 (.pack .left [(2,8),(0,9),(7,1),(6,4),(10,5),(4,7),(1,4)]) (.pack .core [(6,1),(9,2),(14,2)]))) (.split 10 (.pack .right [(10,8),(6,4),(10,5),(11,7),(7,3),(27,3),(23,4)]) (.split 11 (.split 4 (.conflict 4 7) (.pack .right [(11,7),(8,6),(7,9),(27,3),(11,2),(23,4)])) (.pack .core [(15,1),(8,5)]))))

theorem branch273 : Branch [18, 26, 27, 25] [22, 21, 28, 24, 29, 19, 12] :=
  sound part273 _ _ (by decide +kernel)

private def part274 : Cert := (.split 14 (.pack .core [(8,6),(11,3),(10,5),(6,7),(9,7)]) (.pack .core [(15,5),(6,7),(17,3),(7,1)]))

theorem branch274 : Branch [20, 26, 27, 25] [18, 21, 28, 24, 29, 19, 12] :=
  sound part274 _ _ (by decide +kernel)

private def part275 : Cert := (.split 9 (.split 1 (.conflict 1 8) (.split 33 (.conflict 9 8) (.split 7 (.pack .core [(7,1),(7,2),(7,8),(6,8)]) (.split 8 (.split 11 (.pack .left [(8,1),(8,3),(9,2),(2,3),(0,3)]) (.split 35 (.conflict 8 9) (.split 22 (.pack .right [(17,5),(22,4),(14,1)]) (.pack .left [(5,4),(14,1),(2,2)])))) (.pack .core [(9,2),(9,7)]))))) (.split 22 (.pack .right [(17,5),(7,10),(22,4),(8,9),(6,10),(11,2)]) (.split 7 (.pack .core [(7,3),(7,8)]) (.pack .left [(14,1),(5,6),(0,1),(4,2)]))))

theorem branch275 : Branch [17, 26, 27, 25] [20, 18, 21, 28, 24, 29, 19, 12] :=
  sound part275 _ _ (by decide +kernel)

private def part276 : Cert := (.split 7 (.pack .core [(6,1),(7,3),(7,8)]) (.pack .core [(8,1),(13,1)]))

theorem branch276 : Branch [26, 27, 25] [17, 20, 18, 21, 28, 24, 29, 19, 12] :=
  sound part276 _ _ (by decide +kernel)

private def part277 : Cert := (.conflict 21 2)

theorem branch277 : Branch [23, 21, 27, 25] [26, 29, 19, 12] :=
  sound part277 _ _ (by decide +kernel)

end FourTermInterval.Mixed38
