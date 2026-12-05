import MixedCheck

namespace FourTermInterval.Mixed38

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part322 : Cert := (.split 32 (.conflict 11 7) (.split 4 (.conflict 4 7) (.split 16 (.split 21 (.pack .right [(6,5),(11,5),(14,2),(21,4),(7,9),(8,1),(13,5),(18,6)]) (.split 7 (.split 9 (.pack .left [(5,2),(7,2),(8,1),(1,5),(2,7),(14,2),(24,2)]) (.pack .left [(14,2),(7,3),(1,5),(23,1),(2,3),(28,1)])) (.pack .core [(14,2),(8,1),(23,1),(28,1)]))) (.split 8 (.split 13 (.pack .left [(8,5),(3,5),(7,2),(5,3),(2,9),(1,10),(24,2)]) (.split 14 (.pack .left [(5,3),(8,1),(2,6),(23,1),(0,7),(28,1)]) (.pack .core [(8,1),(23,1),(28,1)]))) (.pack .core [(23,1),(7,2),(6,4),(28,1)])))))

theorem branch322 : Branch [18, 11, 25] [15, 22, 17, 27, 19, 12] :=
  sound part322 _ _ (by decide +kernel)

private def part323 : Cert := (.split 21 (.split 26 (.conflict 11 5) (.split 6 (.conflict 6 5) (.pack .core [(16,4),(7,3),(9,7)]))) (.split 7 (.split 9 (.pack .core [(7,2),(6,1),(9,7),(16,4)]) (.pack .core [(7,3),(23,1),(28,1)])) (.pack .core [(8,1),(23,1),(28,1)])))

theorem branch323 : Branch [16, 11, 25] [18, 15, 22, 17, 27, 19, 12] :=
  sound part323 _ _ (by decide +kernel)

private def part324 : Cert := (.split 29 (.split 21 (.split 33 (.conflict 21 4) (.split 13 (.split 5 (.conflict 5 8) (.split 37 (.conflict 13 8) (.split 31 (.pack .left [(1,10),(28,1),(7,2),(2,9),(23,1),(4,2)]) (.split 7 (.pack .left [(7,2),(4,3),(0,7),(2,9),(23,1)]) (.pack .core [(8,1),(23,1)]))))) (.pack .left [(2,9),(1,10),(8,1),(23,1),(0,7),(3,1)]))) (.pack .core [(8,1),(23,1),(28,1)])) (.pack .core [(8,1),(23,1),(7,7)]))

theorem branch324 : Branch [11, 25] [16, 18, 15, 22, 17, 27, 19, 12] :=
  sound part324 _ _ (by decide +kernel)

private def part325 : Cert := (.split 23 (.pack .core [(23,1),(20,3),(9,7),(8,5),(7,7)]) (.split 28 (.split 30 (.pack .core [(24,2),(28,1),(8,6),(7,3)]) (.split 31 (.split 34 (.conflict 25 3) (.split 21 (.pack .right [(16,5),(21,5),(21,4),(7,7),(20,4)]) (.pack .core [(16,4),(6,1)]))) (.pack .core [(16,4),(7,7)]))) (.split 14 (.pack .core [(8,6),(6,4),(16,5)]) (.pack .core [(16,5),(6,1)]))))

theorem branch325 : Branch [26, 25] [11, 15, 22, 17, 27, 19, 12] :=
  sound part325 _ _ (by decide +kernel)

private def part326 : Cert := (.split 7 (.split 16 (.pack .core [(7,3),(6,1),(14,2),(28,1)]) (.split 6 (.pack .core [(6,1),(6,4),(28,1)]) (.pack .core [(7,1),(7,7)]))) (.split 28 (.pack .core [(28,1),(16,4),(13,5)]) (.split 29 (.split 33 (.pack .core [(21,4),(14,2)]) (.pack .right [(20,5),(13,8),(8,8),(6,4)])) (.pack .core [(14,2)]))))

theorem branch326 : Branch [25] [26, 11, 15, 22, 17, 27, 19, 12] :=
  sound part326 _ _ (by decide +kernel)

private def part327 : Cert := (.conflict 13 2)

theorem branch327 : Branch [19, 17, 15, 13] [25, 12] :=
  sound part327 _ _ (by decide +kernel)

private def part328 : Cert := (.conflict 11 2)

theorem branch328 : Branch [11, 17, 15, 13] [19, 25, 12] :=
  sound part328 _ _ (by decide +kernel)

private def part329 : Cert := (.conflict 13 1)

theorem branch329 : Branch [14, 16, 17, 15, 13] [11, 19, 25, 12] :=
  sound part329 _ _ (by decide +kernel)

private def part330 : Cert := (.conflict 15 1)

theorem branch330 : Branch [18, 16, 17, 15, 13] [14, 11, 19, 25, 12] :=
  sound part330 _ _ (by decide +kernel)

private def part331 : Cert := (.split 21 (.conflict 9 4) (.split 5 (.conflict 5 4) (.split 23 (.split 30 (.conflict 9 7) (.split 7 (.pack .core [(7,3),(7,8),(6,1),(17,3)]) (.split 2 (.conflict 2 7) (.pack .core [(17,3),(8,7),(10,7)])))) (.pack .core [(7,3),(6,7),(8,7),(24,2)]))))

theorem branch331 : Branch [9, 16, 17, 15, 13] [18, 14, 11, 19, 25, 12] :=
  sound part331 _ _ (by decide +kernel)

private def part332 : Cert := (.split 10 (.split 7 (.conflict 7 3) (.split 22 (.pack .left [(4,6),(10,6),(0,5),(8,7),(3,7),(6,7),(16,5)]) (.pack .core [(10,7),(17,3),(27,1)]))) (.split 22 (.split 29 (.pack .core [(8,7),(27,1),(20,2),(7,8)]) (.split 27 (.pack .core [(6,7),(22,2),(7,8)]) (.pack .core [(20,1),(22,2)]))) (.split 26 (.pack .core [(17,3),(16,5),(26,1)]) (.pack .core [(16,4),(7,8)]))))

theorem branch332 : Branch [16, 17, 15, 13] [9, 18, 14, 11, 19, 25, 12] :=
  sound part332 _ _ (by decide +kernel)

private def part333 : Cert := (.conflict 9 4)

theorem branch333 : Branch [21, 9, 17, 15, 13] [16, 11, 19, 25, 12] :=
  sound part333 _ _ (by decide +kernel)

private def part334 : Cert := (.conflict 5 4)

theorem branch334 : Branch [5, 9, 17, 15, 13] [21, 16, 11, 19, 25, 12] :=
  sound part334 _ _ (by decide +kernel)

private def part335 : Cert := (.split 18 (.split 23 (.conflict 8 5) (.split 22 (.pack .left [(3,5),(1,7),(8,7),(6,1),(18,2),(10,4),(18,4)]) (.pack .core [(6,1),(8,6),(10,7),(27,1)]))) (.split 22 (.pack .left [(8,7),(1,7),(4,9),(7,1),(22,2),(0,3),(14,3)]) (.pack .core [(6,1),(14,3),(10,7),(26,1)])))

theorem branch335 : Branch [8, 9, 17, 15, 13] [5, 21, 16, 11, 19, 25, 12] :=
  sound part335 _ _ (by decide +kernel)

private def part336 : Cert := (.split 27 (.split 20 (.pack .right [(6,7),(13,7),(14,3),(17,5),(9,9),(7,10),(26,1),(24,3)]) (.split 18 (.split 36 (.conflict 9 9) (.split 0 (.conflict 0 9) (.split 22 (.pack .right [(17,5),(10,4),(18,4),(13,5),(7,10),(27,2)]) (.split 23 (.pack .left [(13,5),(7,8),(6,4),(1,1)]) (.pack .core [(26,1),(6,4)]))))) (.pack .core [(26,1),(10,7),(6,8)]))) (.split 23 (.split 20 (.pack .left [(14,3),(17,3),(13,5),(7,8),(3,7),(0,2)]) (.pack .core [(13,5),(7,8),(6,8)])) (.split 24 (.pack .core [(10,7),(18,2),(24,2)]) (.pack .left [(0,3),(4,3),(28,1),(14,4)]))))

theorem branch336 : Branch [9, 17, 15, 13] [8, 5, 21, 16, 11, 19, 25, 12] :=
  sound part336 _ _ (by decide +kernel)

private def part337 : Cert := (.split 20 (.pack .core [(14,3),(17,3),(20,1),(8,5),(6,7),(7,8)]) (.split 18 (.pack .core [(8,5),(13,5),(15,3),(7,8),(6,4)]) (.split 29 (.pack .right [(17,6),(23,3),(8,7),(7,8),(13,8),(27,1),(6,9)]) (.split 31 (.pack .core [(7,8),(10,7),(6,8)]) (.split 24 (.pack .core [(21,1),(24,2)]) (.pack .core [(7,7)]))))))

theorem branch337 : Branch [23, 17, 15, 13] [9, 16, 11, 19, 25, 12] :=
  sound part337 _ _ (by decide +kernel)

end FourTermInterval.Mixed38
