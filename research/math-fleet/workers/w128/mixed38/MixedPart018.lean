import MixedCheck

namespace FourTermInterval.Mixed38

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part234 : Cert := (.split 21 (.conflict 19 2) (.split 24 (.conflict 22 1) (.split 27 (.pack .core [(23,2),(15,4),(19,4),(17,1),(6,8),(7,1)]) (.split 15 (.pack .core [(11,4),(10,5),(8,7),(7,8),(14,4)]) (.split 14 (.split 18 (.pack .left [(10,4),(14,4),(17,1),(4,5),(6,8),(5,3),(0,1)]) (.pack .core [(14,3),(6,8),(7,1)])) (.pack .core [(18,4),(11,6),(7,1)]))))))

theorem branch234 : Branch [23, 22, 19, 25] [16, 28, 13, 12] :=
  sound part234 _ _ (by decide +kernel)

private def part235 : Cert := (.split 20 (.split 21 (.conflict 19 1) (.split 15 (.pack .core [(10,5),(15,5),(17,1),(20,2),(7,4),(8,7)]) (.pack .core [(17,1),(20,2),(25,2),(6,8),(7,1)]))) (.split 29 (.split 15 (.pack .core [(8,7),(15,2),(25,2),(7,4),(14,5),(18,4)]) (.pack .core [(25,2),(17,4),(14,5),(18,4),(6,1)])) (.split 11 (.split 27 (.split 18 (.pack .left [(4,7),(3,8),(24,1),(7,4),(10,4),(0,9),(2,3),(1,10)]) (.pack .core [(24,1),(7,4),(8,1),(6,8)])) (.split 18 (.split 14 (.pack .left [(10,4),(14,4),(4,7),(5,3),(7,4),(9,5),(6,8)]) (.pack .core [(7,4),(18,4),(8,1)])) (.pack .core [(7,4),(8,1),(6,8)]))) (.pack .core [(24,1),(15,2),(10,4),(6,1)]))))

theorem branch235 : Branch [22, 19, 25] [23, 16, 28, 13, 12] :=
  sound part235 _ _ (by decide +kernel)

private def part236 : Cert := (.conflict 19 2)

theorem branch236 : Branch [21, 23, 19, 25] [22, 13, 12] :=
  sound part236 _ _ (by decide +kernel)

private def part237 : Cert := (.split 31 (.conflict 19 4) (.split 15 (.conflict 15 4) (.split 29 (.conflict 23 2) (.split 26 (.pack .core [(23,1),(25,1),(17,3),(9,7),(6,4)]) (.split 11 (.split 18 (.pack .right [(11,8),(11,7),(9,9),(17,1),(18,5),(7,9),(6,4)]) (.split 3 (.conflict 3 8) (.split 35 (.conflict 11 8) (.split 17 (.pack .left [(5,6),(8,3),(1,8),(0,2),(16,4)]) (.pack .core [(8,1),(16,4)]))))) (.split 9 (.pack .core [(9,5),(9,7),(6,1)]) (.split 30 (.pack .right [(24,3),(20,5),(16,7),(28,2),(6,4)]) (.pack .left [(14,3),(1,9),(2,1),(0,8)]))))))))

theorem branch237 : Branch [27, 23, 19, 25] [21, 22, 13, 12] :=
  sound part237 _ _ (by decide +kernel)

private def part238 : Cert := (.conflict 11 4)

theorem branch238 : Branch [15, 11, 23, 19, 25] [27, 21, 22, 13, 12] :=
  sound part238 _ _ (by decide +kernel)

private def part239 : Cert := (.split 29 (.conflict 11 6) (.split 20 (.pack .left [(17,1),(11,3),(17,3),(5,6),(1,8),(16,4),(0,10),(2,2)]) (.split 9 (.pack .left [(5,6),(1,8),(8,1),(16,1),(23,1),(4,5),(0,3)]) (.pack .left [(5,6),(16,1),(23,1),(8,3),(1,9),(0,2)]))))

theorem branch239 : Branch [17, 11, 23, 19, 25] [15, 27, 21, 22, 13, 12] :=
  sound part239 _ _ (by decide +kernel)

private def part240 : Cert := (.split 32 (.conflict 11 7) (.split 4 (.conflict 4 7) (.split 24 (.split 26 (.conflict 23 1) (.split 14 (.pack .left [(9,5),(14,5),(14,2),(5,3),(6,4),(0,1)]) (.pack .right [(18,5),(19,5),(18,6),(19,6),(8,1)]))) (.split 28 (.split 10 (.pack .right [(18,5),(10,9),(8,1),(25,3),(6,4),(20,3)]) (.pack .core [(28,1),(14,2),(6,1)])) (.pack .core [(6,4),(20,3),(9,7)])))))

theorem branch240 : Branch [18, 11, 23, 19, 25] [17, 15, 27, 21, 22, 13, 12] :=
  sound part240 _ _ (by decide +kernel)

private def part241 : Cert := (.split 24 (.split 26 (.conflict 23 1) (.split 14 (.pack .core [(9,5),(14,5),(16,4)]) (.pack .core [(8,1),(16,4)]))) (.split 31 (.split 37 (.conflict 19 6) (.split 28 (.split 34 (.conflict 25 3) (.split 29 (.pack .core [(28,1),(20,3),(8,1)]) (.pack .core [(9,7),(8,6)]))) (.pack .core [(8,1),(20,3)]))) (.pack .core [(8,1),(20,3)])))

theorem branch241 : Branch [11, 23, 19, 25] [18, 17, 15, 27, 21, 22, 13, 12] :=
  sound part241 _ _ (by decide +kernel)

private def part242 : Cert := (.split 26 (.conflict 23 1) (.split 14 (.pack .core [(9,5),(14,5),(14,3),(6,4),(7,8)]) (.pack .core [(16,1),(10,5),(6,1),(28,1)])))

theorem branch242 : Branch [24, 23, 19, 25] [11, 27, 21, 22, 13, 12] :=
  sound part242 _ _ (by decide +kernel)

private def part243 : Cert := (.split 17 (.pack .core [(17,1),(14,3),(17,3),(10,5),(9,7)]) (.pack .core [(20,3),(10,5),(14,2),(6,1)]))

theorem branch243 : Branch [20, 23, 19, 25] [24, 11, 27, 21, 22, 13, 12] :=
  sound part243 _ _ (by decide +kernel)

private def part244 : Cert := (.split 31 (.split 37 (.conflict 19 6) (.split 28 (.split 34 (.conflict 25 3) (.split 29 (.pack .right [(28,1),(29,2),(23,3),(7,8),(16,1)]) (.pack .core [(7,8),(9,7),(6,4)]))) (.pack .core [(7,8),(9,7),(6,4)]))) (.split 9 (.split 16 (.pack .left [(2,7),(9,7),(16,1),(4,5),(6,1),(1,9)]) (.split 17 (.pack .right [(9,8),(17,6),(6,1),(10,9),(30,2)]) (.pack .core [(6,1)]))) (.split 16 (.split 17 (.pack .core [(16,1),(14,1)]) (.pack .core [(6,4)])) (.pack .core [(6,4)]))))

theorem branch244 : Branch [23, 19, 25] [20, 24, 11, 27, 21, 22, 13, 12] :=
  sound part244 _ _ (by decide +kernel)

private def part245 : Cert := (.conflict 25 2)

theorem branch245 : Branch [27, 29, 31, 19, 25] [23, 22, 13, 12] :=
  sound part245 _ _ (by decide +kernel)

private def part246 : Cert := (.conflict 19 6)

theorem branch246 : Branch [37, 29, 31, 19, 25] [27, 23, 22, 13, 12] :=
  sound part246 _ _ (by decide +kernel)

private def part247 : Cert := (.pack .right [(21,4),(17,4),(25,3),(21,5),(14,5),(18,1),(29,1),(6,5),(7,1)])

theorem branch247 : Branch [21, 29, 31, 19, 25] [37, 27, 23, 22, 13, 12] :=
  sound part247 _ _ (by decide +kernel)

private def part248 : Cert := (.split 28 (.conflict 28 1) (.split 32 (.conflict 29 1) (.split 20 (.pack .right [(15,5),(20,5),(17,1),(14,5),(7,9),(8,1)]) (.split 24 (.pack .right [(14,5),(19,5),(29,2),(18,6),(10,7)]) (.split 9 (.split 17 (.split 33 (.conflict 9 8) (.split 1 (.conflict 1 8) (.pack .right [(16,1),(7,4),(8,9)]))) (.pack .right [(29,2),(6,1),(10,8)])) (.pack .core [(16,1),(7,4)]))))))

theorem branch248 : Branch [30, 29, 31, 19, 25] [21, 37, 27, 23, 22, 13, 12] :=
  sound part248 _ _ (by decide +kernel)

end FourTermInterval.Mixed38
