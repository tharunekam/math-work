import MixedCheck

namespace FourTermInterval.Mixed38

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part338 : Cert := (.split 24 (.split 10 (.pack .left [(3,7),(10,7),(4,3),(15,3),(0,5),(20,2),(2,4),(27,1)]) (.split 21 (.pack .core [(15,3),(21,3),(20,2),(7,7)]) (.pack .core [(8,7),(24,2),(6,7)]))) (.split 22 (.pack .core [(8,7),(6,7),(18,4),(7,7)]) (.split 27 (.split 20 (.pack .right [(13,7),(6,7),(15,6),(7,10),(8,9),(27,1)]) (.pack .core [(26,1),(6,4)])) (.pack .core [(28,1),(6,4)]))))

theorem branch338 : Branch [17, 15, 13] [23, 9, 16, 11, 19, 25, 12] :=
  sound part338 _ _ (by decide +kernel)

private def part339 : Cert := (.conflict 9 2)

theorem branch339 : Branch [11, 9, 15, 13] [17, 25, 12] :=
  sound part339 _ _ (by decide +kernel)

private def part340 : Cert := (.conflict 9 6)

theorem branch340 : Branch [27, 21, 9, 15, 13] [11, 17, 25, 12] :=
  sound part340 _ _ (by decide +kernel)

private def part341 : Cert := (.conflict 3 6)

theorem branch341 : Branch [3, 21, 9, 15, 13] [27, 11, 17, 25, 12] :=
  sound part341 _ _ (by decide +kernel)

private def part342 : Cert := (.split 14 (.conflict 13 1) (.split 22 (.pack .left [(13,3),(20,1),(7,3),(15,3),(1,4),(16,5),(8,7),(0,2)]) (.split 10 (.pack .left [(7,3),(10,3),(15,3),(1,4),(16,5),(2,7),(4,2)]) (.pack .core [(15,3),(16,5),(9,7),(6,1)]))))

theorem branch342 : Branch [16, 21, 9, 15, 13] [3, 27, 11, 17, 25, 12] :=
  sound part342 _ _ (by decide +kernel)

private def part343 : Cert := (.conflict 5 8)

theorem branch343 : Branch [5, 29, 21, 9, 15, 13] [16, 3, 27, 11, 17, 25, 12] :=
  sound part343 _ _ (by decide +kernel)

private def part344 : Cert := (.split 22 (.split 8 (.conflict 8 7) (.split 24 (.pack .left [(21,1),(15,3),(19,1),(22,2),(4,9),(0,7)]) (.split 37 (.conflict 13 8) (.split 36 (.conflict 15 7) (.split 20 (.pack .core [(19,1),(20,1),(28,1),(10,4)]) (.split 31 (.pack .left [(4,9),(28,1),(7,8),(10,4)]) (.pack .left [(13,5),(1,6),(6,8)]))))))) (.split 37 (.conflict 13 8) (.split 24 (.pack .core [(15,3),(9,5),(6,1),(28,1),(20,3)]) (.split 7 (.pack .left [(6,1),(4,3),(1,6),(0,7),(7,8)]) (.split 26 (.pack .left [(20,3),(28,1),(4,5),(2,8)]) (.pack .left [(18,1),(28,1),(0,2)]))))))

theorem branch344 : Branch [29, 21, 9, 15, 13] [5, 16, 3, 27, 11, 17, 25, 12] :=
  sound part344 _ _ (by decide +kernel)

private def part345 : Cert := (.split 24 (.pack .core [(15,3),(21,1),(9,5),(6,1),(24,2)]) (.split 7 (.pack .left [(6,1),(4,3),(1,4),(0,7),(7,8),(18,1)]) (.split 22 (.pack .left [(1,7),(4,9),(19,1),(13,5),(0,5)]) (.pack .left [(1,4),(8,5),(4,5),(0,10)]))))

theorem branch345 : Branch [21, 9, 15, 13] [29, 16, 3, 27, 11, 17, 25, 12] :=
  sound part345 _ _ (by decide +kernel)

private def part346 : Cert := (.conflict 13 1)

theorem branch346 : Branch [14, 16, 9, 15, 13] [21, 11, 17, 25, 12] :=
  sound part346 _ _ (by decide +kernel)

private def part347 : Cert := (.split 7 (.conflict 7 3) (.split 19 (.conflict 10 3) (.split 22 (.pack .left [(4,6),(10,6),(16,2),(1,4),(2,7),(8,7),(0,3)]) (.split 23 (.pack .left [(2,7),(9,7),(1,4),(8,5),(0,3),(20,3)]) (.pack .core [(6,7),(28,1)])))))

theorem branch347 : Branch [10, 16, 9, 15, 13] [14, 21, 11, 17, 25, 12] :=
  sound part347 _ _ (by decide +kernel)

private def part348 : Cert := (.split 23 (.pack .left [(2,7),(9,7),(13,3),(1,4),(8,5),(7,8),(0,3),(20,3)]) (.split 22 (.pack .left [(13,3),(16,2),(1,4),(8,7),(4,9),(22,2),(0,3)]) (.split 24 (.split 8 (.split 6 (.pack .left [(6,1),(0,8),(2,2),(1,4),(16,4),(3,5)]) (.split 32 (.conflict 8 8) (.pack .right [(16,4),(18,6),(19,5),(31,2)]))) (.split 28 (.pack .core [(16,4),(24,2)]) (.pack .core [(6,7)]))) (.pack .core [(6,1),(26,1)]))))

theorem branch348 : Branch [16, 9, 15, 13] [10, 14, 21, 11, 17, 25, 12] :=
  sound part348 _ _ (by decide +kernel)

private def part349 : Cert := (.split 7 (.split 6 (.conflict 6 1) (.split 10 (.conflict 7 1) (.split 23 (.pack .core [(8,5),(7,8),(15,4),(8,7)]) (.pack .left [(3,2),(1,6),(8,7),(2,6),(0,9),(24,2)])))) (.split 18 (.split 23 (.conflict 8 5) (.pack .left [(3,5),(1,7),(0,9),(9,5),(2,2),(5,5),(28,1)])) (.split 22 (.pack .left [(8,7),(1,7),(4,9),(6,8),(0,5),(15,4),(20,2)]) (.pack .core [(15,4),(8,6),(28,1)]))))

theorem branch349 : Branch [8, 9, 15, 13] [16, 21, 11, 17, 25, 12] :=
  sound part349 _ _ (by decide +kernel)

private def part350 : Cert := (.split 18 (.split 23 (.pack .core [(15,4),(13,5),(6,7),(7,8),(10,4)]) (.split 36 (.conflict 9 9) (.split 0 (.conflict 0 9) (.split 20 (.pack .right [(6,7),(13,7),(18,2),(14,6),(27,1),(31,2)]) (.split 26 (.pack .left [(18,4),(26,1),(2,8),(1,4),(9,5)]) (.pack .left [(1,4),(27,1),(4,3),(9,5)])))))) (.split 20 (.pack .core [(6,7),(15,4),(27,1),(20,2)]) (.pack .core [(15,4),(26,1),(6,8)])))

theorem branch350 : Branch [27, 9, 15, 13] [8, 16, 21, 11, 17, 25, 12] :=
  sound part350 _ _ (by decide +kernel)

private def part351 : Cert := (.split 5 (.split 1 (.conflict 1 4) (.pack .core [(5,5),(7,8),(9,5),(18,4)])) (.split 24 (.pack .core [(9,5),(18,2),(24,2),(7,8)]) (.split 31 (.pack .left [(7,8),(4,9),(28,1),(0,3),(2,8)]) (.pack .core [(13,5),(6,8)]))))

theorem branch351 : Branch [9, 15, 13] [27, 8, 16, 21, 11, 17, 25, 12] :=
  sound part351 _ _ (by decide +kernel)

private def part352 : Cert := (.conflict 13 1)

theorem branch352 : Branch [14, 16, 15, 13] [9, 17, 25, 12] :=
  sound part352 _ _ (by decide +kernel)

private def part353 : Cert := (.split 19 (.conflict 10 3) (.split 7 (.conflict 7 3) (.split 22 (.split 28 (.conflict 10 6) (.split 4 (.conflict 4 6) (.split 20 (.pack .left [(16,2),(5,5),(20,1),(20,2),(1,7),(6,7)]) (.pack .core [(8,7),(21,1),(18,4)])))) (.split 20 (.pack .left [(5,5),(16,4),(6,7),(0,10),(20,3),(3,5),(1,10)]) (.pack .core [(16,5),(8,5),(27,1)])))))

theorem branch353 : Branch [10, 16, 15, 13] [14, 9, 17, 25, 12] :=
  sound part353 _ _ (by decide +kernel)

private def part354 : Cert := (.split 19 (.conflict 13 3) (.split 8 (.split 29 (.conflict 8 7) (.split 24 (.pack .left [(1,7),(0,8),(21,1),(16,2),(22,2),(4,9),(5,1)]) (.pack .core [(16,2),(6,5),(7,8)]))) (.pack .right [(16,6),(15,7),(16,2),(6,9),(22,5),(7,8),(11,5)])))

theorem branch354 : Branch [22, 16, 15, 13] [10, 14, 9, 17, 25, 12] :=
  sound part354 _ _ (by decide +kernel)

end FourTermInterval.Mixed38
