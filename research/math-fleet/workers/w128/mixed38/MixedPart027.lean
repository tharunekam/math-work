import MixedCheck

namespace FourTermInterval.Mixed38

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part355 : Cert := (.split 21 (.split 11 (.pack .core [(6,5),(11,5),(15,3),(7,4),(27,1)]) (.split 24 (.pack .left [(15,3),(21,3),(16,4),(16,5),(0,8),(5,8),(1,6)]) (.pack .core [(16,5),(18,1),(27,1)]))) (.split 23 (.pack .left [(15,4),(7,8),(13,5),(1,5),(20,3),(0,8),(2,1)]) (.split 24 (.split 8 (.split 32 (.conflict 8 8) (.split 0 (.conflict 0 8) (.split 6 (.pack .left [(5,1),(2,2),(16,4),(1,5),(3,5)]) (.pack .left [(16,4),(3,5),(2,3),(1,6)])))) (.pack .core [(16,4),(7,4)])) (.pack .core [(7,4),(6,7)]))))

theorem branch355 : Branch [16, 15, 13] [22, 10, 14, 9, 17, 25, 12] :=
  sound part355 _ _ (by decide +kernel)

private def part356 : Cert := (.pack .core [(8,5),(13,5),(15,3),(11,4),(7,8),(20,3),(6,4)])

theorem branch356 : Branch [18, 23, 15, 13] [16, 9, 17, 25, 12] :=
  sound part356 _ _ (by decide +kernel)

private def part357 : Cert := (.split 27 (.conflict 15 4) (.split 11 (.conflict 11 4) (.split 7 (.split 31 (.conflict 7 8) (.split 1 (.conflict 1 6) (.split 29 (.pack .left [(4,3),(20,3),(14,5),(8,7),(5,8)]) (.pack .left [(4,3),(5,1),(19,1),(24,2)])))) (.split 29 (.pack .left [(20,3),(14,5),(8,7),(5,8),(28,1),(0,1)]) (.pack .core [(19,1),(24,2)])))))

theorem branch357 : Branch [19, 23, 15, 13] [18, 16, 9, 17, 25, 12] :=
  sound part357 _ _ (by decide +kernel)

private def part358 : Cert := (.split 7 (.conflict 7 8) (.split 29 (.split 22 (.pack .right [(8,7),(15,7),(29,1),(21,1),(29,2),(20,3),(28,3)]) (.split 27 (.pack .core [(26,1),(6,7),(21,3)]) (.pack .left [(28,1),(20,3),(5,8),(0,1),(4,2)]))) (.split 22 (.pack .left [(4,9),(20,1),(1,7),(22,2),(0,5),(6,8)]) (.pack .core [(6,7),(24,2)]))))

theorem branch358 : Branch [31, 23, 15, 13] [19, 18, 16, 9, 17, 25, 12] :=
  sound part358 _ _ (by decide +kernel)

private def part359 : Cert := (.split 26 (.split 20 (.conflict 20 3) (.split 32 (.conflict 23 3) (.split 22 (.pack .left [(8,7),(21,1),(26,1),(4,3),(6,8),(0,1)]) (.split 21 (.split 37 (.conflict 13 8) (.split 5 (.conflict 5 8) (.split 27 (.pack .left [(26,1),(21,3),(4,3),(0,1)]) (.pack .left [(24,2),(4,3),(0,1)])))) (.pack .left [(26,1),(4,3),(0,1),(5,3)]))))) (.pack .core [(8,7),(6,7),(7,7)]))

theorem branch359 : Branch [29, 23, 15, 13] [31, 19, 18, 16, 9, 17, 25, 12] :=
  sound part359 _ _ (by decide +kernel)

private def part360 : Cert := (.split 20 (.pack .left [(20,1),(5,5),(6,7),(3,4),(2,6),(24,2)]) (.split 33 (.pack .left [(3,10),(15,6),(6,9),(4,3),(1,7)]) (.split 7 (.split 10 (.pack .left [(4,3),(3,4),(0,5),(21,1),(2,4)]) (.pack .core [(21,1)])) (.pack .core [(21,1)]))))

theorem branch360 : Branch [23, 15, 13] [29, 31, 19, 18, 16, 9, 17, 25, 12] :=
  sound part360 _ _ (by decide +kernel)

private def part361 : Cert := (.split 8 (.conflict 8 7) (.split 21 (.split 24 (.pack .left [(15,3),(5,8),(19,1),(22,2),(21,3),(4,9),(3,4),(2,4)]) (.pack .right [(15,7),(13,8),(19,1),(15,6),(28,1),(26,3),(10,4)])) (.pack .core [(26,1),(18,2),(7,4),(6,8)])))

theorem branch361 : Branch [29, 22, 15, 13] [23, 16, 9, 17, 25, 12] :=
  sound part361 _ _ (by decide +kernel)

private def part362 : Cert := (.split 24 (.split 18 (.pack .core [(18,2),(15,3),(22,2),(10,4),(7,4)]) (.split 26 (.pack .left [(20,2),(22,2),(1,7),(4,9),(21,3),(3,4),(0,5)]) (.pack .left [(1,7),(4,9),(19,1),(3,4),(0,5),(6,8)]))) (.split 8 (.split 1 (.conflict 1 7) (.split 18 (.pack .left [(3,5),(10,4),(18,4),(4,9),(5,1),(18,1)]) (.split 20 (.pack .left [(19,1),(5,5),(2,6),(6,7),(4,9)]) (.pack .left [(4,9),(6,8),(0,5),(3,4)])))) (.split 10 (.pack .core [(10,4),(7,4),(6,7)]) (.pack .left [(4,9),(6,7),(7,4),(18,4),(0,1)]))))

theorem branch362 : Branch [22, 15, 13] [29, 23, 16, 9, 17, 25, 12] :=
  sound part362 _ _ (by decide +kernel)

private def part363 : Cert := (.split 29 (.split 5 (.conflict 5 8) (.split 27 (.split 24 (.pack .left [(15,3),(21,3),(26,1),(14,5),(6,7),(4,3),(1,10)]) (.pack .right [(15,6),(13,8),(26,1),(13,7),(29,1),(11,8),(6,4)])) (.pack .core [(15,3),(28,1),(7,4),(8,6)]))) (.split 24 (.pack .core [(15,3),(21,3),(7,4),(8,6)]) (.split 7 (.pack .core [(7,4),(7,7),(6,7)]) (.split 27 (.pack .right [(15,6),(13,7),(11,8),(21,5),(6,4)]) (.pack .left [(18,1),(0,5),(1,10),(2,2)])))))

theorem branch363 : Branch [21, 15, 13] [22, 23, 16, 9, 17, 25, 12] :=
  sound part363 _ _ (by decide +kernel)

private def part364 : Cert := (.split 10 (.split 7 (.split 4 (.conflict 4 3) (.split 19 (.pack .left [(7,4),(1,6),(0,5),(2,4),(3,5),(26,1)]) (.pack .left [(3,4),(0,5),(6,7),(2,8),(28,1)]))) (.split 20 (.pack .left [(5,5),(6,7),(0,10),(3,5),(1,9),(2,9)]) (.pack .core [(6,4),(26,1)]))) (.pack .core [(7,4),(6,7),(28,1)]))

theorem branch364 : Branch [15, 13] [21, 22, 23, 16, 9, 17, 25, 12] :=
  sound part364 _ _ (by decide +kernel)

private def part365 : Cert := (.conflict 10 3)

theorem branch365 : Branch [19, 10, 16, 13] [15, 25, 12] :=
  sound part365 _ _ (by decide +kernel)

private def part366 : Cert := (.conflict 7 3)

theorem branch366 : Branch [7, 10, 16, 13] [19, 15, 25, 12] :=
  sound part366 _ _ (by decide +kernel)

private def part367 : Cert := (.split 28 (.conflict 10 6) (.split 18 (.pack .core [(16,2),(10,4),(8,5),(18,4),(10,7),(6,5)]) (.split 4 (.conflict 4 6) (.split 21 (.pack .left [(20,1),(9,4),(6,5),(16,5),(5,8),(21,3),(0,1)]) (.pack .core [(10,7),(8,1),(6,8),(20,3)])))))

theorem branch367 : Branch [22, 10, 16, 13] [7, 19, 15, 25, 12] :=
  sound part367 _ _ (by decide +kernel)

private def part368 : Cert := (.split 23 (.split 18 (.pack .core [(8,5),(13,5),(14,2),(9,7),(18,3),(11,6)]) (.split 9 (.split 30 (.conflict 9 7) (.split 17 (.pack .left [(5,4),(9,4),(2,7),(8,1),(14,3),(3,7),(26,1)]) (.pack .core [(8,1),(16,5),(6,7)]))) (.split 20 (.pack .core [(14,3),(20,3),(16,4),(6,7)]) (.pack .core [(6,5),(10,7),(26,1)])))) (.split 6 (.split 11 (.pack .core [(6,5),(8,1),(6,4),(6,7),(10,7)]) (.pack .core [(6,4),(6,7),(9,4),(28,1)])) (.pack .core [(8,1),(14,2),(16,5),(27,1)])))

theorem branch368 : Branch [10, 16, 13] [22, 7, 19, 15, 25, 12] :=
  sound part368 _ _ (by decide +kernel)

end FourTermInterval.Mixed38
