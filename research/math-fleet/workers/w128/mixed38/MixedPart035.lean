import MixedCheck

namespace FourTermInterval.Mixed38

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part445 : Cert := (.split 18 (.split 34 (.conflict 10 8) (.split 16 (.pack .left [(2,8),(5,1),(15,1),(16,2),(1,5),(16,5),(26,1)]) (.pack .left [(2,8),(5,1),(18,4),(17,1),(26,1),(1,10)]))) (.split 16 (.split 11 (.pack .left [(1,5),(6,5),(5,1),(10,6),(3,8),(2,9)]) (.split 36 (.conflict 6 10) (.split 28 (.pack .left [(10,6),(5,1),(26,1),(16,5),(1,9)]) (.pack .left [(5,1),(16,5),(1,7),(0,10)])))) (.split 15 (.pack .left [(5,1),(1,7),(26,1),(15,2),(0,10)]) (.pack .left [(5,1),(26,1),(0,10),(1,10)]))))

theorem branch445 : Branch [26, 6, 8, 10] [4, 9, 23, 24, 14, 13, 25, 12] :=
  sound part445 _ _ (by decide +kernel)

private def part446 : Cert := (.split 15 (.split 22 (.split 29 (.conflict 8 7) (.pack .left [(1,7),(0,5),(10,6),(19,1),(3,4)])) (.pack .core [(15,1),(7,4),(27,1)])) (.pack .core [(6,5),(17,1),(27,1)]))

theorem branch446 : Branch [6, 8, 10] [26, 4, 9, 23, 24, 14, 13, 25, 12] :=
  sound part446 _ _ (by decide +kernel)

private def part447 : Cert := (.split 22 (.pack .core [(10,6),(8,7),(19,1),(18,4)]) (.split 26 (.pack .core [(26,1),(11,5),(17,1)]) (.pack .core [(15,1),(27,1)])))

theorem branch447 : Branch [8, 10] [6, 9, 23, 24, 14, 13, 25, 12] :=
  sound part447 _ _ (by decide +kernel)

private def part448 : Cert := (.split 19 (.split 1 (.conflict 1 9) (.split 37 (.conflict 10 9) (.split 16 (.pack .core [(10,6),(16,1),(27,1),(7,4),(16,5)]) (.split 30 (.split 29 (.pack .left [(27,1),(28,1),(0,10),(15,2),(18,4),(2,1)]) (.pack .left [(0,10),(15,2),(18,4),(3,8),(4,1)])) (.pack .core [(17,1),(26,1),(7,4)]))))) (.split 16 (.pack .core [(10,6),(15,1),(26,1),(6,5)]) (.split 30 (.pack .core [(28,1),(18,4),(9,6)]) (.split 26 (.pack .left [(26,1),(2,8),(5,5),(1,3),(0,3)]) (.pack .core [(9,6)])))))

theorem branch448 : Branch [28, 10] [8, 23, 24, 14, 13, 25, 12] :=
  sound part448 _ _ (by decide +kernel)

private def part449 : Cert := (.split 5 (.pack .core [(5,5),(15,1),(9,6),(7,4)]) (.split 21 (.pack .left [(15,2),(3,6),(1,3),(6,5),(2,8),(0,10)]) (.split 18 (.pack .core [(15,1),(7,4),(18,4)]) (.split 7 (.split 11 (.pack .left [(3,4),(7,4),(1,3),(2,9)]) (.split 4 (.pack .left [(1,3),(4,6),(0,2)]) (.split 30 (.split 20 (.split 0 (.conflict 0 10) (.split 31 (.split 32 (.pack .left [(29,1)]) (.pack .right [(29,2),(7,10),(22,4)])) (.pack .left []))) (.pack .left [(0,1)])) (.pack .left [(0,1)])))) (.pack .left [(4,6),(0,10),(3,8)])))))

theorem branch449 : Branch [15, 10] [28, 8, 23, 24, 14, 13, 25, 12] :=
  sound part449 _ _ (by decide +kernel)

private def part450 : Cert := (.split 18 (.split 26 (.pack .right [(10,8),(18,4),(17,1),(9,9),(26,3),(11,5)]) (.split 20 (.pack .left [(17,1),(16,2),(0,10),(1,3),(2,9)]) (.pack .core [(16,1)]))) (.split 7 (.split 4 (.pack .left [(1,3),(4,1),(4,6),(0,10),(3,8)]) (.split 11 (.pack .left [(5,2),(1,5),(3,8),(2,9)]) (.pack .left [(1,2),(0,10),(16,5)]))) (.pack .core [(19,1)])))

theorem branch450 : Branch [10] [15, 28, 8, 23, 24, 14, 13, 25, 12] :=
  sound part450 _ _ (by decide +kernel)

private def part451 : Cert := (.split 27 (.split 29 (.split 28 (.split 30 (.conflict 27 1) (.split 26 (.conflict 26 1) (.split 31 (.split 33 (.conflict 27 2) (.pack .core [(8,7),(6,5),(17,1)])) (.pack .core [(9,6),(16,1)])))) (.split 31 (.pack .right [(27,2),(29,1),(16,5),(8,7),(11,8),(9,9),(7,10)]) (.pack .core [(8,7),(11,5),(17,1)]))) (.split 9 (.split 18 (.pack .core [(9,6),(6,1),(16,1),(18,4)]) (.pack .right [(9,6),(6,1),(27,3),(17,5),(11,8),(28,3)])) (.split 11 (.pack .core [(7,4),(6,5),(18,4)]) (.pack .core [(15,1),(19,1)])))) (.pack .core [(6,1),(15,1),(19,1),(28,1)]))

theorem branch451 : Branch [] [10, 23, 24, 14, 13, 25, 12] :=
  sound part451 _ _ (by decide +kernel)

end FourTermInterval.Mixed38
