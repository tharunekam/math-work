import MixedCheck

namespace FourTermInterval.Mixed38

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part369 : Cert := (.conflict 13 3)

theorem branch369 : Branch [19, 22, 16, 13] [10, 15, 25, 12] :=
  sound part369 _ _ (by decide +kernel)

private def part370 : Cert := (.split 18 (.conflict 16 2) (.split 24 (.split 28 (.conflict 16 4) (.split 26 (.conflict 20 2) (.split 23 (.pack .left [(20,1),(14,3),(2,7),(6,7),(0,8),(4,9),(1,2)]) (.split 27 (.pack .left [(6,7),(0,8),(4,9),(21,3),(1,4),(2,9)]) (.pack .left [(0,8),(4,9),(7,2),(5,8),(6,8)]))))) (.pack .core [(20,1),(6,7),(7,2),(8,6),(28,1)])))

theorem branch370 : Branch [20, 22, 16, 13] [19, 10, 15, 25, 12] :=
  sound part370 _ _ (by decide +kernel)

private def part371 : Cert := (.split 26 (.pack .core [(11,5),(16,5),(21,1),(9,4),(14,4),(26,1)]) (.split 23 (.pack .core [(21,1),(9,4),(6,5),(8,5),(7,7)]) (.pack .core [(9,4),(6,5),(18,3),(7,7)])))

theorem branch371 : Branch [21, 22, 16, 13] [20, 19, 10, 15, 25, 12] :=
  sound part371 _ _ (by decide +kernel)

private def part372 : Cert := (.split 34 (.conflict 16 6) (.split 23 (.split 18 (.conflict 13 5) (.split 30 (.pack .left [(9,7),(27,1),(22,2),(6,8),(4,9),(5,6),(0,1)]) (.split 9 (.pack .left [(2,7),(7,2),(22,2),(1,4),(4,9),(0,3)]) (.pack .core [(22,2),(11,6)])))) (.split 26 (.pack .core [(22,2),(26,1),(14,4),(7,2)]) (.split 31 (.split 4 (.conflict 4 9) (.split 30 (.pack .core [(28,1),(6,8),(7,2)]) (.split 9 (.split 7 (.pack .left [(7,2),(6,1),(3,2),(0,9)]) (.pack .left [(1,4),(0,3),(8,3)])) (.pack .core [(8,3)])))) (.pack .core [(27,1),(7,2)])))))

theorem branch372 : Branch [28, 22, 16, 13] [21, 20, 19, 10, 15, 25, 12] :=
  sound part372 _ _ (by decide +kernel)

private def part373 : Cert := (.split 9 (.split 23 (.pack .left [(2,7),(9,7),(7,2),(1,4),(8,5),(4,9),(0,3)]) (.split 7 (.pack .left [(7,2),(5,4),(6,1),(4,9),(14,4),(0,1)]) (.split 5 (.pack .left [(1,4),(5,4),(4,9),(0,3),(2,3)]) (.pack .left [(4,9),(1,5),(18,4),(0,8)])))) (.split 31 (.split 4 (.conflict 4 9) (.split 30 (.pack .left [(18,4),(6,8),(0,8),(1,2),(11,6)]) (.pack .core [(14,4),(11,6)]))) (.pack .core [(14,4),(11,6)])))

theorem branch373 : Branch [22, 16, 13] [28, 21, 20, 19, 10, 15, 25, 12] :=
  sound part373 _ _ (by decide +kernel)

private def part374 : Cert := (.split 30 (.conflict 9 7) (.split 17 (.pack .core [(9,4),(14,3),(13,5),(11,6),(19,4),(6,1)]) (.pack .left [(2,7),(13,5),(1,4),(7,2),(16,5),(0,8),(6,7),(4,5)])))

theorem branch374 : Branch [9, 23, 16, 13] [22, 10, 15, 25, 12] :=
  sound part374 _ _ (by decide +kernel)

private def part375 : Cert := (.split 8 (.conflict 8 5) (.split 28 (.conflict 13 5) (.split 20 (.pack .core [(14,2),(16,1),(20,3),(6,7)]) (.split 17 (.pack .core [(16,1),(11,6),(18,3)]) (.split 21 (.pack .left [(18,3),(6,5),(16,5),(5,8),(1,6)]) (.pack .core [(19,4)]))))))

theorem branch375 : Branch [18, 23, 16, 13] [9, 22, 10, 15, 25, 12] :=
  sound part375 _ _ (by decide +kernel)

private def part376 : Cert := (.split 29 (.split 26 (.pack .right [(20,3),(23,3),(26,1),(11,5),(17,6),(16,7),(6,10),(14,5)]) (.pack .core [(11,6),(6,7),(28,1),(14,5)])) (.split 20 (.pack .core [(14,3),(16,4),(6,7),(11,5)]) (.split 30 (.split 37 (.conflict 16 7) (.split 24 (.pack .core [(24,2),(21,3),(8,3)]) (.pack .core [(19,4),(11,5)]))) (.pack .left [(5,6),(19,4),(0,8),(7,7),(1,1)]))))

theorem branch376 : Branch [23, 16, 13] [18, 9, 22, 10, 15, 25, 12] :=
  sound part376 _ _ (by decide +kernel)

private def part377 : Cert := (.split 21 (.pack .core [(9,4),(6,5),(16,5),(18,1),(21,3),(7,7)]) (.split 24 (.split 8 (.split 32 (.conflict 8 8) (.split 0 (.conflict 0 8) (.split 20 (.split 14 (.pack .left [(14,2),(16,4),(2,6),(8,6),(5,3),(9,5),(6,7)]) (.pack .core [(16,4),(6,7),(16,1),(7,2)])) (.split 18 (.split 3 (.conflict 3 5) (.split 19 (.pack .left [(16,1),(9,5),(1,6),(2,2),(24,2)]) (.pack .left [(1,4),(2,2),(24,2),(8,3)]))) (.pack .core [(6,1),(24,2),(8,3)]))))) (.split 20 (.pack .core [(16,4),(14,2),(6,7),(7,2)]) (.pack .core [(16,1),(7,2),(24,2)]))) (.pack .core [(16,1),(7,2),(6,7),(28,1)])))

theorem branch377 : Branch [16, 13] [23, 22, 10, 15, 25, 12] :=
  sound part377 _ _ (by decide +kernel)

private def part378 : Cert := (.conflict 7 2)

theorem branch378 : Branch [11, 7, 9, 13] [16, 15, 25, 12] :=
  sound part378 _ _ (by decide +kernel)

private def part379 : Cert := (.split 6 (.conflict 6 1) (.split 10 (.conflict 7 1) (.split 18 (.pack .left [(3,5),(8,5),(1,4),(9,4),(0,9),(18,2),(4,5),(28,1)]) (.split 17 (.split 21 (.conflict 9 4) (.pack .core [(17,3),(9,5),(27,1)])) (.pack .core [(9,5),(20,1),(26,1)])))))

theorem branch379 : Branch [8, 7, 9, 13] [11, 16, 15, 25, 12] :=
  sound part379 _ _ (by decide +kernel)

private def part380 : Cert := (.split 21 (.conflict 9 4) (.split 5 (.conflict 5 4) (.split 27 (.split 20 (.pack .left [(6,7),(17,1),(4,3),(14,3),(27,1),(20,2),(0,1)]) (.split 37 (.conflict 7 10) (.split 18 (.pack .right [(9,9),(13,5),(17,5),(10,8),(27,2),(9,5)]) (.pack .core [(26,1),(19,4),(6,8)])))) (.split 10 (.pack .left [(4,3),(1,6),(3,7),(14,3),(2,8),(28,1)]) (.pack .left [(1,6),(0,3),(14,3),(4,9),(24,2)])))))

theorem branch380 : Branch [17, 7, 9, 13] [8, 11, 16, 15, 25, 12] :=
  sound part380 _ _ (by decide +kernel)

end FourTermInterval.Mixed38
