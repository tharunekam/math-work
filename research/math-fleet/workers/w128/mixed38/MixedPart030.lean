import MixedCheck

namespace FourTermInterval.Mixed38

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part392 : Cert := (.split 27 (.split 19 (.conflict 19 4) (.split 35 (.conflict 23 4) (.split 22 (.split 4 (.conflict 4 9) (.split 24 (.pack .left [(21,1),(22,2),(10,7),(6,8),(0,1)]) (.split 32 (.pack .left [(17,5),(5,9),(26,2),(1,10)]) (.pack .right [(27,3),(28,3),(8,3)])))) (.pack .core [(21,3),(8,3)])))) (.split 22 (.split 4 (.conflict 4 9) (.split 21 (.pack .core [(21,1),(17,2),(7,7)]) (.pack .left [(22,2),(1,6),(5,6),(6,8)]))) (.pack .left [(17,2),(4,3),(0,1),(24,2),(5,3)])))

theorem branch392 : Branch [31, 23, 13] [20, 29, 18, 9, 16, 15, 25, 12] :=
  sound part392 _ _ (by decide +kernel)

private def part393 : Cert := (.split 3 (.pack .core [(3,8),(3,7),(6,8)]) (.split 7 (.split 10 (.pack .left [(4,3),(1,6),(5,6),(2,4),(21,1)]) (.pack .left [(1,6),(4,1),(21,1),(8,3)])) (.pack .left [(21,1),(5,6),(0,2),(1,9)])))

theorem branch393 : Branch [23, 13] [31, 20, 29, 18, 9, 16, 15, 25, 12] :=
  sound part393 _ _ (by decide +kernel)

private def part394 : Cert := (.split 6 (.conflict 6 7) (.split 34 (.conflict 13 7) (.split 24 (.split 30 (.pack .right [(21,3),(24,3),(27,1),(18,2),(14,6),(10,7),(11,8)]) (.split 22 (.pack .core [(18,2),(20,2),(19,1),(11,3)]) (.pack .core [(18,3),(26,1),(11,3)]))) (.split 29 (.split 21 (.pack .right [(13,8),(18,1),(27,1),(27,2),(17,5),(8,6)]) (.pack .left [(26,1),(2,9),(4,9),(0,10),(3,5),(1,6)])) (.split 19 (.pack .left [(17,1),(19,1),(1,6),(3,8),(2,6),(0,10)]) (.pack .core [(11,3),(18,4)]))))))

theorem branch394 : Branch [27, 20, 13] [23, 9, 16, 15, 25, 12] :=
  sound part394 _ _ (by decide +kernel)

private def part395 : Cert := (.split 14 (.split 26 (.pack .core [(8,6),(20,2),(11,3),(18,1),(28,1)]) (.split 8 (.split 2 (.conflict 2 6) (.pack .left [(8,3),(3,5),(5,1),(0,10),(14,5),(4,9)])) (.pack .core [(11,3),(18,1),(6,8)]))) (.split 24 (.split 22 (.pack .left [(18,2),(20,2),(19,1),(4,9),(3,7),(2,9),(5,1)]) (.pack .left [(24,2),(10,7),(1,6),(5,8),(3,5),(0,2)])) (.split 19 (.pack .left [(17,1),(19,1),(1,6),(2,9),(0,10),(3,1)]) (.split 29 (.pack .left [(5,8),(2,9),(28,1),(4,3),(3,5)]) (.pack .core [(18,4)])))))

theorem branch395 : Branch [20, 13] [27, 23, 9, 16, 15, 25, 12] :=
  sound part395 _ _ (by decide +kernel)

private def part396 : Cert := (.split 5 (.conflict 5 8) (.split 37 (.conflict 13 8) (.split 31 (.split 30 (.split 28 (.conflict 28 1) (.split 32 (.conflict 29 1) (.split 27 (.pack .right [(27,2),(21,3),(21,5),(6,8),(11,8)]) (.pack .left [(1,10),(4,9),(0,7),(3,5),(10,7)])))) (.pack .left [(4,9),(1,10),(0,7),(26,1),(3,5),(10,7)])) (.split 24 (.split 27 (.pack .left [(18,3),(21,3),(26,1),(14,5),(4,3),(0,1)]) (.split 14 (.pack .left [(14,5),(0,7),(22,2),(8,3),(2,4)]) (.pack .left [(1,6),(3,5),(24,2),(0,2)]))) (.split 28 (.pack .left [(26,1),(7,7),(3,5),(1,9),(0,2)]) (.pack .core [(8,3),(18,4)]))))))

theorem branch396 : Branch [21, 29, 13] [20, 23, 9, 16, 15, 25, 12] :=
  sound part396 _ _ (by decide +kernel)

private def part397 : Cert := (.split 30 (.split 28 (.conflict 28 1) (.split 32 (.conflict 29 1) (.split 22 (.pack .left [(4,9),(18,4),(6,8),(1,6),(10,7),(2,3)]) (.split 33 (.pack .core [(27,2),(14,5)]) (.split 24 (.pack .core [(14,5),(10,7)]) (.pack .core [(8,3)])))))) (.split 33 (.split 27 (.conflict 27 2) (.pack .core [(10,7),(14,4)])) (.split 22 (.split 4 (.conflict 4 9) (.split 24 (.pack .core [(22,2),(14,5),(10,7)]) (.pack .left [(26,1),(10,4),(1,6),(2,3)]))) (.pack .core [(26,1),(14,5)]))))

theorem branch397 : Branch [31, 29, 13] [21, 20, 23, 9, 16, 15, 25, 12] :=
  sound part397 _ _ (by decide +kernel)

private def part398 : Cert := (.split 24 (.split 19 (.split 14 (.conflict 14 5) (.split 34 (.conflict 19 5) (.split 28 (.split 26 (.pack .left [(26,1),(22,2),(24,2),(1,6),(3,5)]) (.pack .left [(27,1),(1,6),(3,5),(0,2)])) (.pack .left [(1,6),(3,8),(4,2),(18,4)])))) (.pack .core [(26,1),(8,3)])) (.pack .core [(26,1),(8,3)]))

theorem branch398 : Branch [29, 13] [31, 21, 20, 23, 9, 16, 15, 25, 12] :=
  sound part398 _ _ (by decide +kernel)

private def part399 : Cert := (.split 7 (.split 10 (.split 4 (.conflict 4 3) (.split 19 (.pack .left [(1,6),(0,7),(5,1),(10,7),(3,8),(2,8)]) (.split 14 (.pack .left [(2,4),(10,4),(0,7),(1,2),(8,3)]) (.pack .left [(5,1),(3,7),(2,8),(1,10)])))) (.split 19 (.split 1 (.conflict 1 6) (.pack .left [(5,1),(0,7),(4,9),(3,8),(24,2)])) (.pack .core [(7,7),(18,4)]))) (.split 24 (.pack .core [(22,2),(18,3),(10,7)]) (.pack .core [(8,3),(18,4)])))

theorem branch399 : Branch [13] [29, 20, 23, 9, 16, 15, 25, 12] :=
  sound part399 _ _ (by decide +kernel)

private def part400 : Cert := (.conflict 8 6)

theorem branch400 : Branch [8, 26, 20, 14] [13, 25, 12] :=
  sound part400 _ _ (by decide +kernel)

end FourTermInterval.Mixed38
