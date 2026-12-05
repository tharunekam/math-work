import MixedCheck

namespace FourTermInterval.Mixed38

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part381 : Cert := (.split 1 (.conflict 1 4) (.split 3 (.conflict 3 2) (.split 21 (.split 29 (.conflict 5 8) (.split 14 (.pack .left [(0,7),(7,7),(4,1),(9,5),(20,1)]) (.split 27 (.pack .left [(21,3),(6,7),(4,3),(0,9)]) (.pack .left [(4,1),(18,1),(21,1)])))) (.split 4 (.pack .left [(4,1),(4,3),(4,5),(4,9),(13,5)]) (.split 27 (.pack .left [(6,7),(0,9),(26,1),(19,4)]) (.pack .left [(9,5),(13,5),(0,10)]))))))

theorem branch381 : Branch [5, 7, 9, 13] [17, 8, 11, 16, 15, 25, 12] :=
  sound part381 _ _ (by decide +kernel)

private def part382 : Cert := (.split 19 (.split 14 (.pack .left [(4,5),(9,5),(1,6),(0,7),(2,4),(14,4),(19,4)]) (.pack .left [(1,6),(4,3),(18,1),(0,3),(19,4),(22,2)])) (.split 10 (.split 4 (.conflict 4 3) (.split 18 (.pack .left [(6,4),(13,5),(2,8),(0,9),(18,2)]) (.split 20 (.pack .core [(6,7),(20,1),(28,1)]) (.split 21 (.pack .left [(0,7),(21,1),(26,1)]) (.pack .left [(0,3),(26,1)]))))) (.pack .core [(6,7),(7,7),(18,4)])))

theorem branch382 : Branch [7, 9, 13] [5, 17, 8, 11, 16, 15, 25, 12] :=
  sound part382 _ _ (by decide +kernel)

private def part383 : Cert := (.split 21 (.conflict 9 4) (.split 5 (.conflict 5 4) (.split 18 (.split 23 (.pack .left [(8,5),(13,5),(17,1),(11,6),(0,9),(6,4),(18,4),(1,1)]) (.split 27 (.pack .left [(0,9),(3,5),(6,7),(2,8),(4,9),(27,1),(9,5)]) (.pack .core [(17,1),(8,1),(14,4),(28,1)]))) (.split 20 (.split 14 (.pack .left [(11,3),(14,3),(4,5),(2,6),(6,7),(20,2),(0,10)]) (.pack .core [(17,3),(6,7),(8,1),(28,1)])) (.split 24 (.pack .core [(9,5),(10,7),(22,2),(11,6)]) (.pack .core [(8,1),(26,1),(6,8)]))))))

theorem branch383 : Branch [17, 9, 13] [7, 16, 15, 25, 12] :=
  sound part383 _ _ (by decide +kernel)

private def part384 : Cert := (.split 27 (.split 23 (.pack .core [(8,5),(13,5),(18,3),(19,4),(6,7),(10,4)]) (.split 36 (.conflict 9 9) (.split 0 (.conflict 0 9) (.split 20 (.pack .core [(6,7),(18,1),(18,2),(8,1),(26,1)]) (.pack .left [(18,3),(1,4),(3,5),(26,1),(6,4),(4,9)]))))) (.split 23 (.pack .core [(8,5),(13,5),(18,1),(6,4),(18,4)]) (.pack .core [(8,1),(18,1),(14,4),(28,1)])))

theorem branch384 : Branch [18, 9, 13] [17, 7, 16, 15, 25, 12] :=
  sound part384 _ _ (by decide +kernel)

private def part385 : Cert := (.split 21 (.split 5 (.conflict 5 8) (.split 37 (.conflict 13 8) (.split 31 (.split 30 (.pack .core [(28,1),(21,3),(6,8),(8,1),(20,3)]) (.split 27 (.pack .core [(26,1),(19,4),(6,7),(8,1)]) (.pack .left [(4,9),(1,10),(0,3),(20,3),(9,5)]))) (.split 24 (.pack .core [(21,1),(21,3),(9,5),(8,1)]) (.pack .core [(8,1),(19,1),(26,1)]))))) (.pack .core [(9,5),(20,3),(8,1),(27,1)]))

theorem branch385 : Branch [29, 9, 13] [18, 17, 7, 16, 15, 25, 12] :=
  sound part385 _ _ (by decide +kernel)

private def part386 : Cert := (.split 24 (.pack .core [(9,5),(8,1),(21,1),(24,2)]) (.split 5 (.split 1 (.conflict 1 4) (.split 14 (.pack .core [(5,3),(6,8),(19,4)]) (.pack .core [(8,1),(6,7)]))) (.split 20 (.pack .core [(6,7),(8,1),(19,1)]) (.pack .core [(8,1),(19,4)]))))

theorem branch386 : Branch [9, 13] [29, 18, 17, 7, 16, 15, 25, 12] :=
  sound part386 _ _ (by decide +kernel)

private def part387 : Cert := (.split 28 (.conflict 13 5) (.split 8 (.conflict 8 5) (.split 20 (.split 17 (.pack .left [(17,1),(14,3),(17,3),(20,1),(5,6),(6,7),(4,3),(0,1)]) (.pack .core [(18,1),(18,2),(20,3),(6,7)])) (.pack .core [(21,1),(6,4),(19,4),(11,6)]))))

theorem branch387 : Branch [18, 23, 13] [9, 16, 15, 25, 12] :=
  sound part387 _ _ (by decide +kernel)

private def part388 : Cert := (.split 11 (.conflict 11 6) (.split 26 (.pack .core [(17,3),(26,1),(17,2),(10,7),(6,8)]) (.pack .core [(17,2),(14,3),(27,1),(10,7)])))

theorem branch388 : Branch [17, 29, 23, 13] [18, 9, 16, 15, 25, 12] :=
  sound part388 _ _ (by decide +kernel)

private def part389 : Cert := (.split 20 (.conflict 20 3) (.split 32 (.conflict 23 3) (.split 21 (.split 5 (.conflict 5 8) (.split 31 (.split 27 (.pack .left [(26,1),(19,4),(21,1),(1,10),(0,7),(4,2)]) (.pack .right [(21,5),(13,8),(21,1),(28,1),(29,2)])) (.split 37 (.conflict 13 8) (.split 24 (.pack .left [(21,1),(26,1),(14,5),(4,3),(0,1)]) (.pack .left [(26,1),(4,3),(0,1),(6,8)]))))) (.split 27 (.pack .core [(26,1),(19,4),(6,8)]) (.pack .core [(28,1),(14,5)])))))

theorem branch389 : Branch [26, 29, 23, 13] [17, 18, 9, 16, 15, 25, 12] :=
  sound part389 _ _ (by decide +kernel)

private def part390 : Cert := (.split 21 (.split 5 (.conflict 5 8) (.split 37 (.conflict 13 8) (.split 22 (.pack .left [(20,1),(21,1),(4,9),(27,1),(1,6),(2,4)]) (.split 27 (.pack .left [(27,1),(19,4),(6,7),(4,3),(0,1)]) (.pack .left [(28,1),(4,3),(14,5),(2,9)]))))) (.split 31 (.split 27 (.pack .left [(19,4),(27,1),(6,7),(4,9),(0,1),(5,3)]) (.pack .left [(28,1),(4,9),(14,5),(2,9),(5,1)])) (.pack .core [(27,1),(14,5)])))

theorem branch390 : Branch [29, 23, 13] [26, 17, 18, 9, 16, 15, 25, 12] :=
  sound part390 _ _ (by decide +kernel)

private def part391 : Cert := (.split 17 (.pack .core [(14,3),(17,3),(20,1),(6,7),(10,7)]) (.split 27 (.pack .core [(6,7),(20,1),(19,4),(8,6)]) (.split 22 (.pack .left [(20,1),(20,2),(4,9),(1,6),(2,6),(0,10)]) (.split 14 (.pack .core [(8,6),(7,7)]) (.pack .core [(24,2)])))))

theorem branch391 : Branch [20, 23, 13] [29, 18, 9, 16, 15, 25, 12] :=
  sound part391 _ _ (by decide +kernel)

end FourTermInterval.Mixed38
