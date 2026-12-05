import MixedCheck

namespace FourTermInterval.Mixed38

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part60 : Cert := (.split 20 (.conflict 17 1) (.split 16 (.conflict 16 1) (.split 7 (.pack .left [(2,5),(7,5),(7,6),(5,7),(3,3),(17,2),(1,3),(28,1)]) (.split 23 (.pack .core [(17,2),(19,4),(13,5),(11,6),(18,4)]) (.pack .core [(12,5),(9,1),(13,4),(28,1)])))))

theorem branch60 : Branch [17, 19, 6, 18, 12] [0, 8, 14, 15, 24] :=
  sound part60 _ _ (by decide +kernel)

private def part61 : Cert := (.split 16 (.split 13 (.conflict 10 3) (.split 22 (.pack .left [(16,2),(16,3),(18,4),(4,6),(10,6),(5,7),(2,8),(9,1)]) (.split 11 (.pack .left [(9,1),(1,5),(6,5),(5,7),(2,8),(4,7),(3,8)]) (.pack .left [(5,7),(2,8),(18,1),(3,3),(1,9),(19,4)])))) (.pack .left [(5,7),(2,8),(9,1),(18,1),(18,4),(1,9),(4,3),(19,4)]))

theorem branch61 : Branch [10, 26, 19, 6, 18, 12] [17, 0, 8, 14, 15, 24] :=
  sound part61 _ _ (by decide +kernel)

private def part62 : Cert := (.split 33 (.conflict 12 7) (.split 5 (.conflict 5 7) (.split 22 (.split 30 (.conflict 18 4) (.split 16 (.pack .left [(16,2),(13,3),(16,3),(3,3),(1,5),(16,5)]) (.pack .left [(18,1),(3,3),(19,3),(19,4),(1,6)]))) (.split 21 (.pack .left [(18,1),(19,2),(3,3),(6,5),(26,1),(1,6)]) (.split 27 (.pack .left [(25,1),(3,3),(19,4),(6,7),(1,5)]) (.pack .left [(3,3),(20,3),(1,5),(7,6)]))))))

theorem branch62 : Branch [26, 19, 6, 18, 12] [10, 17, 0, 8, 14, 15, 24] :=
  sound part62 _ _ (by decide +kernel)

private def part63 : Cert := (.split 13 (.split 25 (.pack .core [(7,6),(13,6),(10,1),(18,1),(13,3),(13,5)]) (.split 10 (.pack .left [(10,3),(10,1),(3,3),(1,6),(18,1),(13,5),(4,9)]) (.pack .left [(13,5),(13,3),(6,7),(1,6),(3,3),(5,8)]))) (.split 21 (.split 20 (.conflict 18 1) (.split 25 (.pack .left [(19,2),(3,3),(16,3),(4,7),(25,2),(1,9)]) (.pack .left [(3,3),(6,5),(4,1),(19,4),(1,9)]))) (.split 28 (.split 25 (.pack .right [(19,3),(25,3),(18,5),(11,7),(12,8),(10,9),(27,1)]) (.pack .core [(9,1),(27,1),(16,2)])) (.pack .core [(9,1),(16,2),(19,4)]))))

theorem branch63 : Branch [19, 6, 18, 12] [26, 17, 0, 8, 14, 15, 24] :=
  sound part63 _ _ (by decide +kernel)

private def part64 : Cert := (.conflict 3 3)

theorem branch64 : Branch [3, 9, 6, 18, 12] [19, 0, 8, 14, 15, 24] :=
  sound part64 _ _ (by decide +kernel)

private def part65 : Cert := (.split 10 (.conflict 9 1) (.split 16 (.pack .left [(1,5),(6,5),(5,2),(16,2),(2,7),(4,7),(26,1)]) (.pack .left [(5,2),(4,7),(2,9),(1,10),(12,5),(13,5)])))

theorem branch65 : Branch [11, 9, 6, 18, 12] [3, 19, 0, 8, 14, 15, 24] :=
  sound part65 _ _ (by decide +kernel)

private def part66 : Cert := (.split 36 (.conflict 9 9) (.split 17 (.split 22 (.conflict 12 5) (.split 13 (.pack .left [(5,4),(9,4),(6,7),(2,5),(13,5),(1,8)]) (.split 25 (.pack .left [(1,8),(25,1),(21,2),(25,2),(2,5)]) (.split 7 (.pack .left [(2,5),(4,1),(26,1),(9,7)]) (.pack .core [(26,1),(9,7)]))))) (.split 23 (.pack .right [(23,2),(23,4),(18,5),(9,7),(6,7),(22,5),(10,8)]) (.split 13 (.pack .left [(6,7),(1,4),(18,4),(4,3),(25,2)]) (.pack .left [(16,2),(27,1),(2,8),(4,1)])))))

theorem branch66 : Branch [27, 9, 6, 18, 12] [11, 3, 19, 0, 8, 14, 15, 24] :=
  sound part66 _ _ (by decide +kernel)

private def part67 : Cert := (.split 17 (.pack .left [(9,4),(7,5),(1,8),(4,8),(9,7),(2,8)]) (.split 23 (.split 16 (.pack .left [(2,7),(9,7),(16,2),(13,5),(4,1)]) (.pack .left [(13,5),(4,1),(20,1),(2,8)])) (.pack .left [(4,1),(16,2),(2,8),(28,1)])))

theorem branch67 : Branch [9, 6, 18, 12] [27, 11, 3, 19, 0, 8, 14, 15, 24] :=
  sound part67 _ _ (by decide +kernel)

private def part68 : Cert := (.split 17 (.pack .core [(7,5),(12,5),(16,2),(18,4),(10,1),(22,3)]) (.split 16 (.pack .core [(16,2),(18,4),(6,5),(10,6),(23,2)]) (.pack .core [(18,4),(10,1),(20,1),(22,3)])))

theorem branch68 : Branch [22, 6, 18, 12] [9, 19, 0, 8, 14, 15, 24] :=
  sound part68 _ _ (by decide +kernel)

private def part69 : Cert := (.split 25 (.split 4 (.conflict 4 7) (.split 32 (.conflict 11 7) (.split 21 (.pack .left [(6,5),(10,1),(21,2),(17,4),(3,9),(1,10)]) (.split 13 (.pack .left [(10,1),(1,5),(13,5),(6,7),(2,5)]) (.split 29 (.pack .left [(23,2),(1,5),(2,9),(28,1)]) (.pack .left [(1,5),(25,1),(2,5)])))))) (.split 16 (.pack .left [(1,5),(6,5),(10,1),(3,1),(2,5),(26,1)]) (.pack .left [(10,1),(3,1),(2,5),(1,10),(26,1)])))

theorem branch69 : Branch [11, 6, 18, 12] [22, 9, 19, 0, 8, 14, 15, 24] :=
  sound part69 _ _ (by decide +kernel)

private def part70 : Cert := (.split 28 (.split 23 (.split 13 (.conflict 13 5) (.split 33 (.conflict 18 5) (.split 20 (.split 26 (.pack .left [(17,3),(20,3),(4,8),(25,1),(2,8)]) (.pack .left [(4,8),(28,1),(21,2),(2,5)])) (.pack .left [(3,1),(25,1),(28,1),(2,5)])))) (.pack .core [(25,1),(28,1),(7,3)])) (.split 26 (.split 10 (.pack .left [(2,8),(3,1),(7,3),(17,3),(25,2)]) (.pack .core [(17,3),(16,5)])) (.pack .core [(6,7),(17,4)])))

theorem branch70 : Branch [6, 18, 12] [11, 22, 9, 19, 0, 8, 14, 15, 24] :=
  sound part70 _ _ (by decide +kernel)

private def part71 : Cert := (.conflict 17 1)

theorem branch71 : Branch [20, 17, 19, 18, 12] [6, 14, 15, 24] :=
  sound part71 _ _ (by decide +kernel)

private def part72 : Cert := (.split 16 (.conflict 16 1) (.split 23 (.split 21 (.conflict 17 2) (.split 27 (.pack .left [(19,4),(12,5),(23,2),(2,5),(8,5),(5,6),(0,9),(1,9)]) (.split 13 (.pack .left [(8,5),(13,5),(10,1),(5,4),(2,5),(13,6),(18,4)]) (.pack .right [(7,5),(17,6),(12,7),(19,6),(9,1),(28,2)])))) (.split 26 (.split 22 (.pack .left [(18,4),(7,5),(12,5),(5,7),(19,3),(2,8),(0,4),(9,4)]) (.split 10 (.pack .left [(2,8),(5,7),(10,1),(1,9),(7,1),(3,9),(25,2)]) (.split 33 (.conflict 12 7) (.split 5 (.conflict 5 7) (.split 25 (.pack .left [(25,1),(13,4),(2,5),(4,7),(1,8)]) (.pack .left [(2,5),(26,1),(0,4),(9,4)])))))) (.pack .core [(7,5),(9,1),(13,4),(27,1)]))))

theorem branch72 : Branch [17, 19, 18, 12] [20, 6, 14, 15, 24] :=
  sound part72 _ _ (by decide +kernel)

end FourTermInterval.Mixed38
