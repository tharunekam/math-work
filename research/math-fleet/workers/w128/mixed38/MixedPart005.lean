import MixedCheck

namespace FourTermInterval.Mixed38

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part73 : Cert := (.split 13 (.pack .left [(10,1),(10,3),(5,7),(2,8),(18,1),(4,3),(18,4),(3,5),(13,5),(13,6)]) (.split 28 (.split 22 (.pack .left [(19,3),(18,4),(10,6),(5,7),(2,8),(1,9),(9,1),(18,1),(26,1)]) (.pack .left [(5,7),(2,8),(1,9),(9,1),(18,1),(25,1),(28,1),(0,4)])) (.split 34 (.conflict 10 8) (.split 2 (.conflict 2 8) (.split 33 (.conflict 12 7) (.split 5 (.conflict 5 7) (.split 21 (.pack .left [(18,1),(9,1),(19,2),(18,4),(16,5),(1,3)]) (.pack .core [(9,1),(18,4),(19,4),(8,4)]))))))))

theorem branch73 : Branch [10, 26, 19, 18, 12] [17, 6, 14, 15, 24] :=
  sound part73 _ _ (by decide +kernel)

private def part74 : Cert := (.split 33 (.conflict 12 7) (.split 22 (.split 30 (.conflict 18 4) (.split 20 (.pack .left [(18,1),(16,2),(5,7),(19,3),(20,3),(0,4),(1,6),(3,8)]) (.split 25 (.pack .left [(16,3),(19,3),(5,7),(19,2),(7,6),(4,7),(25,2)]) (.split 5 (.conflict 5 7) (.split 13 (.pack .left [(13,3),(3,5),(13,5),(1,6),(4,9)]) (.pack .core [(26,1),(11,5)])))))) (.split 5 (.conflict 5 7) (.split 21 (.pack .left [(18,1),(19,2),(11,5),(3,9),(26,1),(0,4),(1,6)]) (.split 27 (.pack .left [(25,1),(19,4),(3,8),(0,9),(4,4),(1,6)]) (.pack .core [(7,6),(8,4),(28,1)]))))))

theorem branch74 : Branch [26, 19, 18, 12] [10, 17, 6, 14, 15, 24] :=
  sound part74 _ _ (by decide +kernel)

private def part75 : Cert := (.split 13 (.pack .core [(10,1),(18,1),(13,3),(8,5),(7,6),(27,1)]) (.split 20 (.split 21 (.conflict 18 1) (.pack .core [(8,4),(19,3),(9,1),(19,4)])) (.split 25 (.pack .core [(19,2),(16,3),(9,1),(25,2)]) (.split 27 (.pack .core [(19,4),(9,1),(27,1)]) (.pack .core [(9,1),(28,1)])))))

theorem branch75 : Branch [19, 18, 12] [26, 17, 6, 14, 15, 24] :=
  sound part75 _ _ (by decide +kernel)

private def part76 : Cert := (.pack .core [(7,5),(12,5),(16,2),(18,4),(9,1),(22,3),(8,5)])

theorem branch76 : Branch [17, 22, 18, 12] [19, 6, 14, 15, 24] :=
  sound part76 _ _ (by decide +kernel)

private def part77 : Cert := (.split 20 (.conflict 16 2) (.split 10 (.pack .core [(10,6),(9,1),(7,3),(18,4),(21,2)]) (.split 30 (.split 26 (.conflict 18 4) (.split 23 (.pack .core [(9,7),(8,5),(27,1)]) (.pack .core [(27,1),(7,2)]))) (.pack .core [(22,3),(8,5),(11,5)]))))

theorem branch77 : Branch [16, 22, 18, 12] [17, 19, 6, 14, 15, 24] :=
  sound part77 _ _ (by decide +kernel)

private def part78 : Cert := (.split 26 (.split 30 (.conflict 18 4) (.split 10 (.split 2 (.conflict 2 8) (.pack .core [(10,1),(20,1),(26,1),(7,1)])) (.pack .core [(20,1),(25,1),(7,2)]))) (.split 13 (.split 23 (.pack .left [(8,5),(13,5),(10,1),(20,1),(4,9),(23,2),(1,4)]) (.split 11 (.pack .core [(10,1),(7,2),(22,3)]) (.pack .core [(22,3),(7,1)]))) (.pack .core [(9,1),(20,1),(22,3)])))

theorem branch78 : Branch [22, 18, 12] [16, 17, 19, 6, 14, 15, 24] :=
  sound part78 _ _ (by decide +kernel)

private def part79 : Cert := (.split 13 (.pack .core [(8,5),(13,5),(10,1),(21,2),(17,3),(9,7)]) (.split 28 (.split 33 (.conflict 18 5) (.split 20 (.pack .core [(8,4),(17,3),(21,2),(9,1),(28,1)]) (.split 27 (.split 29 (.pack .left [(26,1),(27,1),(23,2),(11,6),(0,9),(4,4),(1,2)]) (.pack .right [(25,1),(23,4),(9,9),(28,2),(7,10)])) (.split 30 (.split 16 (.pack .left [(9,7),(3,9),(28,1),(4,4),(5,6),(2,8)]) (.pack .left [(28,1),(3,9),(9,1),(0,4),(2,5)])) (.pack .core [(9,1),(17,4)]))))) (.split 29 (.pack .core [(23,2),(20,3),(11,6),(9,7)]) (.pack .core [(9,1),(21,2),(17,3)]))))

theorem branch79 : Branch [23, 18, 12] [22, 19, 6, 14, 15, 24] :=
  sound part79 _ _ (by decide +kernel)

private def part80 : Cert := (.split 11 (.split 10 (.split 9 (.conflict 9 1) (.split 13 (.conflict 10 1) (.split 26 (.pack .left [(2,8),(11,5),(4,7),(26,1),(0,10),(1,2)]) (.pack .core [(8,4),(27,1)])))) (.split 25 (.pack .core [(25,1),(7,2),(8,4),(17,4)]) (.pack .core [(7,2),(8,4),(26,1)]))) (.split 8 (.split 16 (.pack .core [(8,4),(7,1),(16,5),(27,1)]) (.pack .core [(7,1),(28,1),(13,4)])) (.split 27 (.split 9 (.pack .left [(0,9),(2,5),(25,2),(3,9),(1,4),(4,8)]) (.pack .core [(25,1),(7,3)])) (.pack .core [(28,1),(7,3)]))))

theorem branch80 : Branch [18, 12] [23, 22, 19, 6, 14, 15, 24] :=
  sound part80 _ _ (by decide +kernel)

private def part81 : Cert := (.conflict 8 2)

theorem branch81 : Branch [14, 8, 10, 12] [18] :=
  sound part81 _ _ (by decide +kernel)

private def part82 : Cert := (.conflict 6 2)

theorem branch82 : Branch [6, 8, 10, 12] [14, 18] :=
  sound part82 _ _ (by decide +kernel)

private def part83 : Cert := (.conflict 8 4)

theorem branch83 : Branch [20, 16, 8, 10, 12] [6, 14, 18] :=
  sound part83 _ _ (by decide +kernel)

private def part84 : Cert := (.split 28 (.conflict 10 6) (.split 4 (.conflict 4 4) (.split 13 (.pack .core [(7,3),(13,3),(10,1),(12,5),(8,7),(9,7),(16,5)]) (.split 9 (.pack .left [(7,1),(8,1),(16,3),(12,5),(1,7),(2,7),(0,8),(16,5)]) (.split 17 (.pack .left [(7,5),(12,5),(16,3),(1,7),(3,7),(2,3),(16,5)]) (.split 24 (.split 32 (.conflict 8 8) (.split 0 (.conflict 0 8) (.split 23 (.pack .left [(21,1),(22,1),(1,7),(2,3),(19,4)]) (.pack .left [(16,3),(1,7),(2,3),(21,3)])))) (.pack .core [(16,3),(8,7),(11,5)])))))))

theorem branch84 : Branch [22, 16, 8, 10, 12] [20, 6, 14, 18] :=
  sound part84 _ _ (by decide +kernel)

end FourTermInterval.Mixed38
