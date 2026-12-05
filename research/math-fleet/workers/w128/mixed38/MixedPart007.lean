import MixedCheck

namespace FourTermInterval.Mixed38

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part100 : Cert := (.split 19 (.split 26 (.split 25 (.pack .left [(25,1),(19,3),(5,7),(1,9),(23,1),(0,4),(13,6),(15,2)]) (.pack .left [(5,7),(1,9),(26,1),(22,2),(0,4),(13,2),(3,9)])) (.split 37 (.conflict 10 9) (.split 1 (.conflict 1 9) (.split 25 (.pack .left [(19,3),(19,2),(0,4),(13,6),(27,1),(3,7)]) (.pack .core [(27,1),(13,2),(21,1)]))))) (.split 22 (.pack .core [(22,2),(22,3),(12,5),(8,7)]) (.pack .core [(25,1),(28,1),(9,4)])))

theorem branch100 : Branch [28, 8, 10, 12] [20, 7, 11, 16, 6, 14, 18] :=
  sound part100 _ _ (by decide +kernel)

private def part101 : Cert := (.split 15 (.split 22 (.split 29 (.conflict 8 7) (.split 20 (.pack .left [(5,5),(10,5),(1,7),(19,1),(20,2),(0,4),(12,5)]) (.pack .core [(12,5),(21,1),(13,6)]))) (.split 20 (.pack .core [(10,5),(13,2),(20,3),(9,6)]) (.pack .core [(13,2),(9,6),(23,1)]))) (.split 17 (.pack .core [(10,7),(12,5),(17,4),(17,3)]) (.split 0 (.pack .left [(0,4),(0,10),(0,1),(5,7),(21,1),(25,2)]) (.split 23 (.pack .core [(20,1),(23,1),(19,4)]) (.pack .core [(19,1),(24,1)])))))

theorem branch101 : Branch [8, 10, 12] [28, 7, 11, 16, 6, 14, 18] :=
  sound part101 _ _ (by decide +kernel)

private def part102 : Cert := (.conflict 10 1)

theorem branch102 : Branch [11, 13, 10, 12] [8, 18] :=
  sound part102 _ _ (by decide +kernel)

private def part103 : Cert := (.split 19 (.conflict 10 3) (.split 14 (.conflict 10 2) (.split 7 (.conflict 7 3) (.split 22 (.split 28 (.conflict 10 6) (.split 4 (.conflict 4 6) (.split 24 (.pack .core [(12,4),(21,1),(10,7),(6,3),(24,1)]) (.split 27 (.pack .core [(12,5),(6,7),(9,7),(16,5)]) (.pack .core [(9,7),(10,5),(16,5)]))))) (.split 20 (.pack .core [(12,4),(10,5),(6,7),(17,3),(28,1)]) (.split 9 (.pack .core [(6,3),(9,4),(9,7),(24,1)]) (.split 21 (.pack .core [(13,4),(16,5),(21,3)]) (.pack .core [(10,7),(25,1)]))))))))

theorem branch103 : Branch [16, 13, 10, 12] [11, 8, 18] :=
  sound part103 _ _ (by decide +kernel)

private def part104 : Cert := (.conflict 12 1)

theorem branch104 : Branch [14, 15, 13, 10, 12] [16, 11, 8, 18] :=
  sound part104 _ _ (by decide +kernel)

private def part105 : Cert := (.split 25 (.conflict 10 5) (.split 5 (.conflict 5 5) (.split 27 (.split 6 (.conflict 6 7) (.split 17 (.pack .left [(13,2),(12,5),(4,3),(17,3),(9,4),(3,7),(0,10)]) (.pack .core [(9,6),(15,4),(27,1),(20,2)]))) (.split 28 (.split 19 (.pack .left [(13,2),(4,8),(1,9),(19,1),(6,3),(0,10),(20,3)]) (.split 4 (.conflict 4 8) (.split 36 (.conflict 12 8) (.split 24 (.pack .left [(20,2),(6,3),(3,7),(0,10),(7,8)]) (.pack .left [(6,3),(0,10),(20,1),(2,5)]))))) (.split 17 (.pack .left [(13,2),(4,3),(6,3),(17,3),(3,7),(0,10)]) (.pack .left [(4,3),(6,3),(0,10),(19,1),(20,3)]))))))

theorem branch105 : Branch [20, 15, 13, 10, 12] [14, 16, 11, 8, 18] :=
  sound part105 _ _ (by decide +kernel)

private def part106 : Cert := (.split 17 (.pack .core [(13,2),(6,3),(13,4),(7,5),(10,7),(26,1)]) (.split 19 (.split 25 (.pack .left [(7,6),(13,6),(19,2),(6,3),(19,3),(0,5),(24,1),(1,1)]) (.split 26 (.pack .right [(12,7),(6,3),(15,4),(10,9),(26,3),(22,4),(21,5)]) (.pack .left [(4,3),(6,3),(15,4),(0,5),(1,9),(3,9)]))) (.split 9 (.pack .core [(6,3),(9,6),(7,8),(22,2)]) (.split 7 (.split 4 (.conflict 4 3) (.split 23 (.pack .core [(7,8),(21,1),(23,2)]) (.pack .core [(24,1),(28,1)]))) (.pack .core [(21,1),(25,1)])))))

theorem branch106 : Branch [15, 13, 10, 12] [20, 14, 16, 11, 8, 18] :=
  sound part106 _ _ (by decide +kernel)

private def part107 : Cert := (.split 22 (.conflict 7 5) (.split 21 (.pack .left [(4,3),(9,4),(13,4),(2,5),(17,2),(0,7),(3,7),(5,8),(6,7)]) (.split 4 (.conflict 4 3) (.split 19 (.pack .left [(2,5),(1,6),(7,6),(5,4),(3,7),(14,3),(26,1)]) (.split 2 (.conflict 2 5) (.split 24 (.pack .left [(3,7),(10,7),(5,4),(23,1),(6,7)]) (.split 9 (.pack .left [(5,4),(3,3),(1,8),(14,3)]) (.pack .left [(1,2),(14,3),(25,1)]))))))))

theorem branch107 : Branch [17, 7, 13, 10, 12] [15, 16, 11, 8, 18] :=
  sound part107 _ _ (by decide +kernel)

private def part108 : Cert := (.conflict 4 3)

theorem branch108 : Branch [4, 7, 13, 10, 12] [17, 15, 16, 11, 8, 18] :=
  sound part108 _ _ (by decide +kernel)

private def part109 : Cert := (.split 25 (.conflict 7 6) (.split 1 (.conflict 1 6) (.split 26 (.split 33 (.conflict 12 7) (.split 5 (.conflict 5 7) (.split 28 (.pack .left [(26,1),(22,2),(7,7),(3,3),(0,10)]) (.pack .left [(19,1),(3,3),(19,4),(14,5)])))) (.split 28 (.split 37 (.conflict 10 9) (.split 21 (.pack .left [(7,7),(19,1),(5,8),(3,9),(19,4)]) (.split 20 (.pack .left [(6,7),(0,10),(3,2),(14,5)]) (.pack .left [(27,1),(3,2),(2,4)])))) (.pack .left [(19,1),(3,2),(2,4),(19,4)])))))

theorem branch109 : Branch [19, 7, 13, 10, 12] [4, 17, 15, 16, 11, 8, 18] :=
  sound part109 _ _ (by decide +kernel)

end FourTermInterval.Mixed38
