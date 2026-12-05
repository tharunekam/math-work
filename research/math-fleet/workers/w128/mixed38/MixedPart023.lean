import MixedCheck

namespace FourTermInterval.Mixed38

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part302 : Cert := (.split 30 (.pack .core [(15,5),(6,1),(28,1),(18,4)]) (.split 8 (.pack .left [(6,1),(3,5),(22,3),(2,6)]) (.split 22 (.pack .left [(22,3),(18,2),(0,3)]) (.split 28 (.split 31 (.split 34 (.conflict 25 3) (.split 24 (.split 32 (.pack .left [(20,4),(0,3)]) (.split 2 (.pack .right [(2,11)]) (.pack .left [(0,3)]))) (.pack .left [(0,3)]))) (.pack .left [(0,3)])) (.pack .left [(0,3)])))))

theorem branch302 : Branch [13, 9, 17, 25] [16, 5, 10, 23, 11, 33, 1, 21, 27, 19, 12] :=
  sound part302 _ _ (by decide +kernel)

private def part303 : Cert := (.split 15 (.pack .core [(14,1),(15,5),(6,1),(22,3)]) (.pack .core [(6,1),(22,3),(14,2)]))

theorem branch303 : Branch [9, 17, 25] [13, 10, 23, 11, 33, 1, 21, 27, 19, 12] :=
  sound part303 _ _ (by decide +kernel)

private def part304 : Cert := (.split 26 (.conflict 17 3) (.split 14 (.conflict 14 3) (.split 15 (.pack .core [(10,5),(15,5),(15,1),(22,1),(11,2)]) (.split 11 (.split 29 (.conflict 11 6) (.split 18 (.pack .left [(5,6),(4,7),(22,1),(8,5),(1,5),(0,10)]) (.pack .core [(22,1),(7,3)]))) (.pack .core [(22,1),(8,5),(28,1)])))))

theorem branch304 : Branch [20, 23, 17, 25] [9, 21, 27, 19, 12] :=
  sound part304 _ _ (by decide +kernel)

private def part305 : Cert := (.split 11 (.split 29 (.conflict 11 6) (.split 5 (.conflict 5 6) (.split 18 (.pack .core [(8,5),(23,1),(15,1),(6,4),(22,3)]) (.pack .core [(23,1),(11,2),(8,3),(22,3)])))) (.split 24 (.pack .core [(22,1),(23,1),(10,7),(14,1),(8,5)]) (.split 29 (.split 35 (.conflict 17 6) (.split 28 (.split 31 (.pack .core [(28,1),(22,3),(13,5),(7,8)]) (.split 18 (.pack .core [(13,5),(15,1),(6,4)]) (.pack .right [(23,3),(25,4),(15,7),(7,9)]))) (.pack .right [(23,3),(25,4),(7,9),(8,5),(15,7)]))) (.pack .core [(14,1),(22,3),(8,5)]))))

theorem branch305 : Branch [23, 17, 25] [20, 9, 21, 27, 19, 12] :=
  sound part305 _ _ (by decide +kernel)

private def part306 : Cert := (.split 20 (.pack .core [(15,5),(10,5),(11,2),(15,1),(22,3),(8,6)]) (.split 16 (.pack .right [(14,1),(15,1),(11,2),(7,9),(22,3),(25,4),(8,8),(6,10)]) (.split 11 (.pack .core [(11,2),(8,3),(10,7),(18,4)]) (.split 22 (.pack .core [(22,3),(8,7),(10,4)]) (.split 10 (.pack .left [(0,5),(3,7),(4,2),(2,8),(28,1)]) (.pack .core [(28,1)]))))))

theorem branch306 : Branch [15, 17, 25] [23, 9, 21, 27, 19, 12] :=
  sound part306 _ _ (by decide +kernel)

private def part307 : Cert := (.split 11 (.split 8 (.conflict 8 3) (.split 20 (.conflict 11 3) (.split 18 (.pack .core [(6,4),(14,4),(28,1)]) (.pack .core [(22,3),(7,3)])))) (.split 10 (.pack .core [(6,4),(10,7),(7,3),(8,6)]) (.split 20 (.pack .core [(14,2),(8,6),(22,3)]) (.pack .core [(14,4),(28,1)]))))

theorem branch307 : Branch [14, 17, 25] [15, 23, 9, 21, 27, 19, 12] :=
  sound part307 _ _ (by decide +kernel)

private def part308 : Cert := (.split 31 (.split 28 (.pack .right [(22,3),(25,3),(28,1),(10,7),(31,2),(11,7),(6,10)]) (.split 10 (.pack .core [(10,7),(7,3),(18,4)]) (.split 30 (.split 32 (.pack .left [(29,1),(11,7),(8,8),(4,9),(0,1)]) (.pack .right [(20,5),(18,4),(25,4),(7,9)])) (.pack .left [(4,7),(0,1),(5,1),(20,2)])))) (.split 18 (.split 11 (.split 4 (.conflict 4 7) (.split 32 (.conflict 11 7) (.split 22 (.pack .core [(18,2),(18,4),(10,6)]) (.pack .core [(24,2),(7,3)])))) (.pack .core [(16,2),(24,2)])) (.pack .core [(20,2),(7,3)])))

theorem branch308 : Branch [17, 25] [14, 15, 23, 9, 21, 27, 19, 12] :=
  sound part308 _ _ (by decide +kernel)

private def part309 : Cert := (.conflict 22 1)

theorem branch309 : Branch [23, 24, 22, 25] [17, 27, 19, 12] :=
  sound part309 _ _ (by decide +kernel)

private def part310 : Cert := (.split 26 (.conflict 22 2) (.pack .core [(22,3),(10,6),(18,2),(6,8),(8,7),(7,2)]))

theorem branch310 : Branch [28, 24, 22, 25] [23, 17, 27, 19, 12] :=
  sound part310 _ _ (by decide +kernel)

private def part311 : Cert := (.split 18 (.conflict 18 2) (.split 26 (.conflict 20 2) (.split 15 (.pack .core [(10,5),(15,5),(8,7),(13,1)]) (.split 30 (.split 35 (.conflict 20 5) (.split 14 (.split 6 (.conflict 6 8) (.split 8 (.pack .left [(2,6),(5,3),(0,8),(7,1),(4,9)]) (.pack .left [(0,10),(2,9),(4,9),(1,2)]))) (.pack .right [(30,1),(7,9),(13,8),(8,1)]))) (.pack .core [(7,1),(6,5)])))))

theorem branch311 : Branch [20, 24, 22, 25] [28, 23, 17, 27, 19, 12] :=
  sound part311 _ _ (by decide +kernel)

private def part312 : Cert := (.split 18 (.split 14 (.pack .core [(10,4),(14,4),(15,3),(6,8),(7,2)]) (.split 11 (.split 4 (.conflict 4 7) (.split 32 (.conflict 11 7) (.split 15 (.pack .left [(15,3),(9,2),(3,4),(18,4),(1,7),(0,5)]) (.pack .core [(18,4),(8,1),(6,5)])))) (.pack .core [(15,3),(18,4),(6,1)]))) (.pack .core [(8,7),(6,8),(7,2),(16,5)]))

theorem branch312 : Branch [24, 22, 25] [20, 28, 23, 17, 27, 19, 12] :=
  sound part312 _ _ (by decide +kernel)

end FourTermInterval.Mixed38
