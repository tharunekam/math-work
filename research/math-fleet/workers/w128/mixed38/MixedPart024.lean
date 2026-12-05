import MixedCheck

namespace FourTermInterval.Mixed38

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part313 : Cert := (.split 31 (.conflict 22 3) (.split 16 (.split 10 (.conflict 10 6) (.split 34 (.conflict 16 6) (.split 18 (.pack .core [(16,2),(14,4),(13,5),(6,5),(8,7)]) (.split 15 (.pack .core [(13,1),(15,5),(8,7),(6,5)]) (.pack .core [(20,1),(6,8),(7,2)]))))) (.split 18 (.split 14 (.pack .core [(10,4),(14,4),(13,5),(7,7),(6,8)]) (.pack .core [(18,4),(13,5),(10,5),(6,1)])) (.pack .core [(20,1),(8,7),(6,8),(7,2)]))))

theorem branch313 : Branch [28, 22, 25] [24, 17, 27, 19, 12] :=
  sound part313 _ _ (by decide +kernel)

private def part314 : Cert := (.split 20 (.pack .core [(10,5),(15,5),(20,1),(16,2),(8,7),(9,2)]) (.split 29 (.split 8 (.conflict 8 7) (.split 36 (.conflict 15 7) (.split 21 (.split 33 (.conflict 21 4) (.split 13 (.pack .core [(13,1),(9,2),(18,4),(7,8)]) (.pack .core [(10,4),(6,5),(7,8)]))) (.pack .core [(13,1),(18,4),(7,8)])))) (.pack .core [(13,1),(18,4),(7,8),(8,1)])))

theorem branch314 : Branch [15, 22, 25] [28, 24, 17, 27, 19, 12] :=
  sound part314 _ _ (by decide +kernel)

private def part315 : Cert := (.split 14 (.pack .core [(10,4),(14,4),(14,2),(6,8),(8,5)]) (.split 11 (.split 4 (.conflict 4 7) (.split 32 (.conflict 11 7) (.split 16 (.pack .left [(16,2),(6,5),(18,4),(8,5),(5,2),(0,1)]) (.pack .left [(18,4),(5,2),(2,9),(1,10),(8,5)])))) (.pack .core [(16,2),(18,4),(8,5)])))

theorem branch315 : Branch [18, 22, 25] [15, 28, 24, 17, 27, 19, 12] :=
  sound part315 _ _ (by decide +kernel)

private def part316 : Cert := (.split 30 (.split 20 (.split 35 (.conflict 20 5) (.split 14 (.pack .left [(6,8),(8,6),(20,1),(0,10),(2,9),(4,9),(1,2)]) (.split 23 (.pack .left [(20,1),(20,3),(9,7),(0,10),(4,9),(5,1)]) (.pack .core [(6,1),(11,5)])))) (.split 6 (.pack .core [(6,8),(6,1),(6,5)]) (.split 26 (.pack .core [(11,5),(7,1)]) (.pack .core [(9,7)])))) (.split 7 (.pack .core [(6,1),(20,1),(7,3)]) (.pack .core [(20,1),(8,1)])))

theorem branch316 : Branch [22, 25] [18, 15, 28, 24, 17, 27, 19, 12] :=
  sound part316 _ _ (by decide +kernel)

private def part317 : Cert := (.split 10 (.conflict 10 5) (.split 30 (.conflict 15 5) (.split 14 (.split 26 (.pack .core [(8,6),(23,1),(14,2),(7,7),(9,2)]) (.split 16 (.pack .core [(13,1),(14,2),(16,4),(6,5)]) (.pack .core [(9,2),(15,3),(7,8)]))) (.split 11 (.split 18 (.split 4 (.conflict 4 7) (.split 32 (.conflict 11 7) (.split 13 (.pack .left [(9,2),(15,3),(3,4),(8,5),(2,9),(1,5)]) (.pack .core [(15,3),(20,3),(6,1)])))) (.pack .core [(9,2),(23,1),(6,5)])) (.split 24 (.pack .core [(23,1),(15,3),(16,4)]) (.pack .core [(20,3),(6,1)]))))))

theorem branch317 : Branch [20, 15, 25] [22, 17, 27, 19, 12] :=
  sound part317 _ _ (by decide +kernel)

private def part318 : Cert := (.split 9 (.pack .left [(9,2),(3,4),(5,2),(7,1),(4,7),(7,8),(0,7),(1,5),(24,2)]) (.split 3 (.conflict 3 4) (.split 18 (.split 4 (.conflict 4 7) (.split 32 (.conflict 11 7) (.split 21 (.split 24 (.conflict 15 3) (.pack .left [(0,7),(6,5),(7,8),(5,8),(2,8)])) (.split 23 (.pack .core [(7,8),(23,1),(8,5),(6,4)]) (.pack .left [(5,1),(13,1),(2,8),(28,1)]))))) (.split 16 (.pack .core [(13,1),(6,5),(7,8),(24,2)]) (.pack .left [(7,8),(5,1),(4,3),(0,7),(24,2)])))))

theorem branch318 : Branch [11, 7, 15, 25] [20, 22, 17, 27, 19, 12] :=
  sound part318 _ _ (by decide +kernel)

private def part319 : Cert := (.split 16 (.split 34 (.conflict 7 9) (.split 13 (.pack .core [(13,1),(7,3),(7,8),(6,1),(15,3)]) (.split 23 (.pack .core [(7,8),(23,1),(9,7),(7,7)]) (.pack .core [(6,1),(15,3),(28,1)])))) (.split 31 (.pack .core [(7,8),(6,1),(28,1),(15,3)]) (.pack .core [(6,1),(23,1),(7,7)])))

theorem branch319 : Branch [7, 15, 25] [11, 20, 22, 17, 27, 19, 12] :=
  sound part319 _ _ (by decide +kernel)

private def part320 : Cert := (.split 11 (.split 9 (.conflict 9 2) (.split 18 (.pack .core [(13,1),(15,3),(8,5),(28,1)]) (.pack .core [(13,1),(23,1),(28,1)]))) (.split 14 (.pack .core [(13,1),(23,1),(6,4),(28,1)]) (.split 21 (.split 29 (.split 37 (.conflict 13 8) (.split 5 (.conflict 5 8) (.split 33 (.conflict 21 4) (.split 18 (.pack .left [(15,3),(3,5),(13,5),(16,5),(0,2)]) (.pack .left [(3,6),(23,1),(28,1),(0,2)]))))) (.pack .left [(15,3),(3,6),(0,5),(16,5),(2,2)])) (.pack .left [(23,1),(1,4),(3,5),(28,1),(0,2)]))))

theorem branch320 : Branch [13, 15, 25] [7, 20, 22, 17, 27, 19, 12] :=
  sound part320 _ _ (by decide +kernel)

private def part321 : Cert := (.split 24 (.pack .core [(23,1),(15,3),(8,1),(28,1)]) (.split 5 (.split 35 (.conflict 5 10) (.split 10 (.pack .core [(8,1),(6,4),(28,1)]) (.pack .core [(5,3),(28,1)]))) (.split 31 (.pack .core [(28,1),(16,5),(8,1)]) (.split 11 (.pack .left [(4,7),(11,5),(8,1),(0,1)]) (.pack .core [(6,4)])))))

theorem branch321 : Branch [15, 25] [13, 7, 20, 22, 17, 27, 19, 12] :=
  sound part321 _ _ (by decide +kernel)

end FourTermInterval.Mixed38
