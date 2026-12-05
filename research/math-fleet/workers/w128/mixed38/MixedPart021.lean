import MixedCheck

namespace FourTermInterval.Mixed38

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part278 : Cert := (.split 9 (.conflict 9 6) (.split 24 (.pack .core [(15,3),(21,3),(13,4),(10,5),(22,3),(6,5)]) (.split 20 (.pack .core [(10,5),(15,5),(13,4),(14,2),(22,3)]) (.split 33 (.conflict 15 6) (.split 17 (.pack .right [(13,4),(17,5),(15,1),(7,10),(8,3),(25,3)]) (.split 14 (.pack .core [(13,1),(7,7),(6,4)]) (.pack .core [(22,3),(6,5)])))))))

theorem branch278 : Branch [15, 21, 27, 25] [23, 26, 29, 19, 12] :=
  sound part278 _ _ (by decide +kernel)

private def part279 : Cert := (.split 24 (.pack .core [(18,3),(21,3),(13,4),(22,3),(6,5),(7,1)]) (.split 13 (.split 17 (.conflict 13 4) (.split 20 (.pack .core [(6,7),(7,2),(14,2),(22,3)]) (.pack .core [(7,2),(22,3),(6,4)]))) (.split 14 (.pack .core [(7,7),(14,2),(8,3),(6,8)]) (.pack .core [(22,3),(6,5),(7,1)]))))

theorem branch279 : Branch [21, 27, 25] [15, 23, 26, 29, 19, 12] :=
  sound part279 _ _ (by decide +kernel)

private def part280 : Cert := (.split 15 (.conflict 15 5) (.split 35 (.conflict 20 5) (.split 13 (.split 6 (.conflict 6 7) (.split 34 (.conflict 13 7) (.split 18 (.pack .right [(14,2),(18,2),(27,3),(8,5),(11,7),(7,10)]) (.split 24 (.pack .core [(22,1),(16,4),(7,2),(10,7)]) (.pack .core [(7,2),(14,3),(22,3)]))))) (.split 24 (.split 33 (.conflict 24 3) (.split 18 (.pack .right [(18,2),(18,6),(14,2),(20,4),(10,7),(6,1)]) (.pack .core [(22,1),(16,4),(11,3),(6,1)]))) (.split 14 (.pack .core [(14,2),(11,3),(6,8),(7,1)]) (.pack .right [(27,3),(16,2),(28,2),(7,10),(8,1)]))))))

theorem branch280 : Branch [30, 20, 27, 25] [21, 26, 29, 19, 12] :=
  sound part280 _ _ (by decide +kernel)

private def part281 : Cert := (.split 13 (.split 6 (.conflict 6 7) (.split 34 (.conflict 13 7) (.split 18 (.pack .core [(14,2),(18,2),(8,5),(10,5),(7,2)]) (.pack .core [(10,5),(7,2),(14,3),(22,3)])))) (.split 10 (.pack .core [(10,5),(10,6),(6,4),(7,1),(10,7)]) (.split 18 (.split 22 (.pack .left [(16,2),(18,2),(22,3),(4,7),(0,9),(14,3),(1,7)]) (.pack .right [(14,2),(11,7),(9,9),(25,3),(7,10),(6,9)])) (.pack .core [(22,1),(11,3),(6,1)]))))

theorem branch281 : Branch [20, 27, 25] [30, 21, 26, 29, 19, 12] :=
  sound part281 _ _ (by decide +kernel)

private def part282 : Cert := (.split 33 (.conflict 9 8) (.split 1 (.conflict 1 8) (.split 18 (.split 11 (.split 13 (.pack .left [(7,2),(9,2),(5,4),(4,7),(0,9),(8,1),(13,5),(6,8)]) (.pack .right [(11,7),(9,9),(8,1),(15,1),(7,10),(22,1),(25,3)])) (.pack .right [(9,9),(15,1),(17,5),(7,10),(25,3),(6,4),(8,5)])) (.split 7 (.split 11 (.split 13 (.conflict 7 2) (.pack .left [(5,2),(3,4),(8,3),(10,7),(9,7),(0,2)])) (.split 37 (.conflict 7 10) (.split 8 (.pack .core [(6,1),(7,1),(14,1),(22,1)]) (.pack .left [(5,4),(3,7),(14,1),(22,3),(0,2)])))) (.split 22 (.pack .left [(22,1),(22,3),(5,4),(8,1),(14,1),(0,3)]) (.pack .core [(11,2),(10,7),(9,7)]))))))

theorem branch282 : Branch [17, 9, 27, 25] [20, 21, 26, 29, 19, 12] :=
  sound part282 _ _ (by decide +kernel)

private def part283 : Cert := (.split 18 (.split 36 (.conflict 9 9) (.split 11 (.split 7 (.pack .left [(4,7),(7,2),(0,9),(5,2),(6,1),(3,4),(22,3),(9,7)]) (.pack .right [(11,7),(8,1),(9,2),(24,3),(23,4),(16,6)])) (.split 0 (.conflict 0 9) (.split 23 (.pack .core [(22,1),(8,5),(9,7),(6,4)]) (.pack .core [(6,1),(22,3),(13,1)]))))) (.split 7 (.pack .core [(7,1),(7,2),(9,7),(22,3)]) (.pack .core [(8,1),(22,1),(13,1)])))

theorem branch283 : Branch [9, 27, 25] [17, 20, 21, 26, 29, 19, 12] :=
  sound part283 _ _ (by decide +kernel)

private def part284 : Cert := (.split 31 (.split 28 (.conflict 22 3) (.split 23 (.split 24 (.conflict 22 1) (.pack .core [(7,8),(6,8),(8,5)])) (.split 32 (.pack .core [(17,5),(11,7),(6,8)]) (.split 13 (.split 4 (.conflict 4 9) (.split 14 (.pack .left [(13,1),(10,4),(6,8),(5,3),(0,1)]) (.pack .core [(11,2),(7,3)]))) (.split 14 (.pack .left [(10,4),(6,8),(14,1),(5,3),(0,1)]) (.pack .core [(10,7)])))))) (.pack .core [(22,1),(10,6),(6,8),(11,2)]))

theorem branch284 : Branch [22, 27, 25] [9, 20, 21, 26, 29, 19, 12] :=
  sound part284 _ _ (by decide +kernel)

private def part285 : Cert := (.split 7 (.split 16 (.split 34 (.conflict 7 9) (.split 13 (.pack .right [(7,3),(13,1),(7,10),(24,3),(23,4),(11,7)]) (.split 17 (.pack .core [(15,1),(10,7),(8,3)]) (.pack .core [(7,8),(6,4)])))) (.split 17 (.split 37 (.conflict 7 10) (.split 11 (.pack .core [(11,2),(8,3),(10,7)]) (.pack .core [(10,7),(8,5)]))) (.pack .core [(7,8),(6,4)]))) (.split 18 (.pack .core [(15,1),(6,4),(8,5)]) (.pack .core [(13,1),(10,7)])))

theorem branch285 : Branch [27, 25] [22, 9, 20, 21, 26, 29, 19, 12] :=
  sound part285 _ _ (by decide +kernel)

private def part286 : Cert := (.conflict 13 4)

theorem branch286 : Branch [13, 21, 17, 25] [27, 19, 12] :=
  sound part286 _ _ (by decide +kernel)

private def part287 : Cert := (.conflict 17 4)

theorem branch287 : Branch [29, 21, 17, 25] [13, 27, 19, 12] :=
  sound part287 _ _ (by decide +kernel)

private def part288 : Cert := (.conflict 1 8)

theorem branch288 : Branch [1, 9, 21, 17, 25] [29, 13, 27, 19, 12] :=
  sound part288 _ _ (by decide +kernel)

private def part289 : Cert := (.conflict 9 8)

theorem branch289 : Branch [33, 9, 21, 17, 25] [1, 29, 13, 27, 19, 12] :=
  sound part289 _ _ (by decide +kernel)

end FourTermInterval.Mixed38
