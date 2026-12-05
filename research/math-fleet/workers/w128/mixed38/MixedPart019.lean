import MixedCheck

namespace FourTermInterval.Mixed38

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def part249 : Cert := (.split 24 (.split 14 (.conflict 14 5) (.pack .right [(19,5),(29,2),(10,7),(11,7),(16,4),(6,1)])) (.split 11 (.pack .right [(29,2),(25,3),(7,4),(11,7),(8,1),(11,3)]) (.pack .core [(16,1),(10,5),(6,1)])))

theorem branch249 : Branch [29, 31, 19, 25] [30, 21, 37, 27, 23, 22, 13, 12] :=
  sound part249 _ _ (by decide +kernel)

private def part250 : Cert := (.conflict 19 6)

theorem branch250 : Branch [37, 31, 19, 25] [29, 23, 22, 13, 12] :=
  sound part250 _ _ (by decide +kernel)

private def part251 : Cert := (.split 18 (.split 21 (.split 20 (.conflict 18 1) (.split 16 (.pack .left [(16,1),(6,5),(11,5),(4,7),(1,10),(15,3),(3,8),(8,1),(0,7)]) (.split 27 (.pack .left [(18,3),(4,7),(3,8),(1,10),(25,1),(15,2),(0,9),(2,3)]) (.split 15 (.pack .left [(15,2),(15,3),(7,4),(4,7),(1,10),(3,6),(2,3)]) (.pack .left [(1,10),(4,7),(2,3),(10,7),(7,7),(0,3)]))))) (.split 17 (.pack .core [(16,1),(17,1),(8,3),(7,4),(10,7),(25,1)]) (.pack .right [(11,7),(25,3),(7,4),(11,8),(8,1),(14,2),(18,6)]))) (.split 27 (.pack .right [(11,8),(24,1),(25,3),(7,4),(8,1),(30,1),(11,3),(6,5)]) (.pack .core [(7,4),(8,1),(11,3),(6,5),(24,2)])))

theorem branch251 : Branch [11, 31, 19, 25] [37, 29, 23, 22, 13, 12] :=
  sound part251 _ _ (by decide +kernel)

private def part252 : Cert := (.conflict 25 3)

theorem branch252 : Branch [34, 28, 31, 19, 25] [11, 37, 29, 23, 22, 13, 12] :=
  sound part252 _ _ (by decide +kernel)

private def part253 : Cert := (.split 27 (.conflict 25 1) (.split 21 (.pack .core [(16,5),(18,1),(15,2),(24,2),(7,7)]) (.pack .core [(24,2),(16,1),(10,5),(6,1)])))

theorem branch253 : Branch [26, 28, 31, 19, 25] [34, 11, 37, 29, 23, 22, 13, 12] :=
  sound part253 _ _ (by decide +kernel)

private def part254 : Cert := (.split 10 (.split 1 (.conflict 1 9) (.split 20 (.split 15 (.conflict 10 5) (.split 24 (.pack .left [(16,4),(10,7),(18,1),(9,5),(0,10),(4,2)]) (.split 18 (.pack .left [(17,1),(18,1),(14,2),(0,10),(7,1)]) (.pack .right [(20,5),(7,7),(9,8)])))) (.split 24 (.pack .right [(10,7),(24,4),(9,5),(15,3),(24,3)]) (.pack .core [(15,2),(6,4),(7,1)])))) (.split 20 (.pack .core [(17,1),(16,4),(15,5),(7,7)]) (.split 9 (.pack .core [(9,5),(6,1),(16,1)]) (.pack .core [(16,1),(7,7)]))))

theorem branch254 : Branch [28, 31, 19, 25] [26, 34, 11, 37, 29, 23, 22, 13, 12] :=
  sound part254 _ _ (by decide +kernel)

private def part255 : Cert := (.split 17 (.split 18 (.pack .core [(16,1),(17,1),(15,2),(10,7),(6,1)]) (.split 9 (.split 33 (.conflict 9 8) (.split 14 (.pack .left [(1,8),(9,5),(4,5),(14,1),(2,4),(3,2),(8,6)]) (.pack .core [(15,2),(10,7),(6,1)]))) (.pack .core [(15,2),(10,7),(8,6)]))) (.split 20 (.pack .core [(18,1),(10,5),(24,1),(6,1)]) (.split 24 (.pack .core [(24,1),(9,5),(15,3)]) (.pack .core [(16,5),(6,1)]))))

theorem branch255 : Branch [31, 19, 25] [28, 11, 37, 29, 23, 22, 13, 12] :=
  sound part255 _ _ (by decide +kernel)

private def part256 : Cert := (.split 18 (.split 17 (.pack .right [(11,7),(17,1),(16,1),(7,4),(9,8),(11,8),(17,4),(8,3),(18,6),(10,8)]) (.split 27 (.pack .left [(4,7),(3,8),(18,1),(24,1),(7,4),(0,9),(27,1),(2,3),(6,4)]) (.split 4 (.conflict 4 7) (.split 32 (.conflict 11 7) (.split 20 (.pack .core [(18,1),(14,2),(7,4),(8,1),(24,2)]) (.pack .core [(7,4),(8,1),(6,5),(14,5)])))))) (.split 27 (.pack .core [(24,1),(7,4),(8,1),(27,1),(11,3),(6,5)]) (.pack .core [(7,4),(8,1),(11,3),(6,5),(24,2)])))

theorem branch256 : Branch [11, 19, 25] [31, 23, 22, 13, 12] :=
  sound part256 _ _ (by decide +kernel)

private def part257 : Cert := (.split 14 (.split 9 (.conflict 9 5) (.split 29 (.conflict 14 5) (.pack .core [(24,1),(15,5),(6,4),(7,7)]))) (.split 27 (.pack .core [(24,1),(18,3),(27,1),(10,5),(6,1)]) (.pack .core [(16,1),(24,2),(10,5),(6,1)])))

theorem branch257 : Branch [24, 19, 25] [11, 31, 23, 22, 13, 12] :=
  sound part257 _ _ (by decide +kernel)

private def part258 : Cert := (.split 17 (.split 18 (.pack .core [(16,1),(17,1),(15,2),(25,1),(6,4)]) (.split 9 (.split 33 (.conflict 9 8) (.split 1 (.conflict 1 8) (.pack .core [(17,4),(10,5),(25,1),(6,1)]))) (.split 21 (.pack .core [(15,2),(17,4),(25,1)]) (.pack .core [(14,1),(25,1)])))) (.split 10 (.pack .core [(10,5),(7,1),(25,1),(6,4)]) (.pack .core [(18,1),(25,1),(6,1)])))

theorem branch258 : Branch [19, 25] [24, 11, 31, 23, 22, 13, 12] :=
  sound part258 _ _ (by decide +kernel)

private def part259 : Cert := (.conflict 23 2)

theorem branch259 : Branch [23, 29, 27, 25] [19, 12] :=
  sound part259 _ _ (by decide +kernel)

private def part260 : Cert := (.conflict 25 2)

theorem branch260 : Branch [31, 29, 27, 25] [23, 19, 12] :=
  sound part260 _ _ (by decide +kernel)

private def part261 : Cert := (.conflict 17 4)

theorem branch261 : Branch [17, 21, 29, 27, 25] [31, 23, 19, 12] :=
  sound part261 _ _ (by decide +kernel)

private def part262 : Cert := (.conflict 21 4)

theorem branch262 : Branch [33, 21, 29, 27, 25] [17, 31, 23, 19, 12] :=
  sound part262 _ _ (by decide +kernel)

private def part263 : Cert := (.split 28 (.conflict 25 1) (.split 24 (.conflict 24 1) (.split 13 (.split 20 (.pack .core [(6,7),(10,5),(11,5),(8,6),(18,4)]) (.split 37 (.conflict 13 8) (.split 5 (.conflict 5 8) (.split 9 (.pack .left [(9,6),(11,5),(0,9),(7,1),(6,8),(1,1)]) (.pack .right [(26,3),(11,5),(22,4),(6,4)]))))) (.pack .core [(9,6),(11,5),(8,6),(18,4)]))))

theorem branch263 : Branch [26, 21, 29, 27, 25] [33, 17, 31, 23, 19, 12] :=
  sound part263 _ _ (by decide +kernel)

private def part264 : Cert := (.split 13 (.split 37 (.conflict 13 8) (.split 15 (.pack .left [(9,6),(5,8),(13,1),(27,1),(15,3),(10,5),(8,7),(3,4),(0,2)]) (.split 5 (.conflict 5 8) (.split 20 (.pack .right [(13,7),(6,7),(21,3),(14,7),(16,2),(7,2)]) (.split 24 (.pack .core [(18,3),(21,3),(7,2),(10,6)]) (.pack .core [(27,1),(7,2),(6,4)])))))) (.split 15 (.pack .core [(9,6),(27,1),(15,3),(10,5),(8,7)]) (.pack .core [(27,1),(18,3),(6,5),(7,1)])))

theorem branch264 : Branch [21, 29, 27, 25] [26, 33, 17, 31, 23, 19, 12] :=
  sound part264 _ _ (by decide +kernel)

end FourTermInterval.Mixed38
