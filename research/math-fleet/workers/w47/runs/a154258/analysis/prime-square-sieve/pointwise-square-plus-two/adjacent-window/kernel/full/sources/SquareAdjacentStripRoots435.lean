import AdjacentCertificate
import SquareAdjacentStripPrimesD02S126
import SquareAdjacentStripPrimesD03S198
import SquareAdjacentStripPrimesD04S129
import SquareAdjacentStripPrimesD05S047
import SquareAdjacentStripPrimesD06S012
import SquareAdjacentStripPrimesD07S002

namespace SunA154258.SquareCertificate
namespace AdjacentData

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private def known1781783 : List ℕ := [3174750659081, 3174821930641, 3174907457833, 3174921712559, 3174943094567, 3174992986021, 3175035750673, 3175071387949, 3175099897777, 3175142663281, 3175178301401]
private theorem primes1781783 : known1781783.Forall Nat.Prime :=
  ⟨p3174750659081, p3174821930641, p3174907457833, p3174921712559, p3174943094567, p3174992986021, p3175035750673, p3175071387949, p3175099897777, p3175142663281, p3175178301401⟩

private def rows1781783 : List Row :=
  [.witness 3174750659081 2 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 103,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 3174821930641 2 7, .composite 2, .composite 3, .composite 2, .composite 53,
   .composite 2, .composite 37, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3174907457833 11 4,
   .composite 2, .composite 3, .composite 2, .witness 3174921712559 4 2, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .witness 3174943094567 4 2,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 31, .composite 2, .witness 3174992986021 7 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 523, .composite 2,
   .witness 3175035750673 11 4, .composite 2, .composite 3, .composite 2, .composite 1013,
   .composite 2, .composite 89, .composite 2, .composite 3, .composite 2,
   .witness 3175071387949 7 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .witness 3175099897777 14 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 71,
   .composite 2, .composite 3, .composite 2, .composite 149, .composite 2,
   .witness 3175142663281 2 7, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 3175178301401 2 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 313, .composite 2]

private theorem checked1781783 : adjacentBlockCheck known1781783 1781783 rows1781783 = true := by decide +kernel
private theorem block1781783 (m : ℕ) (low : 1781783 ≤ m) (high : m < 1781911)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1781783 primes1781783 1781783 rows1781783 checked1781783 m low high prime

private def known1781911 : List ℕ := [3175242450073, 3175306599701, 3175456284317]
private theorem primes1781911 : known1781911.Forall Nat.Prime :=
  ⟨p3175242450073, p3175306599701, p3175456284317⟩

private def rows1781911 : List Row :=
  [.composite 31, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 853, .composite 2, .composite 3, .composite 2,
   .witness 3175242450073 2 7, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 499, .composite 2,
   .composite 3, .composite 2, .composite 487, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3175306599701 7 4, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 683, .composite 2, .composite 3, .composite 2,
   .composite 151, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 137, .composite 2,
   .composite 3, .composite 2, .composite 29, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 59, .composite 2, .composite 3, .composite 2,
   .witness 3175456284317 8 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 97, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 61, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 67, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 419, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 409, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .composite 53, .composite 2,
   .composite 3, .composite 2, .composite 1069, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 37, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 653, .composite 2]

private theorem checked1781911 : adjacentBlockCheck known1781911 1781911 rows1781911 = true := by decide +kernel
private theorem block1781911 (m : ℕ) (low : 1781911 ≤ m) (high : m < 1782039)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1781911 primes1781911 1781911 rows1781911 checked1781911 m low high prime

private def known1782039 : List ℕ := [3175677253823, 3175741407697, 3175777049021, 3175819818793, 3175891102589, 3175926744691, 3176019415243]
private theorem primes1782039 : known1782039.Forall Nat.Prime :=
  ⟨p3175677253823, p3175741407697, p3175777049021, p3175819818793, p3175891102589, p3175926744691, p3176019415243⟩

private def rows1782039 : List Row :=
  [.composite 3, .composite 2, .composite 109, .composite 2, .witness 3175677253823 4 5,
   .composite 2, .composite 3, .composite 2, .composite 89, .composite 2,
   .composite 43, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .witness 3175741407697 2 5, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 3175777049021 7 4, .composite 2, .composite 173,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .witness 3175819818793 11 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 691, .composite 2, .composite 571, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .composite 619, .composite 2, .witness 3175891102589 7 4,
   .composite 2, .composite 3, .composite 2, .composite 157, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3175926744691 10 5,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 139, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 67,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 3176019415243 10 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 73, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 1109,
   .composite 2, .composite 3, .composite 2]

private theorem checked1782039 : adjacentBlockCheck known1782039 1782039 rows1782039 = true := by decide +kernel
private theorem block1782039 (m : ℕ) (low : 1782039 ≤ m) (high : m < 1782167)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1782039 primes1782039 1782039 rows1782039 checked1782039 m low high prime

private def known1782167 : List ℕ := [3176119215793, 3176126344553, 3176140601759, 3176226146641, 3176233275577, 3176247533201, 3176276048509, 3176375853109, 3176382982061, 3176482788181, 3176489916913, 3176525562953, 3176554079509]
private theorem primes1782167 : known1782167.Forall Nat.Prime :=
  ⟨p3176119215793, p3176126344553, p3176140601759, p3176226146641, p3176233275577, p3176247533201, p3176276048509, p3176375853109, p3176382982061, p3176482788181, p3176489916913, p3176525562953, p3176554079509⟩

private def rows1782167 : List Row :=
  [.witness 3176119215793 11 4, .composite 2, .witness 3176126344553 2 4, .composite 2, .composite 3,
   .composite 2, .witness 3176140601759 4 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 127,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 3176226146641 2 7, .composite 2, .witness 3176233275577 2 5, .composite 2, .composite 3,
   .composite 2, .witness 3176247533201 2 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .witness 3176276048509 5 4,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 233, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 239, .composite 2, .composite 3, .composite 2,
   .composite 809, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 137, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3176375853109 5 4, .composite 2, .witness 3176382982061 7 4,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .composite 1049,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 83, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3176482788181 7 7, .composite 2, .witness 3176489916913 11 8,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3176525562953 2 4,
   .composite 2, .composite 31, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .witness 3176554079509 5 4, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2]

private theorem checked1782167 : adjacentBlockCheck known1782167 1782167 rows1782167 = true := by decide +kernel
private theorem block1782167 (m : ℕ) (low : 1782167 ≤ m) (high : m < 1782295)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1782167 primes1782167 1782167 rows1782167 checked1782167 m low high prime

private def known1782295 : List ℕ := [3176596854547, 3176696664019, 3176853511103, 3176867762207, 3176874899257, 3176996102557]
private theorem primes1782295 : known1782295.Forall Nat.Prime :=
  ⟨p3176596854547, p3176696664019, p3176853511103, p3176867762207, p3176874899257, p3176996102557⟩

private def rows1782295 : List Row :=
  [.composite 5, .composite 2, .composite 3, .composite 2, .composite 107,
   .composite 2, .witness 3176596854547 10 2, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 43, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 211, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 1249, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3176696664019 10 7,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 53, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 349, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 113,
   .composite 2, .composite 3, .composite 2, .composite 577, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 61,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 271, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .witness 3176853511103 4 5, .composite 2,
   .composite 3, .composite 2, .witness 3176867762207 4 11, .composite 2, .witness 3176874899257 14 4,
   .composite 2, .composite 3, .composite 2, .composite 281, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 139, .composite 2, .composite 3,
   .composite 2, .composite 37, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .witness 3176996102557 5 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 173,
   .composite 2, .composite 157, .composite 2]

private theorem checked1782295 : adjacentBlockCheck known1782295 1782295 rows1782295 = true := by decide +kernel
private theorem block1782295 (m : ℕ) (low : 1782295 ≤ m) (high : m < 1782423)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1782295 primes1782295 1782295 rows1782295 checked1782295 m low high prime

private def known1782423 : List ℕ := [3177167216501, 3177174346273, 3177281294953, 3177295554913, 3177302684993, 3177316944829, 3177338335057, 3177345465059, 3177402505727, 3177423896063]
private theorem primes1782423 : known1782423.Forall Nat.Prime :=
  ⟨p3177167216501, p3177174346273, p3177281294953, p3177295554913, p3177302684993, p3177316944829, p3177338335057, p3177345465059, p3177402505727, p3177423896063⟩

private def rows1782423 : List Row :=
  [.composite 3, .composite 2, .composite 5, .composite 2, .composite 29,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 379,
   .composite 2, .composite 223, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 59, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 743,
   .composite 2, .composite 3, .composite 2, .witness 3177167216501 7 4, .composite 2,
   .witness 3177174346273 11 4, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 43, .composite 2, .composite 61, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 317, .composite 2,
   .witness 3177281294953 11 4, .composite 2, .composite 3, .composite 2, .witness 3177295554913 11 4,
   .composite 2, .witness 3177302684993 2 4, .composite 2, .composite 3, .composite 2,
   .witness 3177316944829 7 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3177338335057 2 5, .composite 2, .witness 3177345465059 10 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .witness 3177402505727 4 2,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 3177423896063 4 5, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 677, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2]

private theorem checked1782423 : adjacentBlockCheck known1782423 1782423 rows1782423 = true := by decide +kernel
private theorem block1782423 (m : ℕ) (low : 1782423 ≤ m) (high : m < 1782551)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1782423 primes1782423 1782423 rows1782423 checked1782423 m low high prime

private def known1782551 : List ℕ := [3177488067547, 3177495197801, 3177516588437, 3177530848873, 3177580760917, 3177623542913, 3177687715997, 3177701977319, 3177730498717, 3177766151563, 3177830326387, 3177901632721]
private theorem primes1782551 : known1782551.Forall Nat.Prime :=
  ⟨p3177488067547, p3177495197801, p3177516588437, p3177530848873, p3177580760917, p3177623542913, p3177687715997, p3177701977319, p3177730498717, p3177766151563, p3177830326387, p3177901632721⟩

private def rows1782551 : List Row :=
  [.witness 3177488067547 10 2, .composite 2, .witness 3177495197801 2 4, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 3177516588437 8 5, .composite 2,
   .composite 3, .composite 2, .witness 3177530848873 11 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3177580760917 5 4, .composite 2, .composite 3, .composite 2,
   .composite 89, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 73, .composite 2, .witness 3177623542913 2 4, .composite 2,
   .composite 3, .composite 2, .composite 31, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3177687715997 7 8, .composite 2, .composite 3, .composite 2,
   .witness 3177701977319 4 2, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 283, .composite 2, .witness 3177730498717 5 8, .composite 2,
   .composite 3, .composite 2, .composite 37, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3177766151563 10 5, .composite 2,
   .composite 227, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 701, .composite 2, .composite 3,
   .composite 2, .witness 3177830326387 10 7, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 197, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 29, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3177901632721 2 7, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 547, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2]

private theorem checked1782551 : adjacentBlockCheck known1782551 1782551 rows1782551 = true := by decide +kernel
private theorem block1782551 (m : ℕ) (low : 1782551 ≤ m) (high : m < 1782679)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1782551 primes1782551 1782551 rows1782551 checked1782551 m low high prime

private def known1782679 : List ℕ := [3177944417033, 3177980070659, 3178051378657, 3178172601013, 3178265307359, 3178343749241, 3178365143197]
private theorem primes1782679 : known1782679.Forall Nat.Prime :=
  ⟨p3177944417033, p3177980070659, p3178051378657, p3178172601013, p3178265307359, p3178343749241, p3178365143197⟩

private def rows1782679 : List Row :=
  [.witness 3177944417033 2 4, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3177980070659 10 4, .composite 2, .composite 1129, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 239, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .witness 3178051378657 2 5, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 587, .composite 2, .composite 41, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 107, .composite 2,
   .composite 3, .composite 2, .composite 163, .composite 2, .composite 73,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3178172601013 7 10,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 307, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 47, .composite 2,
   .composite 3, .composite 2, .composite 53, .composite 2, .composite 97,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 3178265307359 4 2, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 31, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 389, .composite 2,
   .composite 3, .composite 2, .witness 3178343749241 2 8, .composite 2, .composite 79,
   .composite 2, .composite 3, .composite 2, .witness 3178365143197 5 4, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 5, .composite 2]

private theorem checked1782679 : adjacentBlockCheck known1782679 1782679 rows1782679 = true := by decide +kernel
private theorem block1782679 (m : ℕ) (low : 1782679 ≤ m) (high : m < 1782807)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1782679 primes1782679 1782679 rows1782679 checked1782679 m low high prime

private def known1782807 : List ℕ := [3178415061533, 3178436455393, 3178479243073, 3178514899919, 3178600476707, 3178671791677, 3178686054743, 3178735975799, 3178793028361, 3178835819017, 3178842950741]
private theorem primes1782807 : known1782807.Forall Nat.Prime :=
  ⟨p3178415061533, p3178436455393, p3178479243073, p3178514899919, p3178600476707, p3178671791677, p3178686054743, p3178735975799, p3178793028361, p3178835819017, p3178842950741⟩

private def rows1782807 : List Row :=
  [.composite 3, .composite 2, .composite 7, .composite 2, .witness 3178415061533 8 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3178436455393 11 4, .composite 2, .composite 3, .composite 2, .composite 491,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .witness 3178479243073 2 7, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3178514899919 4 2, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 251, .composite 2, .composite 3, .composite 2,
   .composite 151, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .witness 3178600476707 10 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 1291,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 263, .composite 2, .composite 3, .composite 2, .composite 71,
   .composite 2, .witness 3178671791677 5 4, .composite 2, .composite 3, .composite 2,
   .witness 3178686054743 4 5, .composite 2, .composite 797, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 1151, .composite 2, .witness 3178735975799 4 2,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .witness 3178793028361 11 8, .composite 2, .composite 37, .composite 2, .composite 3,
   .composite 2, .composite 83, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3178835819017 2 5, .composite 2, .witness 3178842950741 7 4,
   .composite 2, .composite 3, .composite 2]

private theorem checked1782807 : adjacentBlockCheck known1782807 1782807 rows1782807 = true := by decide +kernel
private theorem block1782807 (m : ℕ) (low : 1782807 ≤ m) (high : m < 1782935)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1782807 primes1782807 1782807 rows1782807 checked1782807 m low high prime

private def known1782935 : List ℕ := [3178899986659, 3178942795627, 3178949927519, 3178985586787, 3179078302007, 3179121094073, 3179220943361, 3179242339787, 3179270868581]
private theorem primes1782935 : known1782935.Forall Nat.Prime :=
  ⟨p3178899986659, p3178942795627, p3178949927519, p3178985586787, p3179078302007, p3179121094073, p3179220943361, p3179242339787, p3179270868581⟩

private def rows1782935 : List Row :=
  [.composite 5, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .witness 3178899986659 22 8, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 101, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3178942795627 10 2,
   .composite 2, .witness 3178949927519 4 2, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 41, .composite 2, .composite 3,
   .composite 2, .witness 3178985586787 10 2, .composite 2, .composite 53, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3179078302007 4 2, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 353, .composite 2,
   .composite 3, .composite 2, .composite 29, .composite 2, .witness 3179121094073 2 4,
   .composite 2, .composite 3, .composite 2, .composite 463, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 563, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 31, .composite 2, .composite 3,
   .composite 2, .composite 181, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 3179220943361 2 4, .composite 2, .composite 47,
   .composite 2, .composite 3, .composite 2, .witness 3179242339787 10 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 41,
   .composite 2, .witness 3179270868581 7 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 163, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2]

private theorem checked1782935 : adjacentBlockCheck known1782935 1782935 rows1782935 = true := by decide +kernel
private theorem block1782935 (m : ℕ) (low : 1782935 ≤ m) (high : m < 1783063)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1782935 primes1782935 1782935 rows1782935 checked1782935 m low high prime

private def known1783063 : List ℕ := [3179335058759, 3179349323303, 3179399249347, 3179442043781, 3179549030597, 3179584693099, 3179670284473, 3179763009277]
private theorem primes1783063 : known1783063.Forall Nat.Prime :=
  ⟨p3179335058759, p3179349323303, p3179399249347, p3179442043781, p3179549030597, p3179584693099, p3179670284473, p3179763009277⟩

private def rows1783063 : List Row :=
  [.composite 953, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .witness 3179335058759 4 2, .composite 2, .composite 3, .composite 2,
   .witness 3179349323303 4 5, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 43, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3179399249347 10 7,
   .composite 2, .composite 3, .composite 2, .composite 61, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 331,
   .composite 2, .witness 3179442043781 7 4, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 79, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .composite 193,
   .composite 2, .witness 3179549030597 8 5, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3179584693099 10 7, .composite 2, .composite 37, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 31, .composite 2,
   .composite 359, .composite 2, .composite 3, .composite 2, .composite 59,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 3179670284473 11 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 283, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 3179763009277 5 8, .composite 2]

private theorem checked1783063 : adjacentBlockCheck known1783063 1783063 rows1783063 = true := by decide +kernel
private theorem block1783063 (m : ℕ) (low : 1783063 ≤ m) (high : m < 1783191)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1783063 primes1783063 1783063 rows1783063 checked1783063 m low high prime

private def known1783191 : List ℕ := [3179777275027, 3179841470513, 3179870001907, 3179934198149, 3179948464057, 3180019794059, 3180062592503, 3180076858703]
private theorem primes1783191 : known1783191.Forall Nat.Prime :=
  ⟨p3179777275027, p3179841470513, p3179870001907, p3179934198149, p3179948464057, p3180019794059, p3180062592503, p3180076858703⟩

private def rows1783191 : List Row :=
  [.composite 3, .composite 2, .witness 3179777275027 10 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .witness 3179841470513 2 4, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 613, .composite 2, .witness 3179870001907 10 2, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 139, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3179934198149 7 4, .composite 2, .composite 3, .composite 2,
   .witness 3179948464057 2 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 401, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 43, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .witness 3180019794059 10 4, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 79, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 3180062592503 4 5, .composite 2, .composite 3,
   .composite 2, .witness 3180076858703 4 5, .composite 2, .composite 1229, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 37, .composite 2,
   .composite 53, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 29, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 131, .composite 2, .composite 3,
   .composite 2, .composite 71, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked1783191 : adjacentBlockCheck known1783191 1783191 rows1783191 = true := by decide +kernel
private theorem block1783191 (m : ℕ) (low : 1783191 ≤ m) (high : m < 1783319)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1783191 primes1783191 1783191 rows1783191 checked1783191 m low high prime

private def known1783319 : List ℕ := [3180226655591, 3180276588793, 3180376456277, 3180419256601, 3180469190783, 3180483458701, 3180547661279, 3180597596927, 3180611864327, 3180618998021]
private theorem primes1783319 : known1783319.Forall Nat.Prime :=
  ⟨p3180226655591, p3180276588793, p3180376456277, p3180419256601, p3180469190783, p3180483458701, p3180547661279, p3180597596927, p3180611864327, p3180618998021⟩

private def rows1783319 : List Row :=
  [.witness 3180226655591 4 7, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .witness 3180276588793 11 4,
   .composite 2, .composite 3, .composite 2, .composite 31, .composite 2,
   .composite 43, .composite 2, .composite 3, .composite 2, .composite 653,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 109, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 101, .composite 2,
   .composite 3, .composite 2, .witness 3180376456277 8 5, .composite 2, .composite 37,
   .composite 2, .composite 3, .composite 2, .composite 191, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3180419256601 11 8,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 149, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3180469190783 16 2, .composite 2,
   .composite 3, .composite 2, .witness 3180483458701 7 7, .composite 2, .composite 59,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 31, .composite 2, .composite 3, .composite 2, .composite 263,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3180547661279 4 2, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 857, .composite 2,
   .composite 3, .composite 2, .composite 83, .composite 2, .witness 3180597596927 4 2,
   .composite 2, .composite 3, .composite 2, .witness 3180611864327 4 2, .composite 2,
   .witness 3180618998021 7 4, .composite 2, .composite 3, .composite 2, .composite 1171,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2]

private theorem checked1783319 : adjacentBlockCheck known1783319 1783319 rows1783319 = true := by decide +kernel
private theorem block1783319 (m : ℕ) (low : 1783319 ≤ m) (high : m < 1783447)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1783319 primes1783319 1783319 rows1783319 checked1783319 m low high prime

private def known1783447 : List ℕ := [3180683201357, 3180761673953, 3180790209517, 3180847280861, 3180868682989, 3180875816957, 3180932889119, 3180940023353, 3180982827907, 3181025632847, 3181061303731, 3181125512039]
private theorem primes1783447 : known1783447.Forall Nat.Prime :=
  ⟨p3180683201357, p3180761673953, p3180790209517, p3180847280861, p3180868682989, p3180875816957, p3180932889119, p3180940023353, p3180982827907, p3181025632847, p3181061303731, p3181125512039⟩

private def rows1783447 : List Row :=
  [.witness 3180683201357 7 8, .composite 2, .composite 3, .composite 2, .composite 271,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 41, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3180761673953 2 4, .composite 2, .composite 29,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3180790209517 5 4, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .witness 3180847280861 8 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3180868682989 5 4, .composite 2, .witness 3180875816957 8 5,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 193, .composite 2, .composite 3, .composite 2,
   .witness 3180932889119 4 7, .composite 2, .witness 3180940023353 2 4, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .witness 3180982827907 10 2,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 41,
   .composite 2, .witness 3181025632847 4 2, .composite 2, .composite 3, .composite 2,
   .composite 1051, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .witness 3181061303731 10 5, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 101, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 109, .composite 2, .composite 3, .composite 2, .witness 3181125512039 4 2,
   .composite 2, .composite 11, .composite 2]

private theorem checked1783447 : adjacentBlockCheck known1783447 1783447 rows1783447 = true := by decide +kernel
private theorem block1783447 (m : ℕ) (low : 1783447 ≤ m) (high : m < 1783575)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1783447 primes1783447 1783447 rows1783447 checked1783447 m low high prime

private def known1783575 : List ℕ := [3181146914851, 3181232527199, 3181296737083, 3181382351269, 3181467966827, 3181475101393, 3181560718081, 3181582122161]
private theorem primes1783575 : known1783575.Forall Nat.Prime :=
  ⟨p3181146914851, p3181232527199, p3181296737083, p3181382351269, p3181467966827, p3181475101393, p3181560718081, p3181582122161⟩

private def rows1783575 : List Row :=
  [.composite 3, .composite 2, .witness 3181146914851 10 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 79, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 71, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 43, .composite 2, .composite 3,
   .composite 2, .witness 3181232527199 4 2, .composite 2, .composite 47, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 53,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3181296737083 10 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 383, .composite 2, .composite 997, .composite 2,
   .composite 3, .composite 2, .composite 199, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .witness 3181382351269 7 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 103, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 3181467966827 10 4, .composite 2, .witness 3181475101393 2 7,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 149,
   .composite 2, .composite 229, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 1021, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 3181560718081 2 7, .composite 2,
   .composite 3, .composite 2, .composite 47, .composite 2, .witness 3181582122161 2 8,
   .composite 2, .composite 3, .composite 2]

private theorem checked1783575 : adjacentBlockCheck known1783575 1783575 rows1783575 = true := by decide +kernel
private theorem block1783575 (m : ℕ) (low : 1783575 ≤ m) (high : m < 1783703)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1783575 primes1783575 1783575 rows1783575 checked1783575 m low high prime

private def known1783703 : List ℕ := [3181624931509, 3181667740717, 3181689142363, 3181767629993, 3181874655937, 3181881790561, 3181938872393, 3181946007599, 3181988815933, 3182045900797]
private theorem primes1783703 : known1783703.Forall Nat.Prime :=
  ⟨p3181624931509, p3181667740717, p3181689142363, p3181767629993, p3181874655937, p3181881790561, p3181938872393, p3181946007599, p3181988815933, p3182045900797⟩

private def rows1783703 : List Row :=
  [.composite 29, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 31, .composite 2, .witness 3181624931509 5 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 397, .composite 2,
   .witness 3181667740717 5 4, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .witness 3181689142363 10 10, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 67, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 3181767629993 2 4, .composite 2,
   .composite 83, .composite 2, .composite 3, .composite 2, .composite 887,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 151, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .witness 3181874655937 2 5, .composite 2,
   .witness 3181881790561 11 8, .composite 2, .composite 3, .composite 2, .composite 41,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3181938872393 2 4, .composite 2, .witness 3181946007599 4 2, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 37,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .witness 3181988815933 7 10, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 29, .composite 2, .composite 3, .composite 2,
   .composite 61, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3182045900797 5 8, .composite 2]

private theorem checked1783703 : adjacentBlockCheck known1783703 1783703 rows1783703 = true := by decide +kernel
private theorem block1783703 (m : ℕ) (low : 1783703 ≤ m) (high : m < 1783831)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1783703 primes1783703 1783703 rows1783703 checked1783703 m low high prime

private def known1783831 : List ℕ := [3182088713101, 3182095845613, 3182181473663, 3182224286587, 3182238556703, 3182259964277, 3182288506601, 3182324184553, 3182374134229, 3182416948267, 3182431219729]
private theorem primes1783831 : known1783831.Forall Nat.Prime :=
  ⟨p3182088713101, p3182095845613, p3182181473663, p3182224286587, p3182238556703, p3182259964277, p3182288506601, p3182324184553, p3182374134229, p3182416948267, p3182431219729⟩

private def rows1783831 : List Row :=
  [.composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .witness 3182088713101 7 7, .composite 2, .witness 3182095845613 7 10, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 1117, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3182181473663 4 5, .composite 2, .composite 3, .composite 2,
   .composite 359, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .witness 3182224286587 10 2, .composite 2,
   .composite 3, .composite 2, .witness 3182238556703 16 2, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3182259964277 8 5, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3182288506601 2 4, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .witness 3182324184553 11 4, .composite 2, .composite 431, .composite 2,
   .composite 3, .composite 2, .composite 659, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 83, .composite 2,
   .witness 3182374134229 5 4, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 53, .composite 2, .composite 3, .composite 2,
   .composite 113, .composite 2, .witness 3182416948267 10 7, .composite 2, .composite 3,
   .composite 2, .witness 3182431219729 13 4, .composite 2, .composite 463, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2]

private theorem checked1783831 : adjacentBlockCheck known1783831 1783831 rows1783831 = true := by decide +kernel
private theorem block1783831 (m : ℕ) (low : 1783831 ≤ m) (high : m < 1783959)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1783831 primes1783831 1783831 rows1783831 checked1783831 m low high prime

private def known1783959 : List ℕ := [3182588208299, 3182730928253, 3182738064521, 3182845106807]
private theorem primes1783959 : known1783959.Forall Nat.Prime :=
  ⟨p3182588208299, p3182730928253, p3182738064521, p3182845106807⟩

private def rows1783959 : List Row :=
  [.composite 3, .composite 2, .composite 443, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 607,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 47, .composite 2, .witness 3182588208299 10 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 367, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 29,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 67, .composite 2, .composite 107, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 71, .composite 2,
   .composite 3, .composite 2, .witness 3182730928253 8 7, .composite 2, .witness 3182738064521 2 4,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 41,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 661, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 73, .composite 2,
   .composite 3, .composite 2, .composite 29, .composite 2, .witness 3182845106807 4 2,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 373, .composite 2, .composite 3, .composite 2, .composite 103,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 557, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 293, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2]

private theorem checked1783959 : adjacentBlockCheck known1783959 1783959 rows1783959 = true := by decide +kernel
private theorem block1783959 (m : ℕ) (low : 1783959 ≤ m) (high : m < 1784087)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1783959 primes1783959 1783959 rows1783959 checked1783959 m low high prime

private def known1784087 : List ℕ := [3183144834767, 3183266157233, 3183273293867, 3183337522877, 3183380345207, 3183416028929]
private theorem primes1784087 : known1784087.Forall Nat.Prime :=
  ⟨p3183144834767, p3183266157233, p3183273293867, p3183337522877, p3183380345207, p3183416028929⟩

private def rows1784087 : List Row :=
  [.composite 23, .composite 2, .composite 131, .composite 2, .composite 3,
   .composite 2, .composite 179, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 43, .composite 2, .composite 3, .composite 2,
   .composite 181, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 787, .composite 2, .composite 191,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3183144834767 4 2, .composite 2, .composite 3, .composite 2, .composite 503,
   .composite 2, .composite 31, .composite 2, .composite 3, .composite 2,
   .composite 563, .composite 2, .composite 173, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 1069,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3183266157233 2 4,
   .composite 2, .witness 3183273293867 10 4, .composite 2, .composite 3, .composite 2,
   .composite 37, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 89, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .witness 3183337522877 17 4,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 41, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .witness 3183380345207 4 2, .composite 2, .composite 3, .composite 2,
   .composite 311, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 3183416028929 2 8, .composite 2]

private theorem checked1784087 : adjacentBlockCheck known1784087 1784087 rows1784087 = true := by decide +kernel
private theorem block1784087 (m : ℕ) (low : 1784087 ≤ m) (high : m < 1784215)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1784087 primes1784087 1784087 rows1784087 checked1784087 m low high prime

private def known1784215 : List ℕ := [3183465987521, 3183480261349, 3183508808941, 3183523083029, 3183573041039, 3183630138503, 3183658686959, 3183680098367, 3183694372637, 3183715783223, 3183822842927, 3183844254793]
private theorem primes1784215 : known1784215.Forall Nat.Prime :=
  ⟨p3183465987521, p3183480261349, p3183508808941, p3183523083029, p3183573041039, p3183630138503, p3183658686959, p3183680098367, p3183694372637, p3183715783223, p3183822842927, p3183844254793⟩

private def rows1784215 : List Row :=
  [.composite 5, .composite 2, .composite 3, .composite 2, .composite 59,
   .composite 2, .composite 109, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3183465987521 2 4, .composite 2, .composite 3,
   .composite 2, .witness 3183480261349 5 4, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 3183508808941 7 7,
   .composite 2, .composite 3, .composite 2, .witness 3183523083029 7 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 757,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3183573041039 16 5, .composite 2, .composite 3,
   .composite 2, .composite 47, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 31, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .witness 3183630138503 4 5, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 3183658686959 4 2, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3183680098367 4 2, .composite 2, .composite 3,
   .composite 2, .witness 3183694372637 8 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 3183715783223 16 2, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 61, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 1213, .composite 2,
   .composite 3, .composite 2, .witness 3183822842927 4 2, .composite 2, .composite 31,
   .composite 2, .composite 3, .composite 2, .witness 3183844254793 11 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 73,
   .composite 2, .composite 13, .composite 2]

private theorem checked1784215 : adjacentBlockCheck known1784215 1784215 rows1784215 = true := by decide +kernel
private theorem block1784215 (m : ℕ) (low : 1784215 ≤ m) (high : m < 1784343)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1784215 primes1784215 1784215 rows1784215 checked1784215 m low high prime

private def known1784343 : List ℕ := [3183915628169, 3184044103301, 3184086928579, 3184186855979, 3184229682097, 3184293922661]
private theorem primes1784343 : known1784343.Forall Nat.Prime :=
  ⟨p3183915628169, p3184044103301, p3184086928579, p3184186855979, p3184229682097, p3184293922661⟩

private def rows1784343 : List Row :=
  [.composite 3, .composite 2, .composite 5, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 53, .composite 2,
   .witness 3183915628169 2 8, .composite 2, .composite 3, .composite 2, .composite 1223,
   .composite 2, .composite 251, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 601, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 1109, .composite 2,
   .composite 113, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .witness 3184044103301 7 4, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .witness 3184086928579 10 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 467,
   .composite 2, .composite 3, .composite 2, .composite 67, .composite 2,
   .composite 313, .composite 2, .composite 3, .composite 2, .composite 83,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3184186855979 10 4, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 349,
   .composite 2, .composite 3, .composite 2, .witness 3184229682097 14 4, .composite 2,
   .composite 41, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 47, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3184293922661 7 4, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 409,
   .composite 2, .composite 3, .composite 2]

private theorem checked1784343 : adjacentBlockCheck known1784343 1784343 rows1784343 = true := by decide +kernel
private theorem block1784343 (m : ℕ) (low : 1784343 ≤ m) (high : m < 1784471)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1784343 primes1784343 1784343 rows1784343 checked1784343 m low high prime

private def known1784471 : List ℕ := [3184536613549, 3184558027919, 3184622271157, 3184643686247, 3184657962643, 3184679377267, 3184722207001, 3184729345517]
private theorem primes1784471 : known1784471.Forall Nat.Prime :=
  ⟨p3184536613549, p3184558027919, p3184622271157, p3184643686247, p3184657962643, p3184679377267, p3184722207001, p3184729345517⟩

private def rows1784471 : List Row :=
  [.composite 13, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 127, .composite 2, .composite 181, .composite 2,
   .composite 3, .composite 2, .composite 797, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 1181, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 97, .composite 2,
   .composite 3, .composite 2, .composite 191, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 419, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3184536613549 7 7, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 3184558027919 4 7, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 89, .composite 2,
   .composite 3, .composite 2, .composite 43, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .witness 3184622271157 5 8, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3184643686247 4 2, .composite 2, .composite 3, .composite 2,
   .witness 3184657962643 10 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .witness 3184679377267 10 7, .composite 2, .composite 101, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3184722207001 13 4, .composite 2,
   .witness 3184729345517 8 5, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 307, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 229, .composite 2]

private theorem checked1784471 : adjacentBlockCheck known1784471 1784471 rows1784471 = true := by decide +kernel
private theorem block1784471 (m : ℕ) (low : 1784471 ≤ m) (high : m < 1784599)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1784471 primes1784471 1784471 rows1784471 checked1784471 m low high prime

private def known1784599 : List ℕ := [3184793590723, 3184807867513, 3184836421309, 3184857836593, 3184914944681, 3184943498879, 3184964914589, 3185007746279, 3185093410481, 3185129103263, 3185179075823, 3185221908937, 3185236186709]
private theorem primes1784599 : known1784599.Forall Nat.Prime :=
  ⟨p3184793590723, p3184807867513, p3184836421309, p3184857836593, p3184914944681, p3184943498879, p3184964914589, p3185007746279, p3185093410481, p3185129103263, p3185179075823, p3185221908937, p3185236186709⟩

private def rows1784599 : List Row :=
  [.witness 3184793590723 10 5, .composite 2, .composite 3, .composite 2, .witness 3184807867513 11 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .witness 3184836421309 5 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3184857836593 11 4, .composite 2,
   .composite 3, .composite 2, .composite 37, .composite 2, .composite 197,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3184914944681 2 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .witness 3184943498879 4 2, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3184964914589 7 4, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 3185007746279 4 2, .composite 2, .composite 3, .composite 2, .composite 293,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 53, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 103, .composite 2, .witness 3185093410481 2 4,
   .composite 2, .composite 3, .composite 2, .composite 163, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .witness 3185129103263 16 2,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 31, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3185179075823 4 5, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .witness 3185221908937 2 5, .composite 2, .composite 3, .composite 2, .witness 3185236186709 7 4,
   .composite 2, .composite 5, .composite 2]

private theorem checked1784599 : adjacentBlockCheck known1784599 1784599 rows1784599 = true := by decide +kernel
private theorem block1784599 (m : ℕ) (low : 1784599 ≤ m) (high : m < 1784727)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1784599 primes1784599 1784599 rows1784599 checked1784599 m low high prime

private def known1784727 : List ℕ := [3185286158641, 3185307576041, 3185343270913, 3185393244227, 3185414660543, 3185471774027, 3185536027241, 3185628837877]
private theorem primes1784727 : known1784727.Forall Nat.Prime :=
  ⟨p3185286158641, p3185307576041, p3185343270913, p3185393244227, p3185414660543, p3185471774027, p3185536027241, p3185628837877⟩

private def rows1784727 : List Row :=
  [.composite 3, .composite 2, .composite 167, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3185286158641 11 8, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 3185307576041 2 4, .composite 2, .composite 3, .composite 2,
   .composite 29, .composite 2, .composite 83, .composite 2, .composite 3,
   .composite 2, .witness 3185343270913 11 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 541, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3185393244227 10 4, .composite 2, .composite 3, .composite 2, .composite 41,
   .composite 2, .witness 3185414660543 16 2, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3185471774027 10 8, .composite 2, .composite 991,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 43,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .witness 3185536027241 2 4, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 1097, .composite 2, .composite 1249,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 199,
   .composite 2, .witness 3185628837877 5 4, .composite 2, .composite 3, .composite 2,
   .composite 829, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 37, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 401,
   .composite 2, .composite 3, .composite 2]

private theorem checked1784727 : adjacentBlockCheck known1784727 1784727 rows1784727 = true := by decide +kernel
private theorem block1784727 (m : ℕ) (low : 1784727 ≤ m) (high : m < 1784855)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1784727 primes1784727 1784727 rows1784727 checked1784727 m low high prime

private def known1784855 : List ℕ := [3185771626127, 3185835881873, 3185878719407, 3185907277909, 3185971534873, 3186014373461, 3186071491177, 3186092911367, 3186142890517]
private theorem primes1784855 : known1784855.Forall Nat.Prime :=
  ⟨p3185771626127, p3185835881873, p3185878719407, p3185907277909, p3185971534873, p3186014373461, p3186071491177, p3186092911367, p3186142890517⟩

private def rows1784855 : List Row :=
  [.composite 5, .composite 2, .composite 773, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 29, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .witness 3185771626127 4 2, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .witness 3185835881873 2 4, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 97, .composite 2, .composite 139,
   .composite 2, .composite 3, .composite 2, .witness 3185878719407 4 2, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 3185907277909 5 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 59, .composite 2, .witness 3185971534873 2 7,
   .composite 2, .composite 3, .composite 2, .composite 157, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .witness 3186014373461 7 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 67, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 569, .composite 2,
   .composite 3, .composite 2, .witness 3186071491177 13 8, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .witness 3186092911367 4 2, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 953,
   .composite 2, .composite 151, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3186142890517 5 4, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2]

private theorem checked1784855 : adjacentBlockCheck known1784855 1784855 rows1784855 = true := by decide +kernel
private theorem block1784855 (m : ℕ) (low : 1784855 ≤ m) (high : m < 1784983)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1784855 primes1784855 1784855 rows1784855 checked1784855 m low high prime

private def known1784983 : List ℕ := [3186185730113, 3186228569947, 3186292830353, 3186307110451, 3186328530653, 3186371371459, 3186478474997, 3186507035713, 3186571298423, 3186585580147, 3186592720607, 3186614141437]
private theorem primes1784983 : known1784983.Forall Nat.Prime :=
  ⟨p3186185730113, p3186228569947, p3186292830353, p3186307110451, p3186328530653, p3186371371459, p3186478474997, p3186507035713, p3186571298423, p3186585580147, p3186592720607, p3186614141437⟩

private def rows1784983 : List Row :=
  [.composite 17, .composite 2, .composite 3, .composite 2, .composite 53,
   .composite 2, .witness 3186185730113 2 4, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 523, .composite 2, .witness 3186228569947 10 2, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 31, .composite 2,
   .composite 47, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .witness 3186292830353 2 4, .composite 2, .composite 3, .composite 2,
   .witness 3186307110451 10 5, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3186328530653 8 7, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 29,
   .composite 2, .composite 3, .composite 2, .witness 3186371371459 10 7, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 43, .composite 2, .composite 113, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 587,
   .composite 2, .composite 3, .composite 2, .witness 3186478474997 8 5, .composite 2,
   .composite 31, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 3186507035713 11 8, .composite 2, .composite 3, .composite 2,
   .composite 331, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 337, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3186571298423 16 2,
   .composite 2, .composite 3, .composite 2, .witness 3186585580147 10 2, .composite 2,
   .witness 3186592720607 4 2, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .witness 3186614141437 5 8, .composite 2]

private theorem checked1784983 : adjacentBlockCheck known1784983 1784983 rows1784983 = true := by decide +kernel
private theorem block1784983 (m : ℕ) (low : 1784983 ≤ m) (high : m < 1785111)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1784983 primes1784983 1784983 rows1784983 checked1784983 m low high prime

private def known1785111 : List ℕ := [3186735530437, 3186756952157, 3186764092747, 3186971173501, 3187035441089]
private theorem primes1785111 : known1785111.Forall Nat.Prime :=
  ⟨p3186735530437, p3186756952157, p3186764092747, p3186971173501, p3187035441089⟩

private def rows1785111 : List Row :=
  [.composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 751, .composite 2, .composite 3, .composite 2,
   .composite 857, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 131, .composite 2, .composite 37, .composite 2,
   .composite 3, .composite 2, .witness 3186735530437 5 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3186756952157 8 5, .composite 2,
   .witness 3186764092747 10 2, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 59, .composite 2, .composite 3,
   .composite 2, .composite 179, .composite 2, .composite 149, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 41, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .composite 281, .composite 2, .composite 3,
   .composite 2, .composite 31, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3186971173501 7 7, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .witness 3187035441089 2 8, .composite 2, .composite 199, .composite 2,
   .composite 3, .composite 2, .composite 479, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked1785111 : adjacentBlockCheck known1785111 1785111 rows1785111 = true := by decide +kernel
private theorem block1785111 (m : ℕ) (low : 1785111 ≤ m) (high : m < 1785239)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1785111 primes1785111 1785111 rows1785111 checked1785111 m low high prime

private def known1785239 : List ℕ := [3187085428073, 3187128273997, 3187142556047, 3187271095837, 3187342507949, 3187363931737, 3187406779553, 3187428203473, 3187463910221]
private theorem primes1785239 : known1785239.Forall Nat.Prime :=
  ⟨p3187085428073, p3187128273997, p3187142556047, p3187271095837, p3187342507949, p3187363931737, p3187406779553, p3187428203473, p3187463910221⟩

private def rows1785239 : List Row :=
  [.composite 127, .composite 2, .witness 3187085428073 2 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 83, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .witness 3187128273997 5 4,
   .composite 2, .composite 3, .composite 2, .witness 3187142556047 4 2, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 41,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 29, .composite 2, .composite 211, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 59, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .witness 3187271095837 5 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 103, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 359, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .witness 3187342507949 7 4,
   .composite 2, .composite 3, .composite 2, .composite 43, .composite 2,
   .witness 3187363931737 2 5, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 3187406779553 2 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3187428203473 11 4, .composite 2,
   .composite 3, .composite 2, .composite 467, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 3187463910221 8 7, .composite 2,
   .composite 67, .composite 2, .composite 3, .composite 2, .composite 269,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 419, .composite 2, .composite 37, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2]

private theorem checked1785239 : adjacentBlockCheck known1785239 1785239 rows1785239 = true := by decide +kernel
private theorem block1785239 (m : ℕ) (low : 1785239 ≤ m) (high : m < 1785367)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1785239 primes1785239 1785239 rows1785239 checked1785239 m low high prime

private def known1785367 : List ℕ := [3187535324663, 3187656730799, 3187721005537, 3187763855539, 3187792422713, 3187856698321, 3187913832913, 3187942401359, 3187978111061]
private theorem primes1785367 : known1785367.Forall Nat.Prime :=
  ⟨p3187535324663, p3187656730799, p3187721005537, p3187763855539, p3187792422713, p3187856698321, p3187913832913, p3187942401359, p3187978111061⟩

private def rows1785367 : List Row :=
  [.witness 3187535324663 4 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 257, .composite 2, .composite 3,
   .composite 2, .composite 31, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 47, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 167, .composite 2, .composite 3, .composite 2, .witness 3187656730799 4 2,
   .composite 2, .composite 43, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 61, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3187721005537 2 5, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3187763855539 10 7,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 71, .composite 2, .witness 3187792422713 2 4, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 311,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3187856698321 11 8, .composite 2, .composite 3, .composite 2, .composite 421,
   .composite 2, .composite 809, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 3187913832913 14 8, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 79, .composite 2, .witness 3187942401359 4 2,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .witness 3187978111061 7 4,
   .composite 2, .composite 17, .composite 2]

private theorem checked1785367 : adjacentBlockCheck known1785367 1785367 rows1785367 = true := by decide +kernel
private theorem block1785367 (m : ℕ) (low : 1785367 ≤ m) (high : m < 1785495)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1785367 primes1785367 1785367 rows1785367 checked1785367 m low high prime

private def known1785495 : List ℕ := [3188020963007, 3188156662673, 3188213800069, 3188320934543, 3188342361469, 3188363788789, 3188413785707]
private theorem primes1785495 : known1785495.Forall Nat.Prime :=
  ⟨p3188020963007, p3188156662673, p3188213800069, p3188320934543, p3188342361469, p3188363788789, p3188413785707⟩

private def rows1785495 : List Row :=
  [.composite 3, .composite 2, .composite 7, .composite 2, .composite 457,
   .composite 2, .composite 3, .composite 2, .witness 3188020963007 4 2, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 53, .composite 2, .composite 3,
   .composite 2, .composite 137, .composite 2, .composite 593, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 109,
   .composite 2, .composite 3, .composite 2, .composite 173, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 3188156662673 2 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 863, .composite 2, .composite 3,
   .composite 2, .composite 373, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 3188213800069 7 7, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 31,
   .composite 2, .composite 601, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 47, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 37, .composite 2,
   .composite 3, .composite 2, .witness 3188320934543 4 5, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .witness 3188342361469 7 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3188363788789 5 4,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 89, .composite 2, .composite 3,
   .composite 2, .composite 643, .composite 2, .witness 3188413785707 10 4, .composite 2,
   .composite 3, .composite 2, .composite 29, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2]

private theorem checked1785495 : adjacentBlockCheck known1785495 1785495 rows1785495 = true := by decide +kernel
private theorem block1785495 (m : ℕ) (low : 1785495 ≤ m) (high : m < 1785623)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1785495 primes1785495 1785495 rows1785495 checked1785495 m low high prime

private def known1785623 : List ℕ := [3188520923437, 3188535208169, 3188663776481, 3188685204667, 3188692347427, 3188728061161, 3188756632637, 3188770918129, 3188820918527]
private theorem primes1785623 : known1785623.Forall Nat.Prime :=
  ⟨p3188520923437, p3188535208169, p3188663776481, p3188685204667, p3188692347427, p3188728061161, p3188756632637, p3188770918129, p3188820918527⟩

private def rows1785623 : List Row :=
  [.composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .witness 3188520923437 5 4, .composite 2, .composite 3, .composite 2, .witness 3188535208169 2 8,
   .composite 2, .composite 1051, .composite 2, .composite 3, .composite 2,
   .composite 61, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 191, .composite 2, .composite 43, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 47, .composite 2,
   .composite 41, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 3188663776481 2 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3188685204667 10 2, .composite 2, .witness 3188692347427 10 2, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .witness 3188728061161 13 4, .composite 2,
   .composite 787, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 3188756632637 8 5, .composite 2, .composite 3, .composite 2,
   .witness 3188770918129 13 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3188820918527 4 2,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .composite 1229,
   .composite 2, .composite 113, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2]

private theorem checked1785623 : adjacentBlockCheck known1785623 1785623 rows1785623 = true := by decide +kernel
private theorem block1785623 (m : ℕ) (low : 1785623 ≤ m) (high : m < 1785751)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1785623 primes1785623 1785623 rows1785623 checked1785623 m low high prime

private def known1785751 : List ℕ := [3188942349101, 3188970921349, 3189006636817, 3189056638753, 3189092354783, 3189120927719, 3189156644017, 3189263794193, 3189270937513, 3189285224353, 3189328085149]
private theorem primes1785751 : known1785751.Forall Nat.Prime :=
  ⟨p3188942349101, p3188970921349, p3189006636817, p3189056638753, p3189092354783, p3189120927719, p3189156644017, p3189263794193, p3189270937513, p3189285224353, p3189328085149⟩

private def rows1785751 : List Row :=
  [.composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 1103, .composite 2, .composite 3, .composite 2,
   .witness 3188942349101 7 4, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 491, .composite 2, .witness 3188970921349 5 4, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3189006636817 2 5, .composite 2,
   .composite 101, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 881, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 3189056638753 11 4, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .witness 3189092354783 4 5, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 227, .composite 2,
   .witness 3189120927719 4 2, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .witness 3189156644017 2 5, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 353, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 541, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 3189263794193 2 4, .composite 2, .witness 3189270937513 11 4, .composite 2, .composite 3,
   .composite 2, .witness 3189285224353 11 4, .composite 2, .composite 47, .composite 2,
   .composite 3, .composite 2, .composite 71, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3189328085149 5 4, .composite 2,
   .composite 59, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 151, .composite 2]

private theorem checked1785751 : adjacentBlockCheck known1785751 1785751 rows1785751 = true := by decide +kernel
private theorem block1785751 (m : ℕ) (low : 1785751 ≤ m) (high : m < 1785879)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1785751 primes1785751 1785751 rows1785751 checked1785751 m low high prime

theorem group1781783 (m : ℕ) (low : 1781783 ≤ m) (high : m < 1785879)
    (prime : m.Prime) : AdjacentRepresented m := by
  by_cases h1783831 : m < 1783831
  ·
    by_cases h1782807 : m < 1782807
    ·
      by_cases h1782295 : m < 1782295
      ·
        by_cases h1782039 : m < 1782039
        ·
          by_cases h1781911 : m < 1781911
          ·
            exact block1781783 m low h1781911 prime
          ·
            exact block1781911 m (Nat.le_of_not_gt h1781911) h1782039 prime
        ·
          by_cases h1782167 : m < 1782167
          ·
            exact block1782039 m (Nat.le_of_not_gt h1782039) h1782167 prime
          ·
            exact block1782167 m (Nat.le_of_not_gt h1782167) h1782295 prime
      ·
        by_cases h1782551 : m < 1782551
        ·
          by_cases h1782423 : m < 1782423
          ·
            exact block1782295 m (Nat.le_of_not_gt h1782295) h1782423 prime
          ·
            exact block1782423 m (Nat.le_of_not_gt h1782423) h1782551 prime
        ·
          by_cases h1782679 : m < 1782679
          ·
            exact block1782551 m (Nat.le_of_not_gt h1782551) h1782679 prime
          ·
            exact block1782679 m (Nat.le_of_not_gt h1782679) h1782807 prime
    ·
      by_cases h1783319 : m < 1783319
      ·
        by_cases h1783063 : m < 1783063
        ·
          by_cases h1782935 : m < 1782935
          ·
            exact block1782807 m (Nat.le_of_not_gt h1782807) h1782935 prime
          ·
            exact block1782935 m (Nat.le_of_not_gt h1782935) h1783063 prime
        ·
          by_cases h1783191 : m < 1783191
          ·
            exact block1783063 m (Nat.le_of_not_gt h1783063) h1783191 prime
          ·
            exact block1783191 m (Nat.le_of_not_gt h1783191) h1783319 prime
      ·
        by_cases h1783575 : m < 1783575
        ·
          by_cases h1783447 : m < 1783447
          ·
            exact block1783319 m (Nat.le_of_not_gt h1783319) h1783447 prime
          ·
            exact block1783447 m (Nat.le_of_not_gt h1783447) h1783575 prime
        ·
          by_cases h1783703 : m < 1783703
          ·
            exact block1783575 m (Nat.le_of_not_gt h1783575) h1783703 prime
          ·
            exact block1783703 m (Nat.le_of_not_gt h1783703) h1783831 prime
  ·
    by_cases h1784855 : m < 1784855
    ·
      by_cases h1784343 : m < 1784343
      ·
        by_cases h1784087 : m < 1784087
        ·
          by_cases h1783959 : m < 1783959
          ·
            exact block1783831 m (Nat.le_of_not_gt h1783831) h1783959 prime
          ·
            exact block1783959 m (Nat.le_of_not_gt h1783959) h1784087 prime
        ·
          by_cases h1784215 : m < 1784215
          ·
            exact block1784087 m (Nat.le_of_not_gt h1784087) h1784215 prime
          ·
            exact block1784215 m (Nat.le_of_not_gt h1784215) h1784343 prime
      ·
        by_cases h1784599 : m < 1784599
        ·
          by_cases h1784471 : m < 1784471
          ·
            exact block1784343 m (Nat.le_of_not_gt h1784343) h1784471 prime
          ·
            exact block1784471 m (Nat.le_of_not_gt h1784471) h1784599 prime
        ·
          by_cases h1784727 : m < 1784727
          ·
            exact block1784599 m (Nat.le_of_not_gt h1784599) h1784727 prime
          ·
            exact block1784727 m (Nat.le_of_not_gt h1784727) h1784855 prime
    ·
      by_cases h1785367 : m < 1785367
      ·
        by_cases h1785111 : m < 1785111
        ·
          by_cases h1784983 : m < 1784983
          ·
            exact block1784855 m (Nat.le_of_not_gt h1784855) h1784983 prime
          ·
            exact block1784983 m (Nat.le_of_not_gt h1784983) h1785111 prime
        ·
          by_cases h1785239 : m < 1785239
          ·
            exact block1785111 m (Nat.le_of_not_gt h1785111) h1785239 prime
          ·
            exact block1785239 m (Nat.le_of_not_gt h1785239) h1785367 prime
      ·
        by_cases h1785623 : m < 1785623
        ·
          by_cases h1785495 : m < 1785495
          ·
            exact block1785367 m (Nat.le_of_not_gt h1785367) h1785495 prime
          ·
            exact block1785495 m (Nat.le_of_not_gt h1785495) h1785623 prime
        ·
          by_cases h1785751 : m < 1785751
          ·
            exact block1785623 m (Nat.le_of_not_gt h1785623) h1785751 prime
          ·
            exact block1785751 m (Nat.le_of_not_gt h1785751) high prime


end AdjacentData
end SunA154258.SquareCertificate
