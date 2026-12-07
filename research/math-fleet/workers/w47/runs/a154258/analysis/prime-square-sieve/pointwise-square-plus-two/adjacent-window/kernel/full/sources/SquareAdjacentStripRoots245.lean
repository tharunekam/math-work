import AdjacentCertificate
import SquareAdjacentStripPrimesD01S017
import SquareAdjacentStripPrimesD02S117
import SquareAdjacentStripPrimesD03S158
import SquareAdjacentStripPrimesD03S159
import SquareAdjacentStripPrimesD04S090
import SquareAdjacentStripPrimesD04S091
import SquareAdjacentStripPrimesD05S030
import SquareAdjacentStripPrimesD06S007
import SquareAdjacentStripPrimesD07S001
import SquareAdjacentStripPrimesD08S000

namespace SunA154258.SquareCertificate
namespace AdjacentData

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private def known1003543 : List ℕ := [1007098552847, 1007110595377, 1007190880877, 1007214967189, 1007231024713, 1007251096667, 1007255111633, 1007267155109, 1007275184137]
private theorem primes1003543 : known1003543.Forall Nat.Prime :=
  ⟨p1007098552847, p1007110595377, p1007190880877, p1007214967189, p1007231024713, p1007251096667, p1007255111633, p1007267155109, p1007275184137⟩

private def rows1003543 : List Row :=
  [.witness 1007098552847 4 2, .composite 2, .composite 3, .composite 2, .composite 857,
   .composite 2, .witness 1007110595377 2 5, .composite 2, .composite 3, .composite 2,
   .composite 83, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 227,
   .composite 2, .composite 3, .composite 2, .composite 277, .composite 2,
   .composite 173, .composite 2, .composite 3, .composite 2, .composite 43,
   .composite 2, .composite 353, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 1007190880877 8 5, .composite 2, .composite 47, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 1007214967189 5 4, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .witness 1007231024713 2 7, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 1007251096667 10 8, .composite 2, .witness 1007255111633 2 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 1007267155109 7 4,
   .composite 2, .composite 3, .composite 2, .witness 1007275184137 2 5, .composite 2,
   .composite 61, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 983, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 59, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 659,
   .composite 2, .composite 3, .composite 2, .composite 29, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 863, .composite 2]

private theorem checked1003543 : adjacentBlockCheck known1003543 1003543 rows1003543 = true := by decide +kernel
private theorem block1003543 (m : ℕ) (low : 1003543 ≤ m) (high : m < 1003671)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1003543 primes1003543 1003543 rows1003543 checked1003543 m low high prime

private def known1003671 : List ℕ := [1007371535021, 1007399638171, 1007435771501, 1007471905439, 1007479935263, 1007495994409, 1007508039997, 1007520085007, 1007528115023, 1007540160167, 1007556220271, 1007588341349]
private theorem primes1003671 : known1003671.Forall Nat.Prime :=
  ⟨p1007371535021, p1007399638171, p1007435771501, p1007471905439, p1007479935263, p1007495994409, p1007508039997, p1007520085007, p1007528115023, p1007540160167, p1007556220271, p1007588341349⟩

private def rows1003671 : List Row :=
  [.composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 1007371535021 7 4, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 31, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .witness 1007399638171 10 5, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 37, .composite 2,
   .composite 3, .composite 2, .composite 401, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 1007435771501 7 4, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 41, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 67, .composite 2, .witness 1007471905439 4 2, .composite 2,
   .composite 3, .composite 2, .witness 1007479935263 4 5, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .witness 1007495994409 13 8, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1007508039997 5 4, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 1007520085007 4 2, .composite 2, .composite 3,
   .composite 2, .witness 1007528115023 4 5, .composite 2, .composite 761, .composite 2,
   .composite 3, .composite 2, .witness 1007540160167 4 2, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .witness 1007556220271 4 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 29, .composite 2, .composite 3, .composite 2,
   .composite 109, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .witness 1007588341349 7 4, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked1003671 : adjacentBlockCheck known1003671 1003671 rows1003671 = true := by decide +kernel
private theorem block1003671 (m : ℕ) (low : 1003671 ≤ m) (high : m < 1003799)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1003671 primes1003671 1003671 rows1003671 checked1003671 m low high prime

private def known1003799 : List ℕ := [1007648569481, 1007652584683, 1007696753257, 1007773046563, 1007793123937, 1007809186441, 1007829264623, 1007833280273, 1007841311549]
private theorem primes1003799 : known1003799.Forall Nat.Prime :=
  ⟨p1007648569481, p1007652584683, p1007696753257, p1007773046563, p1007793123937, p1007809186441, p1007829264623, p1007833280273, p1007841311549⟩

private def rows1003799 : List Row :=
  [.composite 17, .composite 2, .composite 283, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 31, .composite 2, .composite 149,
   .composite 2, .composite 3, .composite 2, .witness 1007648569481 2 4, .composite 2,
   .witness 1007652584683 10 5, .composite 2, .composite 3, .composite 2, .composite 73,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 563, .composite 2, .composite 89, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 167, .composite 2,
   .composite 3, .composite 2, .witness 1007696753257 2 5, .composite 2, .composite 383,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 79,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 617, .composite 2, .composite 67, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 1007773046563 10 5, .composite 2, .composite 3, .composite 2, .composite 991,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 1007793123937 14 4, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 1007809186441 2 7, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .witness 1007829264623 4 5, .composite 2,
   .witness 1007833280273 2 4, .composite 2, .composite 3, .composite 2, .witness 1007841311549 7 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 37, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2]

private theorem checked1003799 : adjacentBlockCheck known1003799 1003799 rows1003799 = true := by decide +kernel
private theorem block1003799 (m : ℕ) (low : 1003799 ≤ m) (high : m < 1003927)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1003799 primes1003799 1003799 rows1003799 checked1003799 m low high prime

private def known1003927 : List ℕ := [1007877452749, 1007901547241, 1007929657771, 1007941705349, 1008070216277, 1008082263493, 1008122426789]
private theorem primes1003927 : known1003927.Forall Nat.Prime :=
  ⟨p1007877452749, p1007901547241, p1007929657771, p1007941705349, p1008070216277, p1008082263493, p1008122426789⟩

private def rows1003927 : List Row :=
  [.composite 23, .composite 2, .composite 3, .composite 2, .witness 1007877452749 5 4,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 317, .composite 2, .composite 3,
   .composite 2, .witness 1007901547241 2 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 593, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 1007929657771 10 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 1007941705349 7 4, .composite 2, .composite 3, .composite 2,
   .composite 41, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 727, .composite 2, .composite 3, .composite 2, .composite 677,
   .composite 2, .composite 439, .composite 2, .composite 3, .composite 2,
   .composite 31, .composite 2, .composite 61, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 29, .composite 2, .composite 71,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 227,
   .composite 2, .composite 691, .composite 2, .composite 3, .composite 2,
   .witness 1008070216277 7 8, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .witness 1008082263493 17 2, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 239, .composite 2, .composite 101,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 83,
   .composite 2, .witness 1008122426789 7 4, .composite 2]

private theorem checked1003927 : adjacentBlockCheck known1003927 1003927 rows1003927 = true := by decide +kernel
private theorem block1003927 (m : ℕ) (low : 1003927 ≤ m) (high : m < 1004055)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1003927 primes1003927 1003927 rows1003927 checked1003927 m low high prime

private def known1004055 : List ℕ := [1008130459241, 1008142507949, 1008170621921, 1008194719249, 1008250949687, 1008254966153, 1008291114767, 1008299147837, 1008339313741, 1008351363863]
private theorem primes1004055 : known1004055.Forall Nat.Prime :=
  ⟨p1008130459241, p1008142507949, p1008170621921, p1008194719249, p1008250949687, p1008254966153, p1008291114767, p1008299147837, p1008339313741, p1008351363863⟩

private def rows1004055 : List Row :=
  [.composite 3, .composite 2, .witness 1008130459241 2 4, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 1008142507949 7 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 1008170621921 2 4, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 821, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 1008194719249 13 8,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 257,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .witness 1008250949687 4 2, .composite 2, .witness 1008254966153 2 4,
   .composite 2, .composite 3, .composite 2, .composite 359, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 1008291114767 4 2, .composite 2, .composite 3,
   .composite 2, .witness 1008299147837 8 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 103, .composite 2, .composite 211,
   .composite 2, .composite 3, .composite 2, .composite 71, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .witness 1008339313741 7 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 1008351363863 4 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 269, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2]

private theorem checked1004055 : adjacentBlockCheck known1004055 1004055 rows1004055 = true := by decide +kernel
private theorem block1004055 (m : ℕ) (low : 1004055 ≤ m) (high : m < 1004183)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1004055 primes1004055 1004055 rows1004055 checked1004055 m low high prime

private def known1004183 : List ℕ := [1008435715657, 1008459816821, 1008483918287, 1008564258341, 1008576309779, 1008592378181, 1008604428863, 1008624515783]
private theorem primes1004183 : known1004183.Forall Nat.Prime :=
  ⟨p1008435715657, p1008459816821, p1008483918287, p1008564258341, p1008576309779, p1008592378181, p1008604428863, p1008624515783⟩

private def rows1004183 : List Row :=
  [.composite 29, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 127, .composite 2, .composite 53, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 307,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .witness 1008435715657 2 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 311, .composite 2, .witness 1008459816821 7 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 113, .composite 2,
   .witness 1008483918287 4 2, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 59, .composite 2, .composite 3, .composite 2,
   .composite 61, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .composite 251, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 509,
   .composite 2, .composite 3, .composite 2, .composite 73, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 1008564258341 8 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 1008576309779 10 4, .composite 2, .composite 443, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 1008592378181 8 7,
   .composite 2, .composite 3, .composite 2, .composite 37, .composite 2,
   .witness 1008604428863 16 2, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 29, .composite 2, .composite 3, .composite 2,
   .witness 1008624515783 4 5, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2]

private theorem checked1004183 : adjacentBlockCheck known1004183 1004183 rows1004183 = true := by decide +kernel
private theorem block1004183 (m : ℕ) (low : 1004183 ≤ m) (high : m < 1004311)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1004183 primes1004183 1004183 rows1004183 checked1004183 m low high prime

private def known1004311 : List ℕ := [1008652636477, 1008664688149, 1008745035707, 1008761097719, 1008821368781, 1008877616029]
private theorem primes1004311 : known1004311.Forall Nat.Prime :=
  ⟨p1008652636477, p1008664688149, p1008745035707, p1008761097719, p1008821368781, p1008877616029⟩

private def rows1004311 : List Row :=
  [.composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1008652636477 5 4, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .witness 1008664688149 7 7, .composite 2, .composite 3,
   .composite 2, .composite 79, .composite 2, .composite 157, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 137, .composite 2, .composite 3, .composite 2,
   .composite 43, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .witness 1008745035707 10 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 31, .composite 2,
   .witness 1008761097719 4 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 83, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .composite 571, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .witness 1008821368781 7 4, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 73, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 449, .composite 2, .composite 3,
   .composite 2, .composite 313, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 1008877616029 5 4, .composite 2,
   .composite 31, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2]

private theorem checked1004311 : adjacentBlockCheck known1004311 1004311 rows1004311 = true := by decide +kernel
private theorem block1004311 (m : ℕ) (low : 1004311 ≤ m) (high : m < 1004439)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1004311 primes1004311 1004311 rows1004311 checked1004311 m low high prime

private def known1004439 : List ℕ := [1008901722473, 1008917793523, 1008925829201, 1008941900459, 1008974043503, 1008986096761, 1009022258557, 1009074493727, 1009094584361, 1009122711599, 1009142802719]
private theorem primes1004439 : known1004439.Forall Nat.Prime :=
  ⟨p1008901722473, p1008917793523, p1008925829201, p1008941900459, p1008974043503, p1008986096761, p1009022258557, p1009074493727, p1009094584361, p1009122711599, p1009142802719⟩

private def rows1004439 : List Row :=
  [.composite 3, .composite 2, .witness 1008901722473 2 4, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 641, .composite 2,
   .witness 1008917793523 10 5, .composite 2, .composite 3, .composite 2, .witness 1008925829201 2 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 41, .composite 2, .witness 1008941900459 10 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 919, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .witness 1008974043503 4 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 1008986096761 11 8,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 373, .composite 2, .composite 503, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .witness 1009022258557 5 8, .composite 2, .composite 197,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 461, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 1009074493727 4 2, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 701,
   .composite 2, .composite 3, .composite 2, .witness 1009094584361 2 4, .composite 2,
   .composite 757, .composite 2, .composite 3, .composite 2, .composite 89,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 1009122711599 4 2, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 577, .composite 2,
   .composite 3, .composite 2, .witness 1009142802719 4 2, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2]

private theorem checked1004439 : adjacentBlockCheck known1004439 1004439 rows1004439 = true := by decide +kernel
private theorem block1004439 (m : ℕ) (low : 1004439 ≤ m) (high : m < 1004567)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1004439 primes1004439 1004439 rows1004439 checked1004439 m low high prime

private def known1004567 : List ℕ := [1009154856673, 1009219150777, 1009323631621, 1009335687629, 1009339706261, 1009359799381, 1009363818163, 1009375874267, 1009395967907]
private theorem primes1004567 : known1004567.Forall Nat.Prime :=
  ⟨p1009154856673, p1009219150777, p1009323631621, p1009335687629, p1009339706261, p1009359799381, p1009363818163, p1009375874267, p1009395967907⟩

private def rows1004567 : List Row :=
  [.witness 1009154856673 14 8, .composite 2, .composite 163, .composite 2, .composite 3,
   .composite 2, .composite 317, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 71, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 59, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .witness 1009219150777 2 5, .composite 2, .composite 3,
   .composite 2, .composite 151, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 43, .composite 2, .composite 173,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .composite 137,
   .composite 2, .composite 41, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 97, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 131, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 1009323631621 7 7,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .witness 1009335687629 7 4, .composite 2, .witness 1009339706261 7 4, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 1009359799381 7 7, .composite 2, .witness 1009363818163 10 5,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 1009375874267 10 4, .composite 2, .composite 3, .composite 2, .composite 487,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .witness 1009395967907 10 4, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 683, .composite 2]

private theorem checked1004567 : adjacentBlockCheck known1004567 1004567 rows1004567 = true := by decide +kernel
private theorem block1004567 (m : ℕ) (low : 1004567 ≤ m) (high : m < 1004695)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1004567 primes1004567 1004567 rows1004567 checked1004567 m low high prime

private def known1004695 : List ℕ := [1009468306559, 1009496438999, 1009508496041, 1009516533913, 1009520552981, 1009544667119, 1009580838787, 1009617010681]
private theorem primes1004695 : known1004695.Forall Nat.Prime :=
  ⟨p1009468306559, p1009496438999, p1009508496041, p1009516533913, p1009520552981, p1009544667119, p1009580838787, p1009617010681⟩

private def rows1004695 : List Row :=
  [.composite 5, .composite 2, .composite 3, .composite 2, .composite 73,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 59, .composite 2, .composite 967, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 47,
   .composite 2, .composite 3, .composite 2, .witness 1009468306559 4 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 1009496438999 4 7, .composite 2, .composite 3,
   .composite 2, .composite 31, .composite 2, .witness 1009508496041 2 4, .composite 2,
   .composite 3, .composite 2, .witness 1009516533913 11 4, .composite 2, .witness 1009520552981 7 4,
   .composite 2, .composite 3, .composite 2, .composite 251, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 1009544667119 4 2, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 947, .composite 2, .composite 3,
   .composite 2, .composite 349, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .witness 1009580838787 10 2,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 673,
   .composite 2, .composite 647, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 1009617010681 11 8, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .composite 397, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 47, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 29, .composite 2]

private theorem checked1004695 : adjacentBlockCheck known1004695 1004695 rows1004695 = true := by decide +kernel
private theorem block1004695 (m : ℕ) (low : 1004695 ≤ m) (high : m < 1004823)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1004695 primes1004695 1004695 rows1004695 checked1004695 m low high prime

private def known1004823 : List ℕ := [1009769745601, 1009830039241, 1009846117909, 1009858176869]
private theorem primes1004823 : known1004823.Forall Nat.Prime :=
  ⟨p1009769745601, p1009830039241, p1009846117909, p1009858176869⟩

private def rows1004823 : List Row :=
  [.composite 3, .composite 2, .composite 5, .composite 2, .composite 53,
   .composite 2, .composite 3, .composite 2, .composite 139, .composite 2,
   .composite 911, .composite 2, .composite 3, .composite 2, .composite 107,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 101, .composite 2, .composite 191, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 71, .composite 2, .composite 3, .composite 2, .composite 43,
   .composite 2, .composite 41, .composite 2, .composite 3, .composite 2,
   .witness 1009769745601 11 8, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .composite 83, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .composite 197,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 1009830039241 2 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 113, .composite 2, .witness 1009846117909 5 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 1009858176869 7 4,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 263, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 53, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 59,
   .composite 2, .composite 3, .composite 2]

private theorem checked1004823 : adjacentBlockCheck known1004823 1004823 rows1004823 = true := by decide +kernel
private theorem block1004823 (m : ℕ) (low : 1004823 ≤ m) (high : m < 1004951)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1004823 primes1004823 1004823 rows1004823 checked1004823 m low high prime

private def known1004951 : List ℕ := [1009950631343, 1009978770527, 1009986810181, 1009998870091, 1010039069869, 1010051130161, 1010063190299, 1010083290817, 1010107411661, 1010123492233, 1010167715033, 1010171733733]
private theorem primes1004951 : known1004951.Forall Nat.Prime :=
  ⟨p1009950631343, p1009978770527, p1009986810181, p1009998870091, p1010039069869, p1010051130161, p1010063190299, p1010083290817, p1010107411661, p1010123492233, p1010167715033, p1010171733733⟩

private def rows1004951 : List Row :=
  [.composite 41, .composite 2, .composite 43, .composite 2, .composite 3,
   .composite 2, .composite 37, .composite 2, .composite 79, .composite 2,
   .composite 3, .composite 2, .witness 1009950631343 4 5, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1009978770527 4 2, .composite 2, .composite 3, .composite 2,
   .witness 1009986810181 7 7, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 1009998870091 10 5, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 787, .composite 2,
   .composite 47, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1010039069869 7 7, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 1010051130161 2 4, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .witness 1010063190299 10 4, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 1010083290817 2 5, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .witness 1010107411661 7 4, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 83, .composite 2, .witness 1010123492233 2 7, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 223, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 1010167715033 2 4, .composite 2, .witness 1010171733733 17 2, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2]

private theorem checked1004951 : adjacentBlockCheck known1004951 1004951 rows1004951 = true := by decide +kernel
private theorem block1004951 (m : ℕ) (low : 1004951 ≤ m) (high : m < 1005079)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1004951 primes1004951 1004951 rows1004951 checked1004951 m low high prime

private def known1005079 : List ℕ := [1010183796187, 1010228019817, 1010240081437, 1010288327149, 1010292347677, 1010312450447, 1010348635843, 1010400904153, 1010433071189]
private theorem primes1005079 : known1005079.Forall Nat.Prime :=
  ⟨p1010183796187, p1010228019817, p1010240081437, p1010288327149, p1010292347677, p1010312450447, p1010348635843, p1010400904153, p1010433071189⟩

private def rows1005079 : List Row :=
  [.witness 1010183796187 10 2, .composite 2, .composite 3, .composite 2, .composite 769,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 109, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 61, .composite 2,
   .composite 3, .composite 2, .witness 1010228019817 14 4, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .witness 1010240081437 5 4, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 31,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 257, .composite 2,
   .composite 3, .composite 2, .witness 1010288327149 5 4, .composite 2, .witness 1010292347677 5 4,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 271, .composite 2, .composite 3, .composite 2, .witness 1010312450447 4 2,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 199, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .witness 1010348635843 10 5, .composite 2, .composite 131,
   .composite 2, .composite 3, .composite 2, .composite 443, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 419, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 1010400904153 14 8, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 41, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .witness 1010433071189 7 4,
   .composite 2, .composite 5, .composite 2]

private theorem checked1005079 : adjacentBlockCheck known1005079 1005079 rows1005079 = true := by decide +kernel
private theorem block1005079 (m : ℕ) (low : 1005079 ≤ m) (high : m < 1005207)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1005079 primes1005079 1005079 rows1005079 checked1005079 m low high prime

private def known1005207 : List ℕ := [1010445133679, 1010461217063, 1010473279721, 1010485342417, 1010505447067, 1010509468079, 1010565762181, 1010601952361, 1010614015823, 1010654227967, 1010662270487, 1010690419549]
private theorem primes1005207 : known1005207.Forall Nat.Prime :=
  ⟨p1010445133679, p1010461217063, p1010473279721, p1010485342417, p1010505447067, p1010509468079, p1010565762181, p1010601952361, p1010614015823, p1010654227967, p1010662270487, p1010690419549⟩

private def rows1005207 : List Row :=
  [.composite 3, .composite 2, .witness 1010445133679 4 2, .composite 2, .composite 43,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 1010461217063 4 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 1010473279721 2 4, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .witness 1010485342417 2 5, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 1010505447067 10 2, .composite 2, .witness 1010509468079 4 2,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 331, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 37, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 347, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 1010565762181 7 7, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 761,
   .composite 2, .composite 47, .composite 2, .composite 3, .composite 2,
   .witness 1010601952361 2 4, .composite 2, .composite 71, .composite 2, .composite 3,
   .composite 2, .witness 1010614015823 4 5, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 31, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .composite 449,
   .composite 2, .witness 1010654227967 4 2, .composite 2, .composite 3, .composite 2,
   .witness 1010662270487 4 2, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .witness 1010690419549 5 4,
   .composite 2, .composite 3, .composite 2]

private theorem checked1005207 : adjacentBlockCheck known1005207 1005207 rows1005207 = true := by decide +kernel
private theorem block1005207 (m : ℕ) (low : 1005207 ≤ m) (high : m < 1005335)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1005207 primes1005207 1005207 rows1005207 checked1005207 m low high prime

private def known1005335 : List ℕ := [1010726611799, 1010746718837, 1010770847201, 1010774869121, 1010811062869, 1010847257279, 1010855292649, 1010883452309, 1010903560943, 1010907582719, 1010943778837]
private theorem primes1005335 : known1005335.Forall Nat.Prime :=
  ⟨p1010726611799, p1010746718837, p1010770847201, p1010774869121, p1010811062869, p1010847257279, p1010855292649, p1010883452309, p1010903560943, p1010907582719, p1010943778837⟩

private def rows1005335 : List Row :=
  [.composite 5, .composite 2, .composite 193, .composite 2, .composite 3,
   .composite 2, .composite 61, .composite 2, .composite 29, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 1010726611799 4 2,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 1010746718837 8 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .witness 1010770847201 2 8, .composite 2, .witness 1010774869121 2 4, .composite 2,
   .composite 3, .composite 2, .composite 47, .composite 2, .composite 83,
   .composite 2, .composite 3, .composite 2, .composite 43, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 1010811062869 5 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .witness 1010847257279 4 2,
   .composite 2, .composite 3, .composite 2, .witness 1010855292649 2 11, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 59,
   .composite 2, .composite 479, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 1010883452309 7 4, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .witness 1010903560943 4 5, .composite 2, .witness 1010907582719 4 2,
   .composite 2, .composite 3, .composite 2, .composite 41, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 263,
   .composite 2, .composite 467, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 1010943778837 5 4, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2]

private theorem checked1005335 : adjacentBlockCheck known1005335 1005335 rows1005335 = true := by decide +kernel
private theorem block1005335 (m : ℕ) (low : 1005335 ≤ m) (high : m < 1005463)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1005335 primes1005335 1005335 rows1005335 checked1005335 m low high prime

private def known1005463 : List ℕ := [1010963888069, 1010992041337, 1011016173029, 1011036283001, 1011084547703, 1011112702603, 1011132813539, 1011136835747, 1011193147553]
private theorem primes1005463 : known1005463.Forall Nat.Prime :=
  ⟨p1010963888069, p1010992041337, p1011016173029, p1011036283001, p1011084547703, p1011112702603, p1011132813539, p1011136835747, p1011193147553⟩

private def rows1005463 : List Row :=
  [.composite 53, .composite 2, .composite 3, .composite 2, .witness 1010963888069 7 4,
   .composite 2, .composite 43, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 107, .composite 2, .witness 1010992041337 2 5, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .witness 1011016173029 7 4, .composite 2, .composite 3, .composite 2, .composite 503,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .witness 1011036283001 2 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 151, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 29,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 431, .composite 2, .composite 3, .composite 2, .witness 1011084547703 4 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 229, .composite 2, .witness 1011112702603 10 5, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 31,
   .composite 2, .composite 3, .composite 2, .witness 1011132813539 10 4, .composite 2,
   .witness 1011136835747 10 4, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 359, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 53, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 829,
   .composite 2, .composite 3, .composite 2, .witness 1011193147553 2 4, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 13, .composite 2]

private theorem checked1005463 : adjacentBlockCheck known1005463 1005463 rows1005463 = true := by decide +kernel
private theorem block1005463 (m : ℕ) (low : 1005463 ≤ m) (high : m < 1005591)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1005463 primes1005463 1005463 rows1005463 checked1005463 m low high prime

private def known1005591 : List ℕ := [1011217281647, 1011265550237, 1011269573137, 1011305775761, 1011317843447, 1011325888583, 1011354046877, 1011386227877, 1011390250963, 1011434501377, 1011450592657]
private theorem primes1005591 : known1005591.Forall Nat.Prime :=
  ⟨p1011217281647, p1011265550237, p1011269573137, p1011305775761, p1011317843447, p1011325888583, p1011354046877, p1011386227877, p1011390250963, p1011434501377, p1011450592657⟩

private def rows1005591 : List Row :=
  [.composite 3, .composite 2, .witness 1011217281647 4 2, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 41, .composite 2, .composite 3, .composite 2,
   .composite 89, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 1011265550237 7 8, .composite 2, .witness 1011269573137 2 5, .composite 2,
   .composite 3, .composite 2, .composite 37, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1011305775761 2 4, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 1011317843447 4 2, .composite 2, .composite 3,
   .composite 2, .witness 1011325888583 4 5, .composite 2, .composite 173, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 47, .composite 2,
   .witness 1011354046877 8 5, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 31, .composite 2, .composite 773, .composite 2, .composite 3,
   .composite 2, .witness 1011386227877 7 8, .composite 2, .witness 1011390250963 10 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 1011434501377 2 5, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 61, .composite 2, .witness 1011450592657 2 5, .composite 2,
   .composite 3, .composite 2, .composite 127, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked1005591 : adjacentBlockCheck known1005591 1005591 rows1005591 = true := by decide +kernel
private theorem block1005591 (m : ℕ) (low : 1005591 ≤ m) (high : m < 1005719)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1005591 primes1005591 1005591 rows1005591 checked1005591 m low high prime

private def known1005719 : List ℕ := [1011535073821, 1011555188951, 1011675884039, 1011687953867, 1011700023869]
private theorem primes1005719 : known1005719.Forall Nat.Prime :=
  ⟨p1011535073821, p1011555188951, p1011675884039, p1011687953867, p1011700023869⟩

private def rows1005719 : List Row :=
  [.composite 11, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 409, .composite 2, .composite 31,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 109,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 29, .composite 2, .witness 1011535073821 7 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 251, .composite 2,
   .composite 3, .composite 2, .witness 1011555188951 4 7, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 421, .composite 2, .composite 3, .composite 2, .composite 59,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 739, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 277, .composite 2,
   .composite 3, .composite 2, .composite 269, .composite 2, .composite 97,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 607, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 151, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 181, .composite 2,
   .composite 3, .composite 2, .witness 1011675884039 4 2, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 1011687953867 10 4, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .witness 1011700023869 7 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2]

private theorem checked1005719 : adjacentBlockCheck known1005719 1005719 rows1005719 = true := by decide +kernel
private theorem block1005719 (m : ℕ) (low : 1005719 ≤ m) (high : m < 1005847)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1005719 primes1005719 1005719 rows1005719 checked1005719 m low high prime

private def known1005847 : List ℕ := [1011800609669, 1011856939859, 1011860963117, 1011897176749, 1011909247891, 1011953509009, 1011977652401]
private theorem primes1005847 : known1005847.Forall Nat.Prime :=
  ⟨p1011800609669, p1011856939859, p1011860963117, p1011897176749, p1011909247891, p1011953509009, p1011977652401⟩

private def rows1005847 : List Row :=
  [.composite 47, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 41, .composite 2, .composite 3, .composite 2,
   .composite 31, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 907, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 293, .composite 2, .composite 67,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 83, .composite 2, .composite 3, .composite 2, .composite 719,
   .composite 2, .witness 1011800609669 7 4, .composite 2, .composite 3, .composite 2,
   .composite 53, .composite 2, .composite 859, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 43, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 1011856939859 10 4,
   .composite 2, .witness 1011860963117 7 8, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 31, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 941, .composite 2, .witness 1011897176749 5 4,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 1011909247891 10 5, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 139, .composite 2, .composite 3, .composite 2,
   .composite 367, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 1011953509009 13 8, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 89, .composite 2, .composite 3, .composite 2, .witness 1011977652401 2 8,
   .composite 2, .composite 997, .composite 2]

private theorem checked1005847 : adjacentBlockCheck known1005847 1005847 rows1005847 = true := by decide +kernel
private theorem block1005847 (m : ℕ) (low : 1005847 ≤ m) (high : m < 1005975)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1005847 primes1005847 1005847 rows1005847 checked1005847 m low high prime

private def known1005975 : List ℕ := [1012013866967, 1012042035569, 1012050083609, 1012078252387, 1012110445349, 1012162759967, 1012211050583, 1012219100273]
private theorem primes1005975 : known1005975.Forall Nat.Prime :=
  ⟨p1012013866967, p1012042035569, p1012050083609, p1012078252387, p1012110445349, p1012162759967, p1012211050583, p1012219100273⟩

private def rows1005975 : List Row :=
  [.composite 3, .composite 2, .composite 7, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 1012013866967 16 7,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 103, .composite 2, .witness 1012042035569 2 8, .composite 2,
   .composite 3, .composite 2, .witness 1012050083609 2 8, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 73, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 1012078252387 10 2, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 1012110445349 7 4, .composite 2, .composite 29,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 521, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 1012162759967 4 2, .composite 2,
   .composite 3, .composite 2, .composite 37, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 61, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 197,
   .composite 2, .composite 563, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 1012211050583 16 2, .composite 2, .composite 3,
   .composite 2, .witness 1012219100273 2 4, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 29, .composite 2, .composite 41,
   .composite 2, .composite 3, .composite 2]

private theorem checked1005975 : adjacentBlockCheck known1005975 1005975 rows1005975 = true := by decide +kernel
private theorem block1005975 (m : ℕ) (low : 1005975 ≤ m) (high : m < 1006103)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1005975 primes1005975 1005975 rows1005975 checked1005975 m low high prime

private def known1006103 : List ℕ := [1012283491117, 1012303613687, 1012331785369, 1012339834789, 1012343859313, 1012363977949, 1012376056553, 1012380081239, 1012392155317, 1012416303719, 1012424353153, 1012472650867, 1012476675949]
private theorem primes1006103 : known1006103.Forall Nat.Prime :=
  ⟨p1012283491117, p1012303613687, p1012331785369, p1012339834789, p1012343859313, p1012363977949, p1012376056553, p1012380081239, p1012392155317, p1012416303719, p1012424353153, p1012472650867, p1012476675949⟩

private def rows1006103 : List Row :=
  [.composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 107, .composite 2,
   .witness 1012283491117 5 4, .composite 2, .composite 3, .composite 2, .composite 59,
   .composite 2, .composite 47, .composite 2, .composite 3, .composite 2,
   .witness 1012303613687 4 2, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 67, .composite 2, .composite 37, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 1012331785369 13 4,
   .composite 2, .composite 3, .composite 2, .witness 1012339834789 5 4, .composite 2,
   .witness 1012343859313 11 4, .composite 2, .composite 3, .composite 2, .composite 43,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 1012363977949 17 10, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 1012376056553 2 4, .composite 2, .witness 1012380081239 4 2, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 1012392155317 5 4,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 1012416303719 4 2, .composite 2, .composite 3, .composite 2,
   .witness 1012424353153 11 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 163, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 103,
   .composite 2, .composite 3, .composite 2, .composite 131, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .witness 1012472650867 10 7,
   .composite 2, .witness 1012476675949 5 4, .composite 2, .composite 3, .composite 2,
   .composite 47, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2]

private theorem checked1006103 : adjacentBlockCheck known1006103 1006103 rows1006103 = true := by decide +kernel
private theorem block1006103 (m : ℕ) (low : 1006103 ≤ m) (high : m < 1006231)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1006103 primes1006103 1006103 rows1006103 checked1006103 m low high prime

private def known1006231 : List ℕ := [1012500825341, 1012512900143, 1012520949911, 1012537049999, 1012545099997, 1012573275193, 1012597419077, 1012641702593, 1012645727629, 1012653778237, 1012657803403, 1012702081541, 1012706106887, 1012714157557, 1012718182913, 1012742335193]
private theorem primes1006231 : known1006231.Forall Nat.Prime :=
  ⟨p1012500825341, p1012512900143, p1012520949911, p1012537049999, p1012545099997, p1012573275193, p1012597419077, p1012641702593, p1012645727629, p1012653778237, p1012657803403, p1012702081541, p1012706106887, p1012714157557, p1012718182913, p1012742335193⟩

private def rows1006231 : List Row :=
  [.witness 1012500825341 7 4, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1012512900143 4 5, .composite 2, .composite 3, .composite 2,
   .witness 1012520949911 4 7, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .witness 1012537049999 4 2, .composite 2,
   .composite 3, .composite 2, .witness 1012545099997 5 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 281, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1012573275193 11 4, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 359, .composite 2, .witness 1012597419077 20 2, .composite 2,
   .composite 3, .composite 2, .composite 71, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 37, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .witness 1012641702593 2 4, .composite 2, .witness 1012645727629 7 7, .composite 2, .composite 3,
   .composite 2, .witness 1012653778237 5 4, .composite 2, .witness 1012657803403 10 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .composite 593, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 1012702081541 7 4, .composite 2, .witness 1012706106887 4 2, .composite 2, .composite 3,
   .composite 2, .witness 1012714157557 5 4, .composite 2, .witness 1012718182913 2 4, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .witness 1012742335193 2 4, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2]

private theorem checked1006231 : adjacentBlockCheck known1006231 1006231 rows1006231 = true := by decide +kernel
private theorem block1006231 (m : ℕ) (low : 1006231 ≤ m) (high : m < 1006359)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1006231 primes1006231 1006231 rows1006231 checked1006231 m low high prime

private def known1006359 : List ℕ := [1012762461881, 1012774538687, 1012822844827, 1012826870423, 1012907383393, 1012923486461, 1012967770307, 1012979847953, 1012983873833]
private theorem primes1006359 : known1006359.Forall Nat.Prime :=
  ⟨p1012762461881, p1012774538687, p1012822844827, p1012826870423, p1012907383393, p1012923486461, p1012967770307, p1012979847953, p1012983873833⟩

private def rows1006359 : List Row :=
  [.composite 3, .composite 2, .witness 1012762461881 2 8, .composite 2, .composite 37,
   .composite 2, .composite 3, .composite 2, .witness 1012774538687 4 2, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 79, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 29, .composite 2,
   .composite 3, .composite 2, .witness 1012822844827 10 2, .composite 2, .witness 1012826870423 4 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 223, .composite 2, .composite 3, .composite 2, .composite 353,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 733, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 41, .composite 2,
   .composite 239, .composite 2, .composite 3, .composite 2, .witness 1012907383393 11 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 1012923486461 7 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .composite 827, .composite 2, .composite 3, .composite 2, .witness 1012967770307 10 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 1012979847953 2 4, .composite 2, .witness 1012983873833 2 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 499,
   .composite 2, .composite 3, .composite 2]

private theorem checked1006359 : adjacentBlockCheck known1006359 1006359 rows1006359 = true := by decide +kernel
private theorem block1006359 (m : ℕ) (low : 1006359 ≤ m) (high : m < 1006487)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1006359 primes1006359 1006359 rows1006359 checked1006359 m low high prime

private def known1006487 : List ℕ := [1013028158881, 1013056339453, 1013068419149, 1013104653907, 1013128810669, 1013136863201, 1013161020461, 1013209335863, 1013221414913, 1013261678857, 1013269731707]
private theorem primes1006487 : known1006487.Forall Nat.Prime :=
  ⟨p1013028158881, p1013056339453, p1013068419149, p1013104653907, p1013128810669, p1013136863201, p1013161020461, p1013209335863, p1013221414913, p1013261678857, p1013269731707⟩

private def rows1006487 : List Row :=
  [.composite 19, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .witness 1013028158881 2 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 43,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 1013056339453 17 2, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .witness 1013068419149 7 4, .composite 2, .composite 3, .composite 2,
   .composite 179, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 823, .composite 2, .witness 1013104653907 10 2,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 67,
   .composite 2, .witness 1013128810669 7 7, .composite 2, .composite 3, .composite 2,
   .witness 1013136863201 2 4, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 1013161020461 7 4, .composite 2, .composite 29,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 71, .composite 2, .composite 3, .composite 2, .composite 331,
   .composite 2, .composite 787, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 1013209335863 4 5, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 1013221414913 2 4, .composite 2, .composite 41,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 73, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 1013261678857 2 5, .composite 2, .composite 3,
   .composite 2, .witness 1013269731707 10 4, .composite 2]

private theorem checked1006487 : adjacentBlockCheck known1006487 1006487 rows1006487 = true := by decide +kernel
private theorem block1006487 (m : ℕ) (low : 1006487 ≤ m) (high : m < 1006615)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1006487 primes1006487 1006487 rows1006487 checked1006487 m low high prime

private def known1006615 : List ℕ := [1013309992501, 1013318049761, 1013346235361, 1013467037509, 1013487171817, 1013523414119]
private theorem primes1006615 : known1006615.Forall Nat.Prime :=
  ⟨p1013309992501, p1013318049761, p1013346235361, p1013467037509, p1013487171817, p1013523414119⟩

private def rows1006615 : List Row :=
  [.composite 5, .composite 2, .composite 3, .composite 2, .composite 29,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 439, .composite 2, .composite 3,
   .composite 2, .composite 283, .composite 2, .witness 1013309992501 19 4, .composite 2,
   .composite 3, .composite 2, .witness 1013318049761 2 4, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 1013346235361 2 8, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 241, .composite 2, .composite 3,
   .composite 2, .composite 947, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 101, .composite 2, .composite 257,
   .composite 2, .composite 3, .composite 2, .composite 41, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 89,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 47, .composite 2,
   .composite 3, .composite 2, .composite 79, .composite 2, .composite 677,
   .composite 2, .composite 3, .composite 2, .composite 661, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .witness 1013467037509 5 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 59, .composite 2, .composite 3,
   .composite 2, .witness 1013487171817 2 5, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 373, .composite 2, .composite 127,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 1013523414119 4 2,
   .composite 2, .composite 199, .composite 2]

private theorem checked1006615 : adjacentBlockCheck known1006615 1006615 rows1006615 = true := by decide +kernel
private theorem block1006615 (m : ℕ) (low : 1006615 ≤ m) (high : m < 1006743)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1006615 primes1006615 1006615 rows1006615 checked1006615 m low high prime

private def known1006743 : List ℕ := [1013547575947, 1013583819359, 1013607981959, 1013612008993, 1013644226393, 1013740881407, 1013752963513, 1013769073309]
private theorem primes1006743 : known1006743.Forall Nat.Prime :=
  ⟨p1013547575947, p1013583819359, p1013607981959, p1013612008993, p1013644226393, p1013740881407, p1013752963513, p1013769073309⟩

private def rows1006743 : List Row :=
  [.composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 1013547575947 10 2, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 97, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 1013583819359 4 2, .composite 2, .composite 457, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 139,
   .composite 2, .composite 3, .composite 2, .witness 1013607981959 4 2, .composite 2,
   .witness 1013612008993 11 4, .composite 2, .composite 3, .composite 2, .composite 31,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 29, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 1013644226393 2 4, .composite 2, .composite 541, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 37,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 137, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 281, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 167, .composite 2, .composite 3, .composite 2, .witness 1013740881407 4 2,
   .composite 2, .composite 31, .composite 2, .composite 3, .composite 2,
   .witness 1013752963513 11 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 1013769073309 5 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2]

private theorem checked1006743 : adjacentBlockCheck known1006743 1006743 rows1006743 = true := by decide +kernel
private theorem block1006743 (m : ℕ) (low : 1006743 ≤ m) (high : m < 1006871)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1006743 primes1006743 1006743 rows1006743 checked1006743 m low high prime

private def known1006871 : List ℕ := [1013801293117, 1013805320621, 1013813375681, 1013829485873, 1013841568601, 1013914066393, 1013922121907, 1013946288547, 1013986566917, 1014006706397, 1014022818167, 1014030874061]
private theorem primes1006871 : known1006871.Forall Nat.Prime :=
  ⟨p1013801293117, p1013805320621, p1013813375681, p1013829485873, p1013841568601, p1013914066393, p1013922121907, p1013946288547, p1013986566917, p1014006706397, p1014022818167, p1014030874061⟩

private def rows1006871 : List Row :=
  [.composite 23, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 1013801293117 5 4, .composite 2, .witness 1013805320621 7 4, .composite 2,
   .composite 3, .composite 2, .witness 1013813375681 2 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .witness 1013829485873 2 4, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1013841568601 2 4, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 181, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 29, .composite 2,
   .composite 3, .composite 2, .composite 229, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 41, .composite 2,
   .composite 313, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 43, .composite 2, .witness 1013914066393 11 4, .composite 2, .composite 3,
   .composite 2, .witness 1013922121907 10 4, .composite 2, .composite 443, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 1013946288547 10 2, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .witness 1013986566917 8 5, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 1014006706397 8 5, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1014022818167 4 2, .composite 2, .composite 3, .composite 2,
   .witness 1014030874061 7 4, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 131, .composite 2]

private theorem checked1006871 : adjacentBlockCheck known1006871 1006871 rows1006871 = true := by decide +kernel
private theorem block1006871 (m : ℕ) (low : 1006871 ≤ m) (high : m < 1006999)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1006871 primes1006871 1006871 rows1006871 checked1006871 m low high prime

private def known1006999 : List ℕ := [1014091294429, 1014095322521, 1014143660039, 1014167829473, 1014212140321, 1014228253901, 1014248395739, 1014284651449, 1014288679717]
private theorem primes1006999 : known1006999.Forall Nat.Prime :=
  ⟨p1014091294429, p1014095322521, p1014143660039, p1014167829473, p1014212140321, p1014228253901, p1014248395739, p1014284651449, p1014288679717⟩

private def rows1006999 : List Row :=
  [.composite 7, .composite 2, .composite 3, .composite 2, .composite 379,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .composite 641, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .witness 1014091294429 5 4, .composite 2, .witness 1014095322521 2 4,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 173,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 1014143660039 4 7, .composite 2,
   .composite 3, .composite 2, .composite 109, .composite 2, .composite 53,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .witness 1014167829473 2 4, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 67, .composite 2,
   .composite 3, .composite 2, .witness 1014212140321 13 4, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 137, .composite 2,
   .witness 1014228253901 7 4, .composite 2, .composite 3, .composite 2, .composite 521,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 1014248395739 10 4, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 449, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 619,
   .composite 2, .composite 3, .composite 2, .witness 1014284651449 13 4, .composite 2,
   .witness 1014288679717 5 8, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 5, .composite 2]

private theorem checked1006999 : adjacentBlockCheck known1006999 1006999 rows1006999 = true := by decide +kernel
private theorem block1006999 (m : ℕ) (low : 1006999 ≤ m) (high : m < 1007127)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1006999 primes1006999 1006999 rows1006999 checked1006999 m low high prime

private def known1007127 : List ℕ := [1014308822633, 1014324936749, 1014373279681, 1014397451867, 1014409538039, 1014457883029, 1014514287121, 1014538461037, 1014550547977]
private theorem primes1007127 : known1007127.Forall Nat.Prime :=
  ⟨p1014308822633, p1014324936749, p1014373279681, p1014397451867, p1014409538039, p1014457883029, p1014514287121, p1014538461037, p1014550547977⟩

private def rows1007127 : List Row :=
  [.composite 3, .composite 2, .witness 1014308822633 2 4, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 1014324936749 7 4, .composite 2, .composite 3, .composite 2, .composite 29,
   .composite 2, .composite 191, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 31, .composite 2, .witness 1014373279681 13 4,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .witness 1014397451867 10 4, .composite 2, .composite 3, .composite 2,
   .composite 37, .composite 2, .witness 1014409538039 4 2, .composite 2, .composite 3,
   .composite 2, .composite 257, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 43, .composite 2, .composite 107,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 283, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .witness 1014457883029 7 7, .composite 2, .composite 3, .composite 2,
   .composite 563, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 89, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 773, .composite 2, .composite 31,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .witness 1014514287121 13 4,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .witness 1014538461037 5 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 1014550547977 2 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2]

private theorem checked1007127 : adjacentBlockCheck known1007127 1007127 rows1007127 = true := by decide +kernel
private theorem block1007127 (m : ℕ) (low : 1007127 ≤ m) (high : m < 1007255)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1007127 primes1007127 1007127 rows1007127 checked1007127 m low high prime

private def known1007255 : List ℕ := [1014647246021, 1014651275399, 1014671421473, 1014687538049, 1014731860859, 1014760066601, 1014772151803, 1014816477541]
private theorem primes1007255 : known1007255.Forall Nat.Prime :=
  ⟨p1014647246021, p1014651275399, p1014671421473, p1014687538049, p1014731860859, p1014760066601, p1014772151803, p1014816477541⟩

private def rows1007255 : List Row :=
  [.composite 5, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .composite 197, .composite 2, .composite 251, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 109,
   .composite 2, .composite 3, .composite 2, .composite 101, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 977, .composite 2, .composite 3,
   .composite 2, .composite 223, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 1014647246021 8 7, .composite 2, .witness 1014651275399 4 2,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 1014671421473 2 4,
   .composite 2, .composite 509, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 1014687538049 2 8, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 73, .composite 2, .composite 41,
   .composite 2, .composite 3, .composite 2, .composite 139, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 1014731860859 10 4,
   .composite 2, .composite 347, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 47, .composite 2, .witness 1014760066601 2 4, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .witness 1014772151803 10 10,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 53, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 1014816477541 17 5, .composite 2]

private theorem checked1007255 : adjacentBlockCheck known1007255 1007255 rows1007255 = true := by decide +kernel
private theorem block1007255 (m : ℕ) (low : 1007255 ≤ m) (high : m < 1007383)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1007255 primes1007255 1007255 rows1007255 checked1007255 m low high prime

private def known1007383 : List ℕ := [1014828567589, 1014856756651, 1014889011881, 1014913189861, 1014937368311, 1014973636669, 1014989755079, 1015021995287, 1015050204997]
private theorem primes1007383 : known1007383.Forall Nat.Prime :=
  ⟨p1014828567589, p1014856756651, p1014889011881, p1014913189861, p1014937368311, p1014973636669, p1014989755079, p1015021995287, p1015050204997⟩

private def rows1007383 : List Row :=
  [.composite 13, .composite 2, .composite 3, .composite 2, .witness 1014828567589 7 7,
   .composite 2, .composite 149, .composite 2, .composite 3, .composite 2,
   .composite 853, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .witness 1014856756651 22 8, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 31,
   .composite 2, .composite 3, .composite 2, .composite 41, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .witness 1014889011881 2 4,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 1014913189861 7 7, .composite 2, .composite 29, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .witness 1014937368311 4 7, .composite 2,
   .composite 103, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 277, .composite 2, .composite 3, .composite 2,
   .composite 421, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 1014973636669 5 4, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 1014989755079 16 5,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 37, .composite 2, .composite 3, .composite 2, .composite 53,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .witness 1015021995287 4 2, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 127, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 1015050204997 5 4,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 593,
   .composite 2, .composite 503, .composite 2]

private theorem checked1007383 : adjacentBlockCheck known1007383 1007383 rows1007383 = true := by decide +kernel
private theorem block1007383 (m : ℕ) (low : 1007383 ≤ m) (high : m < 1007511)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1007383 primes1007383 1007383 rows1007383 checked1007383 m low high prime

private def known1007511 : List ℕ := [1015094535359, 1015110655717, 1015154987377, 1015171108153, 1015251714221, 1015255744793, 1015275896837]
private theorem primes1007511 : known1007511.Forall Nat.Prime :=
  ⟨p1015094535359, p1015110655717, p1015154987377, p1015171108153, p1015251714221, p1015255744793, p1015275896837⟩

private def rows1007511 : List Row :=
  [.composite 3, .composite 2, .composite 13, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 1015094535359 4 2, .composite 2,
   .composite 131, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1015110655717 5 4, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 43, .composite 2, .composite 3,
   .composite 2, .composite 61, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 59, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 1015154987377 2 5, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1015171108153 11 4, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .composite 349, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 89, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 653, .composite 2,
   .composite 643, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 31, .composite 2, .composite 3,
   .composite 2, .witness 1015251714221 8 7, .composite 2, .witness 1015255744793 2 4, .composite 2,
   .composite 3, .composite 2, .composite 487, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 1015275896837 8 5, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 37, .composite 2, .composite 151, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked1007511 : adjacentBlockCheck known1007511 1007511 rows1007511 = true := by decide +kernel
private theorem block1007511 (m : ℕ) (low : 1007511 ≤ m) (high : m < 1007639)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1007511 primes1007511 1007511 rows1007511 checked1007511 m low high prime

theorem group1003543 (m : ℕ) (low : 1003543 ≤ m) (high : m < 1007639)
    (prime : m.Prime) : AdjacentRepresented m := by
  by_cases h1005591 : m < 1005591
  ·
    by_cases h1004567 : m < 1004567
    ·
      by_cases h1004055 : m < 1004055
      ·
        by_cases h1003799 : m < 1003799
        ·
          by_cases h1003671 : m < 1003671
          ·
            exact block1003543 m low h1003671 prime
          ·
            exact block1003671 m (Nat.le_of_not_gt h1003671) h1003799 prime
        ·
          by_cases h1003927 : m < 1003927
          ·
            exact block1003799 m (Nat.le_of_not_gt h1003799) h1003927 prime
          ·
            exact block1003927 m (Nat.le_of_not_gt h1003927) h1004055 prime
      ·
        by_cases h1004311 : m < 1004311
        ·
          by_cases h1004183 : m < 1004183
          ·
            exact block1004055 m (Nat.le_of_not_gt h1004055) h1004183 prime
          ·
            exact block1004183 m (Nat.le_of_not_gt h1004183) h1004311 prime
        ·
          by_cases h1004439 : m < 1004439
          ·
            exact block1004311 m (Nat.le_of_not_gt h1004311) h1004439 prime
          ·
            exact block1004439 m (Nat.le_of_not_gt h1004439) h1004567 prime
    ·
      by_cases h1005079 : m < 1005079
      ·
        by_cases h1004823 : m < 1004823
        ·
          by_cases h1004695 : m < 1004695
          ·
            exact block1004567 m (Nat.le_of_not_gt h1004567) h1004695 prime
          ·
            exact block1004695 m (Nat.le_of_not_gt h1004695) h1004823 prime
        ·
          by_cases h1004951 : m < 1004951
          ·
            exact block1004823 m (Nat.le_of_not_gt h1004823) h1004951 prime
          ·
            exact block1004951 m (Nat.le_of_not_gt h1004951) h1005079 prime
      ·
        by_cases h1005335 : m < 1005335
        ·
          by_cases h1005207 : m < 1005207
          ·
            exact block1005079 m (Nat.le_of_not_gt h1005079) h1005207 prime
          ·
            exact block1005207 m (Nat.le_of_not_gt h1005207) h1005335 prime
        ·
          by_cases h1005463 : m < 1005463
          ·
            exact block1005335 m (Nat.le_of_not_gt h1005335) h1005463 prime
          ·
            exact block1005463 m (Nat.le_of_not_gt h1005463) h1005591 prime
  ·
    by_cases h1006615 : m < 1006615
    ·
      by_cases h1006103 : m < 1006103
      ·
        by_cases h1005847 : m < 1005847
        ·
          by_cases h1005719 : m < 1005719
          ·
            exact block1005591 m (Nat.le_of_not_gt h1005591) h1005719 prime
          ·
            exact block1005719 m (Nat.le_of_not_gt h1005719) h1005847 prime
        ·
          by_cases h1005975 : m < 1005975
          ·
            exact block1005847 m (Nat.le_of_not_gt h1005847) h1005975 prime
          ·
            exact block1005975 m (Nat.le_of_not_gt h1005975) h1006103 prime
      ·
        by_cases h1006359 : m < 1006359
        ·
          by_cases h1006231 : m < 1006231
          ·
            exact block1006103 m (Nat.le_of_not_gt h1006103) h1006231 prime
          ·
            exact block1006231 m (Nat.le_of_not_gt h1006231) h1006359 prime
        ·
          by_cases h1006487 : m < 1006487
          ·
            exact block1006359 m (Nat.le_of_not_gt h1006359) h1006487 prime
          ·
            exact block1006487 m (Nat.le_of_not_gt h1006487) h1006615 prime
    ·
      by_cases h1007127 : m < 1007127
      ·
        by_cases h1006871 : m < 1006871
        ·
          by_cases h1006743 : m < 1006743
          ·
            exact block1006615 m (Nat.le_of_not_gt h1006615) h1006743 prime
          ·
            exact block1006743 m (Nat.le_of_not_gt h1006743) h1006871 prime
        ·
          by_cases h1006999 : m < 1006999
          ·
            exact block1006871 m (Nat.le_of_not_gt h1006871) h1006999 prime
          ·
            exact block1006999 m (Nat.le_of_not_gt h1006999) h1007127 prime
      ·
        by_cases h1007383 : m < 1007383
        ·
          by_cases h1007255 : m < 1007255
          ·
            exact block1007127 m (Nat.le_of_not_gt h1007127) h1007255 prime
          ·
            exact block1007255 m (Nat.le_of_not_gt h1007255) h1007383 prime
        ·
          by_cases h1007511 : m < 1007511
          ·
            exact block1007383 m (Nat.le_of_not_gt h1007383) h1007511 prime
          ·
            exact block1007511 m (Nat.le_of_not_gt h1007511) high prime


end AdjacentData
end SunA154258.SquareCertificate
