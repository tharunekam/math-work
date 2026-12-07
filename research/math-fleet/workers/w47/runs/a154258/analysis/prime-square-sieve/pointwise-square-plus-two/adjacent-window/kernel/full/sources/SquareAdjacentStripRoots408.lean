import AdjacentCertificate
import SquareAdjacentStripPrimesD02S125
import SquareAdjacentStripPrimesD03S193
import SquareAdjacentStripPrimesD04S123
import SquareAdjacentStripPrimesD05S045
import SquareAdjacentStripPrimesD06S011

namespace SunA154258.SquareCertificate
namespace AdjacentData

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private def known1671191 : List ℕ := [2792879358473, 2792906097593, 2792939521661, 2792946206509, 2792986315727, 2792999685467, 2793166810717, 2793206921509, 2793280458713]
private theorem primes1671191 : known1671191.Forall Nat.Prime :=
  ⟨p2792879358473, p2792906097593, p2792939521661, p2792946206509, p2792986315727, p2792999685467, p2793166810717, p2793206921509, p2793280458713⟩

private def rows1671191 : List Row :=
  [.witness 2792879358473 2 4, .composite 2, .composite 127, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .witness 2792906097593 2 4, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 2792939521661 7 4, .composite 2,
   .witness 2792946206509 5 4, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 61, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .witness 2792986315727 4 2, .composite 2, .composite 3,
   .composite 2, .witness 2792999685467 10 4, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 107, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 163, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 101, .composite 2, .composite 3, .composite 2,
   .composite 1031, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 71, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 2793166810717 5 4, .composite 2, .composite 3, .composite 2,
   .composite 43, .composite 2, .composite 41, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .witness 2793206921509 5 4, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 683, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .witness 2793280458713 2 4, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 571, .composite 2]

private theorem checked1671191 : adjacentBlockCheck known1671191 1671191 rows1671191 = true := by decide +kernel
private theorem block1671191 (m : ℕ) (low : 1671191 ≤ m) (high : m < 1671319)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1671191 primes1671191 1671191 rows1671191 checked1671191 m low high prime

private def known1671319 : List ℕ := [2793367366897, 2793387423571, 2793400794347, 2793407479361, 2793440906437, 2793507761587, 2793648159187, 2793681587699, 2793701644961, 2793721702237]
private theorem primes1671319 : known1671319.Forall Nat.Prime :=
  ⟨p2793367366897, p2793387423571, p2793400794347, p2793407479361, p2793440906437, p2793507761587, p2793648159187, p2793681587699, p2793701644961, p2793721702237⟩

private def rows1671319 : List Row :=
  [.composite 13, .composite 2, .composite 3, .composite 2, .composite 179,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 89, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 2793367366897 13 8, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 2793387423571 10 5,
   .composite 2, .composite 3, .composite 2, .witness 2793400794347 10 4, .composite 2,
   .witness 2793407479361 2 8, .composite 2, .composite 3, .composite 2, .composite 173,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 2793440906437 5 8, .composite 2, .composite 349, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 43, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 1021, .composite 2,
   .witness 2793507761587 10 2, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 419, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 37, .composite 2, .composite 79,
   .composite 2, .composite 3, .composite 2, .composite 97, .composite 2,
   .composite 251, .composite 2, .composite 3, .composite 2, .composite 373,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 151, .composite 2, .witness 2793648159187 10 2, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .witness 2793681587699 10 4, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .witness 2793701644961 2 4, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 2793721702237 5 4,
   .composite 2, .composite 5, .composite 2]

private theorem checked1671319 : adjacentBlockCheck known1671319 1671319 rows1671319 = true := by decide +kernel
private theorem block1671319 (m : ℕ) (low : 1671319 ≤ m) (high : m < 1671447)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1671319 primes1671319 1671319 rows1671319 checked1671319 m low high prime

private def known1671447 : List ℕ := [2793748445347, 2793788560357, 2793888848987, 2793902220931, 2793949022941, 2793969081287, 2793982453219]
private theorem primes1671447 : known1671447.Forall Nat.Prime :=
  ⟨p2793748445347, p2793788560357, p2793888848987, p2793902220931, p2793949022941, p2793969081287, p2793982453219⟩

private def rows1671447 : List Row :=
  [.composite 3, .composite 2, .composite 13, .composite 2, .witness 2793748445347 10 2,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .witness 2793788560357 5 4, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 503, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .witness 2793888848987 10 4, .composite 2, .composite 3, .composite 2,
   .witness 2793902220931 10 5, .composite 2, .composite 347, .composite 2, .composite 3,
   .composite 2, .composite 167, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 2793949022941 7 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 2793969081287 4 2, .composite 2, .composite 3, .composite 2, .witness 2793982453219 10 7,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 41, .composite 2, .composite 3,
   .composite 2, .composite 389, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 43, .composite 2, .composite 317,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 563, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 557, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 577, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2]

private theorem checked1671447 : adjacentBlockCheck known1671447 1671447 rows1671447 = true := by decide +kernel
private theorem block1671447 (m : ℕ) (low : 1671447 ≤ m) (high : m < 1671575)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1671447 primes1671447 1671447 rows1671447 checked1671447 m low high prime

private def known1671575 : List ℕ := [2794169666927, 2794183039391, 2794243216613, 2794310081099, 2794343513639, 2794383632861, 2794390319429, 2794483932179, 2794510679029, 2794544108101]
private theorem primes1671575 : known1671575.Forall Nat.Prime :=
  ⟨p2794169666927, p2794183039391, p2794243216613, p2794310081099, p2794343513639, p2794383632861, p2794390319429, p2794483932179, p2794510679029, p2794544108101⟩

private def rows1671575 : List Row :=
  [.composite 5, .composite 2, .witness 2794169666927 4 2, .composite 2, .composite 3,
   .composite 2, .witness 2794183039391 4 7, .composite 2, .composite 61, .composite 2,
   .composite 3, .composite 2, .composite 103, .composite 2, .composite 29,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 2794243216613 8 7,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 41, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .witness 2794310081099 10 4,
   .composite 2, .composite 3, .composite 2, .composite 37, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 2794343513639 4 2,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .witness 2794383632861 7 4, .composite 2, .witness 2794390319429 7 4, .composite 2,
   .composite 3, .composite 2, .composite 29, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 1279, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 593, .composite 2, .composite 3,
   .composite 2, .witness 2794483932179 10 4, .composite 2, .composite 53, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 2794510679029 5 4,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 2794544108101 17 10,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 37, .composite 2, .composite 3,
   .composite 2, .composite 127, .composite 2]

private theorem checked1671575 : adjacentBlockCheck known1671575 1671575 rows1671575 = true := by decide +kernel
private theorem block1671575 (m : ℕ) (low : 1671575 ≤ m) (high : m < 1671703)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1671575 primes1671575 1671575 rows1671575 checked1671575 m low high prime

private def known1671703 : List ℕ := [2794604293829, 2794624354199, 2794671162467, 2794684536341, 2794711284119, 2794771463971, 2794851711917]
private theorem primes1671703 : known1671703.Forall Nat.Prime :=
  ⟨p2794604293829, p2794624354199, p2794671162467, p2794684536341, p2794711284119, p2794771463971, p2794851711917⟩

private def rows1671703 : List Row :=
  [.composite 11, .composite 2, .composite 3, .composite 2, .witness 2794604293829 7 4,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .witness 2794624354199 4 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 151, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 2794671162467 10 4,
   .composite 2, .composite 3, .composite 2, .witness 2794684536341 7 4, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 31,
   .composite 2, .witness 2794711284119 4 2, .composite 2, .composite 3, .composite 2,
   .composite 47, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 1283, .composite 2, .composite 1039, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 2794771463971 10 10,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 397,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 73, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 53, .composite 2, .witness 2794851711917 8 5, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 103, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 31, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 599, .composite 2, .composite 137, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 29, .composite 2,
   .composite 191, .composite 2, .composite 3, .composite 2, .composite 61,
   .composite 2, .composite 19, .composite 2]

private theorem checked1671703 : adjacentBlockCheck known1671703 1671703 rows1671703 = true := by decide +kernel
private theorem block1671703 (m : ℕ) (low : 1671703 ≤ m) (high : m < 1671831)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1671703 primes1671703 1671703 rows1671703 checked1671703 m low high prime

private def known1671831 : List ℕ := [2795273016553, 2795386707479, 2795406770801]
private theorem primes1671831 : known1671831.Forall Nat.Prime :=
  ⟨p2795273016553, p2795386707479, p2795406770801⟩

private def rows1671831 : List Row :=
  [.composite 3, .composite 2, .composite 1289, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 1223, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .composite 67, .composite 2, .composite 101, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 359, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 83, .composite 2,
   .composite 487, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 79, .composite 2, .composite 3, .composite 2,
   .composite 331, .composite 2, .composite 43, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 521, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 2795273016553 11 4, .composite 2, .composite 3, .composite 2,
   .composite 251, .composite 2, .composite 1009, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 37, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 47, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 29, .composite 2, .composite 3, .composite 2,
   .witness 2795386707479 4 2, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 2795406770801 2 4, .composite 2, .composite 61, .composite 2,
   .composite 3, .composite 2, .composite 131, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked1671831 : adjacentBlockCheck known1671831 1671831 rows1671831 = true := by decide +kernel
private theorem block1671831 (m : ℕ) (low : 1671831 ≤ m) (high : m < 1671959)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1671831 primes1671831 1671831 rows1671831 checked1671831 m low high prime

private def known1671959 : List ℕ := [2795453585443, 2795507088509, 2795527152049, 2795573968001, 2795594031913, 2795614096061, 2795707729343, 2795754546581, 2795794675943, 2795848182233, 2795854870559]
private theorem primes1671959 : known1671959.Forall Nat.Prime :=
  ⟨p2795453585443, p2795507088509, p2795527152049, p2795573968001, p2795594031913, p2795614096061, p2795707729343, p2795754546581, p2795794675943, p2795848182233, p2795854870559⟩

private def rows1671959 : List Row :=
  [.composite 193, .composite 2, .witness 2795453585443 10 5, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 733,
   .composite 2, .composite 3, .composite 2, .witness 2795507088509 7 4, .composite 2,
   .composite 71, .composite 2, .composite 3, .composite 2, .witness 2795527152049 13 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 53, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 2795573968001 2 4, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .witness 2795594031913 11 4,
   .composite 2, .composite 3, .composite 2, .composite 857, .composite 2,
   .witness 2795614096061 7 4, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .witness 2795707729343 4 5, .composite 2,
   .composite 179, .composite 2, .composite 3, .composite 2, .composite 89,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 1129, .composite 2, .witness 2795754546581 7 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 113, .composite 2, .witness 2795794675943 4 5,
   .composite 2, .composite 3, .composite 2, .composite 37, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 2795848182233 2 4, .composite 2, .witness 2795854870559 4 2, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2]

private theorem checked1671959 : adjacentBlockCheck known1671959 1671959 rows1671959 = true := by decide +kernel
private theorem block1671959 (m : ℕ) (low : 1671959 ≤ m) (high : m < 1672087)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1671959 primes1671959 1671959 rows1671959 checked1671959 m low high prime

private def known1672087 : List ℕ := [2795874935473, 2795888311787, 2795975261627, 2796015392113, 2796249495581]
private theorem primes1672087 : known1672087.Forall Nat.Prime :=
  ⟨p2795874935473, p2795888311787, p2795975261627, p2796015392113, p2796249495581⟩

private def rows1672087 : List Row :=
  [.witness 2795874935473 11 4, .composite 2, .composite 3, .composite 2, .witness 2795888311787 10 8,
   .composite 2, .composite 829, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 31, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 2795975261627 10 4, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .composite 839, .composite 2, .witness 2796015392113 11 8, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 37,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 1123, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 941, .composite 2, .composite 373, .composite 2, .composite 3,
   .composite 2, .composite 457, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 97, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 479, .composite 2, .composite 3,
   .composite 2, .composite 61, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 2796249495581 7 4, .composite 2, .composite 83,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 157, .composite 2, .composite 3, .composite 2, .composite 73,
   .composite 2, .composite 47, .composite 2]

private theorem checked1672087 : adjacentBlockCheck known1672087 1672087 rows1672087 = true := by decide +kernel
private theorem block1672087 (m : ℕ) (low : 1672087 ≤ m) (high : m < 1672215)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1672087 primes1672087 1672087 rows1672087 checked1672087 m low high prime

private def known1672215 : List ℕ := [2796316383907, 2796396650953, 2796490297439, 2796590634107, 2796690955411, 2796711041567, 2796717730867]
private theorem primes1672215 : known1672215.Forall Nat.Prime :=
  ⟨p2796316383907, p2796396650953, p2796490297439, p2796590634107, p2796690955411, p2796711041567, p2796717730867⟩

private def rows1672215 : List Row :=
  [.composite 3, .composite 2, .composite 163, .composite 2, .witness 2796316383907 10 2,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 233, .composite 2, .witness 2796396650953 11 4, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 277,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 181,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 41, .composite 2, .composite 3,
   .composite 2, .witness 2796490297439 4 2, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 223, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 239, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 37,
   .composite 2, .composite 569, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .witness 2796590634107 10 8, .composite 2, .composite 107, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 53,
   .composite 2, .composite 3, .composite 2, .composite 43, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 467, .composite 2, .composite 3,
   .composite 2, .witness 2796690955411 22 8, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .witness 2796711041567 4 2, .composite 2, .witness 2796717730867 10 2,
   .composite 2, .composite 3, .composite 2]

private theorem checked1672215 : adjacentBlockCheck known1672215 1672215 rows1672215 = true := by decide +kernel
private theorem block1672215 (m : ℕ) (low : 1672215 ≤ m) (high : m < 1672343)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1672215 primes1672215 1672215 rows1672215 checked1672215 m low high prime

private def known1672343 : List ℕ := [2796851519587, 2796858209107, 2796898346371, 2796992000797, 2796998690917, 2797058898457, 2797099036987, 2797112416771, 2797152555793]
private theorem primes1672343 : known1672343.Forall Nat.Prime :=
  ⟨p2796851519587, p2796858209107, p2796898346371, p2796992000797, p2796998690917, p2797058898457, p2797099036987, p2797112416771, p2797152555793⟩

private def rows1672343 : List Row :=
  [.composite 29, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 79, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 31,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 83,
   .composite 2, .composite 641, .composite 2, .composite 3, .composite 2,
   .composite 269, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 2796851519587 10 2, .composite 2, .witness 2796858209107 10 2, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 67,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 2796898346371 10 5, .composite 2, .composite 3, .composite 2, .composite 179,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 1151, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 263,
   .composite 2, .composite 3, .composite 2, .witness 2796992000797 5 8, .composite 2,
   .witness 2796998690917 5 4, .composite 2, .composite 3, .composite 2, .composite 1033,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 877, .composite 2, .witness 2797058898457 2 5, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .witness 2797099036987 10 7, .composite 2, .composite 3, .composite 2, .witness 2797112416771 10 5,
   .composite 2, .composite 29, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 2797152555793 2 7, .composite 2]

private theorem checked1672343 : adjacentBlockCheck known1672343 1672343 rows1672343 = true := by decide +kernel
private theorem block1672343 (m : ℕ) (low : 1672343 ≤ m) (high : m < 1672471)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1672343 primes1672343 1672343 rows1672343 checked1672343 m low high prime

private def known1672471 : List ℕ := [2797159245169, 2797212763133, 2797252904947, 2797259594557, 2797279664953, 2797319805307, 2797333185503, 2797353255821, 2797420157393, 2797433537807]
private theorem primes1672471 : known1672471.Forall Nat.Prime :=
  ⟨p2797159245169, p2797212763133, p2797252904947, p2797259594557, p2797279664953, p2797319805307, p2797333185503, p2797353255821, p2797420157393, p2797433537807⟩

private def rows1672471 : List Row :=
  [.witness 2797159245169 13 8, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 31, .composite 2, .composite 1187, .composite 2, .composite 3,
   .composite 2, .witness 2797212763133 17 8, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 743, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 2797252904947 10 2, .composite 2,
   .witness 2797259594557 5 8, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 2797279664953 11 4, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 2797319805307 10 2, .composite 2,
   .composite 3, .composite 2, .witness 2797333185503 4 5, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 2797353255821 7 4, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 31, .composite 2, .composite 3,
   .composite 2, .composite 71, .composite 2, .witness 2797420157393 2 4, .composite 2,
   .composite 3, .composite 2, .witness 2797433537807 4 2, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 43, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 89, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 59, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 211, .composite 2]

private theorem checked1672471 : adjacentBlockCheck known1672471 1672471 rows1672471 = true := by decide +kernel
private theorem block1672471 (m : ℕ) (low : 1672471 ≤ m) (high : m < 1672599)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1672471 primes1672471 1672471 rows1672471 checked1672471 m low high prime

private def known1672599 : List ℕ := [2797600795607, 2797614175463, 2797620866879, 2797694462153, 2797714533767, 2797721224301, 2797761367579, 2797801511473]
private theorem primes1672599 : known1672599.Forall Nat.Prime :=
  ⟨p2797600795607, p2797614175463, p2797620866879, p2797694462153, p2797714533767, p2797721224301, p2797761367579, p2797801511473⟩

private def rows1672599 : List Row :=
  [.composite 3, .composite 2, .composite 7, .composite 2, .witness 2797600795607 4 2,
   .composite 2, .composite 3, .composite 2, .witness 2797614175463 16 2, .composite 2,
   .witness 2797620866879 4 2, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 181, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .witness 2797694462153 2 4, .composite 2, .composite 29,
   .composite 2, .composite 3, .composite 2, .witness 2797714533767 4 2, .composite 2,
   .witness 2797721224301 7 4, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .witness 2797761367579 10 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 101, .composite 2, .witness 2797801511473 11 4,
   .composite 2, .composite 3, .composite 2, .composite 31, .composite 2,
   .composite 1229, .composite 2, .composite 3, .composite 2, .composite 563,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 433, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 617, .composite 2,
   .composite 3, .composite 2, .composite 29, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 59, .composite 2, .composite 431, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 127, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2]

private theorem checked1672599 : adjacentBlockCheck known1672599 1672599 rows1672599 = true := by decide +kernel
private theorem block1672599 (m : ℕ) (low : 1672599 ≤ m) (high : m < 1672727)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1672599 primes1672599 1672599 rows1672599 checked1672599 m low high prime

private def known1672727 : List ℕ := [2798082525829, 2798095907993, 2798102598989, 2798162818417, 2798216347361, 2798256494393, 2798423776361]
private theorem primes1672727 : known1672727.Forall Nat.Prime :=
  ⟨p2798082525829, p2798095907993, p2798102598989, p2798162818417, p2798216347361, p2798256494393, p2798423776361⟩

private def rows1672727 : List Row :=
  [.composite 7, .composite 2, .composite 31, .composite 2, .composite 3,
   .composite 2, .composite 37, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 113, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 2798082525829 7 7, .composite 2, .composite 3, .composite 2, .witness 2798095907993 2 4,
   .composite 2, .witness 2798102598989 7 4, .composite 2, .composite 3, .composite 2,
   .composite 349, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 227, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 2798162818417 2 5,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 47, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 2798216347361 2 4, .composite 2, .composite 67, .composite 2, .composite 3,
   .composite 2, .composite 281, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 2798256494393 2 4, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 463, .composite 2, .composite 3,
   .composite 2, .composite 103, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 43, .composite 2, .composite 71,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 491, .composite 2, .composite 3, .composite 2, .composite 41,
   .composite 2, .composite 307, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .witness 2798423776361 2 8, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2]

private theorem checked1672727 : adjacentBlockCheck known1672727 1672727 rows1672727 = true := by decide +kernel
private theorem block1672727 (m : ℕ) (low : 1672727 ≤ m) (high : m < 1672855)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1672727 primes1672727 1672727 rows1672727 checked1672727 m low high prime

private def known1672855 : List ℕ := [2798463925141, 2798504074103, 2798557606309, 2798584372607, 2798597752777, 2798664672061, 2798684747321, 2798724897677, 2798758356577, 2798798507509, 2798805199367, 2798818583087]
private theorem primes1672855 : known1672855.Forall Nat.Prime :=
  ⟨p2798463925141, p2798504074103, p2798557606309, p2798584372607, p2798597752777, p2798664672061, p2798684747321, p2798724897677, p2798758356577, p2798798507509, p2798805199367, p2798818583087⟩

private def rows1672855 : List Row :=
  [.composite 5, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .witness 2798463925141 7 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 47, .composite 2, .witness 2798504074103 4 5, .composite 2,
   .composite 3, .composite 2, .composite 613, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 271, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 2798557606309 5 4,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 2798584372607 4 2, .composite 2, .composite 3,
   .composite 2, .witness 2798597752777 2 10, .composite 2, .composite 797, .composite 2,
   .composite 3, .composite 2, .composite 137, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .witness 2798664672061 7 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 2798684747321 2 4, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 89, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 2798724897677 8 5,
   .composite 2, .composite 3, .composite 2, .composite 263, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 2798758356577 2 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .witness 2798798507509 5 4, .composite 2, .witness 2798805199367 4 2, .composite 2,
   .composite 3, .composite 2, .witness 2798818583087 4 2, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 71, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 29, .composite 2]

private theorem checked1672855 : adjacentBlockCheck known1672855 1672855 rows1672855 = true := by decide +kernel
private theorem block1672855 (m : ℕ) (low : 1672855 ≤ m) (high : m < 1672983)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1672855 primes1672855 1672855 rows1672855 checked1672855 m low high prime

private def known1672983 : List ℕ := [2798925653977, 2798965806101, 2798985882281, 2799019342507, 2799106340713, 2799159878737, 2799166571021, 2799200032553, 2799260263777, 2799287033437]
private theorem primes1672983 : known1672983.Forall Nat.Prime :=
  ⟨p2798925653977, p2798965806101, p2798985882281, p2799019342507, p2799106340713, p2799159878737, p2799166571021, p2799200032553, p2799260263777, p2799287033437⟩

private def rows1672983 : List Row :=
  [.composite 3, .composite 2, .composite 5, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 661, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .witness 2798925653977 2 5, .composite 2, .composite 3, .composite 2,
   .composite 1153, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .witness 2798965806101 7 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 2798985882281 2 4,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .witness 2799019342507 10 7,
   .composite 2, .composite 37, .composite 2, .composite 3, .composite 2,
   .composite 971, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .composite 109, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 61,
   .composite 2, .composite 3, .composite 2, .composite 53, .composite 2,
   .witness 2799106340713 11 4, .composite 2, .composite 3, .composite 2, .composite 67,
   .composite 2, .composite 47, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 2799159878737 2 5, .composite 2, .witness 2799166571021 7 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 2799200032553 2 4, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 811, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 2799260263777 2 5, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 2799287033437 5 4,
   .composite 2, .composite 3, .composite 2]

private theorem checked1672983 : adjacentBlockCheck known1672983 1672983 rows1672983 = true := by decide +kernel
private theorem block1672983 (m : ℕ) (low : 1672983 ≤ m) (high : m < 1673111)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1672983 primes1672983 1672983 rows1672983 checked1672983 m low high prime

private def known1673111 : List ℕ := [2799367341557, 2799387420241, 2799487809667, 2799501195019, 2799527966029, 2799541351487, 2799621664669, 2799628357661, 2799722058167]
private theorem primes1673111 : known1673111.Forall Nat.Prime :=
  ⟨p2799367341557, p2799387420241, p2799487809667, p2799501195019, p2799527966029, p2799541351487, p2799621664669, p2799628357661, p2799722058167⟩

private def rows1673111 : List Row :=
  [.composite 11, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 193, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 929, .composite 2,
   .witness 2799367341557 17 4, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 2799387420241 11 8, .composite 2, .composite 3, .composite 2,
   .composite 79, .composite 2, .composite 139, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 157, .composite 2,
   .composite 3, .composite 2, .composite 47, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 2799487809667 10 7, .composite 2, .composite 3, .composite 2,
   .witness 2799501195019 10 7, .composite 2, .composite 43, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .witness 2799527966029 5 4, .composite 2,
   .composite 3, .composite 2, .witness 2799541351487 4 2, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 659, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 2799621664669 7 7, .composite 2, .witness 2799628357661 7 4, .composite 2,
   .composite 3, .composite 2, .composite 29, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 409, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 73, .composite 2, .composite 3,
   .composite 2, .witness 2799722058167 4 2, .composite 2]

private theorem checked1673111 : adjacentBlockCheck known1673111 1673111 rows1673111 = true := by decide +kernel
private theorem block1673111 (m : ℕ) (low : 1673111 ≤ m) (high : m < 1673239)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1673111 primes1673111 1673111 rows1673111 checked1673111 m low high prime

private def known1673239 : List ℕ := [2799762214397, 2799862611457, 2799869304941, 2799922850189, 2799989782267, 2800063408699]
private theorem primes1673239 : known1673239.Forall Nat.Prime :=
  ⟨p2799762214397, p2799862611457, p2799869304941, p2799922850189, p2799989782267, p2800063408699⟩

private def rows1673239 : List Row :=
  [.composite 239, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 2799762214397 17 4, .composite 2, .composite 37, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 71, .composite 2,
   .composite 3, .composite 2, .composite 467, .composite 2, .composite 53,
   .composite 2, .composite 3, .composite 2, .composite 101, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 2799862611457 14 4, .composite 2, .witness 2799869304941 7 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 61, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .witness 2799922850189 7 4, .composite 2,
   .composite 59, .composite 2, .composite 3, .composite 2, .composite 229,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 2799989782267 10 7, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 293,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 41,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 2800063408699 10 7, .composite 2, .composite 47, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 191, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 1171, .composite 2, .composite 3, .composite 2, .composite 83,
   .composite 2, .composite 5, .composite 2]

private theorem checked1673239 : adjacentBlockCheck known1673239 1673239 rows1673239 = true := by decide +kernel
private theorem block1673239 (m : ℕ) (low : 1673239 ≤ m) (high : m < 1673367)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1673239 primes1673239 1673239 rows1673239 checked1673239 m low high prime

private def known1673367 : List ℕ := [2800190584033, 2800203971141, 2800230745267, 2800244132423, 2800270906789, 2800290987427, 2800391392949, 2800424861569, 2800444943183, 2800471718467, 2800565433067]
private theorem primes1673367 : known1673367.Forall Nat.Prime :=
  ⟨p2800190584033, p2800203971141, p2800230745267, p2800244132423, p2800270906789, p2800290987427, p2800391392949, p2800424861569, p2800444943183, p2800471718467, p2800565433067⟩

private def rows1673367 : List Row :=
  [.composite 3, .composite 2, .composite 53, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 2800190584033 11 4, .composite 2, .composite 3, .composite 2, .witness 2800203971141 7 4,
   .composite 2, .composite 1093, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .witness 2800230745267 10 2, .composite 2, .composite 3,
   .composite 2, .witness 2800244132423 4 5, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 2800270906789 5 4,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 2800290987427 10 7, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 59, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 449, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 43,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 2800391392949 7 4, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 317, .composite 2, .composite 3, .composite 2,
   .witness 2800424861569 13 4, .composite 2, .composite 269, .composite 2, .composite 3,
   .composite 2, .witness 2800444943183 4 5, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 67, .composite 2, .witness 2800471718467 10 2,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 89, .composite 2, .composite 3, .composite 2, .composite 179,
   .composite 2, .composite 31, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 127, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 2800565433067 10 2, .composite 2, .composite 311,
   .composite 2, .composite 3, .composite 2]

private theorem checked1673367 : adjacentBlockCheck known1673367 1673367 rows1673367 = true := by decide +kernel
private theorem block1673367 (m : ℕ) (low : 1673367 ≤ m) (high : m < 1673495)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1673367 primes1673367 1673367 rows1673367 checked1673367 m low high prime

private def known1673495 : List ℕ := [2800632373079, 2800645761167, 2800665843359, 2800692619717, 2800746172837, 2800813114949, 2800833197737, 2800906835261]
private theorem primes1673495 : known1673495.Forall Nat.Prime :=
  ⟨p2800632373079, p2800645761167, p2800665843359, p2800692619717, p2800746172837, p2800813114949, p2800833197737, p2800906835261⟩

private def rows1673495 : List Row :=
  [.composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .witness 2800632373079 4 2,
   .composite 2, .composite 3, .composite 2, .witness 2800645761167 4 2, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 2800665843359 4 2,
   .composite 2, .composite 163, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 2800692619717 5 4, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 151, .composite 2,
   .composite 3, .composite 2, .composite 587, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 2800746172837 5 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 1163, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .witness 2800813114949 7 4, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 2800833197737 2 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 41,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 107, .composite 2, .composite 3,
   .composite 2, .witness 2800906835261 7 4, .composite 2, .composite 67, .composite 2,
   .composite 3, .composite 2, .composite 31, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 43, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 313, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 37, .composite 2]

private theorem checked1673495 : adjacentBlockCheck known1673495 1673495 rows1673495 = true := by decide +kernel
private theorem block1673495 (m : ℕ) (low : 1673495 ≤ m) (high : m < 1673623)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1673495 primes1673495 1673495 rows1673495 checked1673495 m low high prime

private def known1673623 : List ℕ := [2801027335109, 2801034029617, 2801147837549, 2801167921393, 2801208089759, 2801315206147, 2801335290917, 2801348679719, 2801375460307, 2801408934901, 2801429020007]
private theorem primes1673623 : known1673623.Forall Nat.Prime :=
  ⟨p2801027335109, p2801034029617, p2801147837549, p2801167921393, p2801208089759, p2801315206147, p2801335290917, p2801348679719, p2801375460307, p2801408934901, p2801429020007⟩

private def rows1673623 : List Row :=
  [.composite 7, .composite 2, .composite 3, .composite 2, .witness 2801027335109 7 4,
   .composite 2, .witness 2801034029617 2 5, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 103,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 61,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .witness 2801147837549 7 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 2801167921393 2 7, .composite 2, .composite 73, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 29,
   .composite 2, .composite 3, .composite 2, .witness 2801208089759 4 2, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 43, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 139, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .witness 2801315206147 10 7, .composite 2, .composite 3, .composite 2, .composite 47,
   .composite 2, .witness 2801335290917 8 5, .composite 2, .composite 3, .composite 2,
   .witness 2801348679719 16 5, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .witness 2801375460307 10 2, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .witness 2801408934901 7 7, .composite 2,
   .composite 41, .composite 2, .composite 3, .composite 2, .witness 2801429020007 4 2,
   .composite 2, .composite 7, .composite 2]

private theorem checked1673623 : adjacentBlockCheck known1673623 1673623 rows1673623 = true := by decide +kernel
private theorem block1673623 (m : ℕ) (low : 1673623 ≤ m) (high : m < 1673751)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1673623 primes1673623 1673623 rows1673623 checked1673623 m low high prime

private def known1673751 : List ℕ := [2801449104983, 2801469190061, 2801596397147, 2801629873241, 2801636568469, 2801649958873, 2801696825867, 2801710214957, 2801736997733, 2801770474757, 2801797256387]
private theorem primes1673751 : known1673751.Forall Nat.Prime :=
  ⟨p2801449104983, p2801469190061, p2801596397147, p2801629873241, p2801636568469, p2801649958873, p2801696825867, p2801710214957, p2801736997733, p2801770474757, p2801797256387⟩

private def rows1673751 : List Row :=
  [.composite 3, .composite 2, .witness 2801449104983 4 5, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 2801469190061 7 4, .composite 2,
   .composite 229, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 79, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .composite 31, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 2801596397147 10 4, .composite 2, .composite 3, .composite 2,
   .composite 107, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .witness 2801629873241 2 4, .composite 2, .witness 2801636568469 5 4, .composite 2,
   .composite 3, .composite 2, .witness 2801649958873 11 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 809, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 2801696825867 10 4, .composite 2, .composite 3, .composite 2,
   .witness 2801710214957 17 4, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .witness 2801736997733 8 7, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 2801770474757 8 5, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 2801797256387 10 4, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 211, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 113, .composite 2,
   .composite 3, .composite 2, .composite 101, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked1673751 : adjacentBlockCheck known1673751 1673751 rows1673751 = true := by decide +kernel
private theorem block1673751 (m : ℕ) (low : 1673751 ≤ m) (high : m < 1673879)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1673751 primes1673751 1673751 rows1673751 checked1673751 m low high prime

private def known1673879 : List ℕ := [2801931166583, 2802018209489, 2802031601267, 2802051688477, 2802078471427, 2802111950357, 2802118646029, 2802212388181, 2802219084227, 2802252564047]
private theorem primes1673879 : known1673879.Forall Nat.Prime :=
  ⟨p2801931166583, p2802018209489, p2802031601267, p2802051688477, p2802078471427, p2802111950357, p2802118646029, p2802212388181, p2802219084227, p2802252564047⟩

private def rows1673879 : List Row :=
  [.composite 337, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 367, .composite 2,
   .composite 3, .composite 2, .composite 461, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .witness 2801931166583 4 5, .composite 2,
   .composite 53, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 29, .composite 2, .composite 277, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 617, .composite 2, .witness 2802018209489 2 8,
   .composite 2, .composite 3, .composite 2, .witness 2802031601267 10 4, .composite 2,
   .composite 97, .composite 2, .composite 3, .composite 2, .witness 2802051688477 5 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .witness 2802078471427 10 2, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .witness 2802111950357 8 5, .composite 2, .witness 2802118646029 7 7,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 139, .composite 2,
   .composite 3, .composite 2, .witness 2802212388181 7 7, .composite 2, .witness 2802219084227 10 4,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 41, .composite 2, .composite 3, .composite 2, .witness 2802252564047 4 2,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 47, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2]

private theorem checked1673879 : adjacentBlockCheck known1673879 1673879 rows1673879 = true := by decide +kernel
private theorem block1673879 (m : ℕ) (low : 1673879 ≤ m) (high : m < 1674007)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1673879 primes1673879 1673879 rows1673879 checked1673879 m low high prime

private def known1674007 : List ℕ := [2802312828113, 2802433357987, 2802453446357, 2802500320463, 2802520409321, 2802634247447, 2802721297501]
private theorem primes1674007 : known1674007.Forall Nat.Prime :=
  ⟨p2802312828113, p2802433357987, p2802453446357, p2802500320463, p2802520409321, p2802634247447, p2802721297501⟩

private def rows1674007 : List Row :=
  [.composite 17, .composite 2, .composite 3, .composite 2, .witness 2802312828113 2 4,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 359, .composite 2, .composite 821, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 31,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 409, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 2802433357987 10 7, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .witness 2802453446357 7 8, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 103, .composite 2, .composite 223,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 2802500320463 4 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 2802520409321 2 4, .composite 2, .composite 3, .composite 2,
   .composite 317, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 79, .composite 2, .composite 157,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 443, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 613, .composite 2, .composite 3, .composite 2,
   .witness 2802634247447 4 2, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 43, .composite 2, .composite 173,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 109,
   .composite 2, .witness 2802721297501 19 4, .composite 2]

private theorem checked1674007 : adjacentBlockCheck known1674007 1674007 rows1674007 = true := by decide +kernel
private theorem block1674007 (m : ℕ) (low : 1674007 ≤ m) (high : m < 1674135)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1674007 primes1674007 1674007 rows1674007 checked1674007 m low high prime

private def known1674135 : List ℕ := [2802781570613, 2802801660629, 2802815053867, 2802821750473, 2802882020591, 2802955685197, 2802975775669, 2803143198893]
private theorem primes1674135 : known1674135.Forall Nat.Prime :=
  ⟨p2802781570613, p2802801660629, p2802815053867, p2802821750473, p2802882020591, p2802955685197, p2802975775669, p2803143198893⟩

private def rows1674135 : List Row :=
  [.composite 3, .composite 2, .composite 151, .composite 2, .composite 37,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 397,
   .composite 2, .witness 2802781570613 8 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 2802801660629 7 4, .composite 2, .composite 3,
   .composite 2, .witness 2802815053867 10 2, .composite 2, .witness 2802821750473 11 4, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 163, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .witness 2802882020591 4 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 47, .composite 2, .composite 3,
   .composite 2, .composite 859, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 29,
   .composite 2, .composite 3, .composite 2, .witness 2802955685197 5 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 2802975775669 5 4,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 31, .composite 2, .composite 3,
   .composite 2, .composite 677, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 241, .composite 2, .composite 107,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 127, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 79, .composite 2, .composite 3,
   .composite 2, .composite 71, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .witness 2803143198893 8 7,
   .composite 2, .composite 3, .composite 2]

private theorem checked1674135 : adjacentBlockCheck known1674135 1674135 rows1674135 = true := by decide +kernel
private theorem block1674135 (m : ℕ) (low : 1674135 ≤ m) (high : m < 1674263)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1674135 primes1674135 1674135 rows1674135 checked1674135 m low high prime

private def known1674263 : List ℕ := [2803176630061, 2803183381261, 2803243655519, 2803283838547, 2803344113737, 2803377600217, 2803457968583, 2803518245629]
private theorem primes1674263 : known1674263.Forall Nat.Prime :=
  ⟨p2803176630061, p2803183381261, p2803243655519, p2803283838547, p2803344113737, p2803377600217, p2803457968583, p2803518245629⟩

private def rows1674263 : List Row :=
  [.composite 67, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 2803176630061 7 13, .composite 2, .witness 2803183381261 7 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 37,
   .composite 2, .witness 2803243655519 4 2, .composite 2, .composite 3, .composite 2,
   .composite 691, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .witness 2803283838547 10 2, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 1129,
   .composite 2, .composite 3, .composite 2, .composite 131, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 41,
   .composite 2, .witness 2803344113737 2 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 2803377600217 2 5, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 31, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 109, .composite 2, .composite 3, .composite 2,
   .witness 2803457968583 4 5, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 83, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 547,
   .composite 2, .composite 3, .composite 2, .witness 2803518245629 5 4, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 1117, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 61, .composite 2]

private theorem checked1674263 : adjacentBlockCheck known1674263 1674263 rows1674263 = true := by decide +kernel
private theorem block1674263 (m : ℕ) (low : 1674263 ≤ m) (high : m < 1674391)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1674263 primes1674263 1674263 rows1674263 checked1674263 m low high prime

private def known1674391 : List ℕ := [2803585220879, 2803725868453, 2803739266873, 2803806244823, 2803819640519, 2803859827721, 2803960296947]
private theorem primes1674391 : known1674391.Forall Nat.Prime :=
  ⟨p2803585220879, p2803725868453, p2803739266873, p2803806244823, p2803819640519, p2803859827721, p2803960296947⟩

private def rows1674391 : List Row :=
  [.witness 2803585220879 4 2, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 67, .composite 2, .composite 3, .composite 2,
   .composite 73, .composite 2, .composite 31, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 937, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 1291, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .witness 2803725868453 7 10, .composite 2, .composite 3,
   .composite 2, .witness 2803739266873 11 4, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 107, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 2803806244823 4 5, .composite 2, .composite 3, .composite 2,
   .witness 2803819640519 4 2, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 173, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .witness 2803859827721 2 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 59, .composite 2,
   .composite 41, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 503, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 1033, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 163, .composite 2,
   .composite 3, .composite 2, .witness 2803960296947 10 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 37, .composite 2,
   .composite 61, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 13, .composite 2]

private theorem checked1674391 : adjacentBlockCheck known1674391 1674391 rows1674391 = true := by decide +kernel
private theorem block1674391 (m : ℕ) (low : 1674391 ≤ m) (high : m < 1674519)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1674391 primes1674391 1674391 rows1674391 checked1674391 m low high prime

private def known1674519 : List ℕ := [2804027277517, 2804080862477, 2804141146237, 2804147844479, 2804208128741, 2804221525517, 2804241620561, 2804261715481, 2804281810789, 2804288509199, 2804328699743, 2804362192117, 2804409081707, 2804429177423]
private theorem primes1674519 : known1674519.Forall Nat.Prime :=
  ⟨p2804027277517, p2804080862477, p2804141146237, p2804147844479, p2804208128741, p2804221525517, p2804241620561, p2804261715481, p2804281810789, p2804288509199, p2804328699743, p2804362192117, p2804409081707, p2804429177423⟩

private def rows1674519 : List Row :=
  [.composite 3, .composite 2, .composite 263, .composite 2, .witness 2804027277517 5 4,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 331, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 2804080862477 8 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 337,
   .composite 2, .composite 3, .composite 2, .witness 2804141146237 5 4, .composite 2,
   .witness 2804147844479 4 2, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 233, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 2804208128741 8 7, .composite 2,
   .composite 3, .composite 2, .witness 2804221525517 8 5, .composite 2, .composite 37,
   .composite 2, .composite 3, .composite 2, .witness 2804241620561 2 4, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 2804261715481 2 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 2804281810789 5 4, .composite 2, .witness 2804288509199 4 2, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 149, .composite 2, .witness 2804328699743 4 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .witness 2804362192117 5 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 2804409081707 10 4, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .witness 2804429177423 4 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked1674519 : adjacentBlockCheck known1674519 1674519 rows1674519 = true := by decide +kernel
private theorem block1674519 (m : ℕ) (low : 1674519 ≤ m) (high : m < 1674647)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1674519 primes1674519 1674519 rows1674519 checked1674519 m low high prime

private def known1674647 : List ℕ := [2804449273181, 2804509560887, 2804563150481, 2804630138197, 2804730621193, 2804744019167, 2804831106073, 2804844504193, 2804851203283]
private theorem primes1674647 : known1674647.Forall Nat.Prime :=
  ⟨p2804449273181, p2804509560887, p2804563150481, p2804630138197, p2804730621193, p2804744019167, p2804831106073, p2804844504193, p2804851203283⟩

private def rows1674647 : List Row :=
  [.composite 13, .composite 2, .witness 2804449273181 7 4, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 193,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 2804509560887 4 2, .composite 2, .composite 3, .composite 2, .composite 463,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 71, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .witness 2804563150481 2 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 701, .composite 2, .composite 83,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 197, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 2804630138197 5 4, .composite 2, .composite 3, .composite 2,
   .composite 211, .composite 2, .composite 241, .composite 2, .composite 3,
   .composite 2, .composite 31, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 157, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 41, .composite 2, .composite 3, .composite 2, .composite 37,
   .composite 2, .witness 2804730621193 11 4, .composite 2, .composite 3, .composite 2,
   .witness 2804744019167 4 2, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 127, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .witness 2804831106073 11 4, .composite 2, .composite 3, .composite 2,
   .witness 2804844504193 11 4, .composite 2, .witness 2804851203283 10 5, .composite 2, .composite 3,
   .composite 2, .composite 113, .composite 2]

private theorem checked1674647 : adjacentBlockCheck known1674647 1674647 rows1674647 = true := by decide +kernel
private theorem block1674647 (m : ℕ) (low : 1674647 ≤ m) (high : m < 1674775)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1674647 primes1674647 1674647 rows1674647 checked1674647 m low high prime

private def known1674775 : List ℕ := [2804911495343, 2804944991131, 2805011983463, 2805025381871, 2805112472881, 2805246462757, 2805253162277, 2805293359357]
private theorem primes1674775 : known1674775.Forall Nat.Prime :=
  ⟨p2804911495343, p2804944991131, p2805011983463, p2805025381871, p2805112472881, p2805246462757, p2805253162277, p2805293359357⟩

private def rows1674775 : List Row :=
  [.composite 5, .composite 2, .composite 3, .composite 2, .composite 29,
   .composite 2, .composite 881, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 2804911495343 4 5, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .witness 2804944991131 10 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 41,
   .composite 2, .composite 139, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 2805011983463 4 5, .composite 2, .composite 3,
   .composite 2, .witness 2805025381871 4 7, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 59, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 73,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 2805112472881 11 8, .composite 2, .composite 3,
   .composite 2, .composite 349, .composite 2, .composite 53, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 383,
   .composite 2, .composite 3, .composite 2, .composite 313, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 61, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 2805246462757 5 4, .composite 2, .witness 2805253162277 8 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 31,
   .composite 2, .witness 2805293359357 5 8, .composite 2]

private theorem checked1674775 : adjacentBlockCheck known1674775 1674775 rows1674775 = true := by decide +kernel
private theorem block1674775 (m : ℕ) (low : 1674775 ≤ m) (high : m < 1674903)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1674775 primes1674775 1674775 rows1674775 checked1674775 m low high prime

private def known1674903 : List ℕ := [2805333557549, 2805346956877, 2805353656517, 2805393851717, 2805427353479, 2805447452783, 2805454152577, 2805527850821, 2805588150119, 2805594850057, 2805614950001, 2805628349999, 2805648450029, 2805668550073]
private theorem primes1674903 : known1674903.Forall Nat.Prime :=
  ⟨p2805333557549, p2805346956877, p2805353656517, p2805393851717, p2805427353479, p2805447452783, p2805454152577, p2805527850821, p2805588150119, p2805594850057, p2805614950001, p2805628349999, p2805648450029, p2805668550073⟩

private def rows1674903 : List Row :=
  [.composite 3, .composite 2, .composite 5, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 2805333557549 7 4, .composite 2, .composite 3, .composite 2, .witness 2805346956877 5 4,
   .composite 2, .witness 2805353656517 8 5, .composite 2, .composite 3, .composite 2,
   .composite 251, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .witness 2805393851717 8 10, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .witness 2805427353479 4 2, .composite 2,
   .composite 397, .composite 2, .composite 3, .composite 2, .witness 2805447452783 4 5,
   .composite 2, .witness 2805454152577 2 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 2805527850821 7 4, .composite 2,
   .composite 41, .composite 2, .composite 3, .composite 2, .composite 401,
   .composite 2, .composite 43, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 2805588150119 4 2, .composite 2, .witness 2805594850057 2 5, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 2805614950001 2 4,
   .composite 2, .composite 3, .composite 2, .witness 2805628349999 4 2, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .witness 2805648450029 7 4,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 2805668550073 11 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 277, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2]

private theorem checked1674903 : adjacentBlockCheck known1674903 1674903 rows1674903 = true := by decide +kernel
private theorem block1674903 (m : ℕ) (low : 1674903 ≤ m) (high : m < 1675031)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1674903 primes1674903 1674903 rows1674903 checked1674903 m low high prime

private def known1675031 : List ℕ := [2805755651351, 2805789152323, 2805815953247, 2805869555267, 2805916457549, 2805990160261, 2805996862259, 2806016963677, 2806070567669, 2806090669301]
private theorem primes1675031 : known1675031.Forall Nat.Prime :=
  ⟨p2805755651351, p2805789152323, p2805815953247, p2805869555267, p2805916457549, p2805990160261, p2805996862259, p2806016963677, p2806070567669, p2806090669301⟩

private def rows1675031 : List Row :=
  [.composite 577, .composite 2, .composite 47, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 2805755651351 4 7, .composite 2,
   .composite 3, .composite 2, .composite 151, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 2805789152323 10 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 2805815953247 4 2, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .witness 2805869555267 10 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 293, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 2805916457549 7 4, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 137, .composite 2,
   .composite 3, .composite 2, .composite 71, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 2805990160261 17 5, .composite 2,
   .witness 2805996862259 10 4, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 2806016963677 5 4, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 1069, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .witness 2806070567669 7 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 2806090669301 7 4, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 31, .composite 2, .composite 3, .composite 2,
   .composite 43, .composite 2, .composite 1213, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2]

private theorem checked1675031 : adjacentBlockCheck known1675031 1675031 rows1675031 = true := by decide +kernel
private theorem block1675031 (m : ℕ) (low : 1675031 ≤ m) (high : m < 1675159)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1675031 primes1675031 1675031 rows1675031 checked1675031 m low high prime

private def known1675159 : List ℕ := [2806231382707, 2806238083321, 2806291689599, 2806338595343, 2806351997011, 2806492716901, 2806539624509, 2806559727619, 2806573129993]
private theorem primes1675159 : known1675159.Forall Nat.Prime :=
  ⟨p2806231382707, p2806238083321, p2806291689599, p2806338595343, p2806351997011, p2806492716901, p2806539624509, p2806559727619, p2806573129993⟩

private def rows1675159 : List Row :=
  [.composite 23, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 523, .composite 2, .composite 53, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 2806231382707 10 2, .composite 2, .witness 2806238083321 2 7,
   .composite 2, .composite 3, .composite 2, .composite 59, .composite 2,
   .composite 83, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 2806291689599 4 2, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 149, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .witness 2806338595343 4 5,
   .composite 2, .composite 3, .composite 2, .witness 2806351997011 10 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 907, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 43, .composite 2,
   .composite 3, .composite 2, .composite 757, .composite 2, .composite 29,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 1049,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 2806492716901 7 7, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .witness 2806539624509 7 4,
   .composite 2, .composite 3, .composite 2, .composite 53, .composite 2,
   .witness 2806559727619 10 7, .composite 2, .composite 3, .composite 2, .witness 2806573129993 11 4,
   .composite 2, .composite 5, .composite 2]

private theorem checked1675159 : adjacentBlockCheck known1675159 1675159 rows1675159 = true := by decide +kernel
private theorem block1675159 (m : ℕ) (low : 1675159 ≤ m) (high : m < 1675287)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1675159 primes1675159 1675159 rows1675159 checked1675159 m low high prime

theorem group1671191 (m : ℕ) (low : 1671191 ≤ m) (high : m < 1675287)
    (prime : m.Prime) : AdjacentRepresented m := by
  by_cases h1673239 : m < 1673239
  ·
    by_cases h1672215 : m < 1672215
    ·
      by_cases h1671703 : m < 1671703
      ·
        by_cases h1671447 : m < 1671447
        ·
          by_cases h1671319 : m < 1671319
          ·
            exact block1671191 m low h1671319 prime
          ·
            exact block1671319 m (Nat.le_of_not_gt h1671319) h1671447 prime
        ·
          by_cases h1671575 : m < 1671575
          ·
            exact block1671447 m (Nat.le_of_not_gt h1671447) h1671575 prime
          ·
            exact block1671575 m (Nat.le_of_not_gt h1671575) h1671703 prime
      ·
        by_cases h1671959 : m < 1671959
        ·
          by_cases h1671831 : m < 1671831
          ·
            exact block1671703 m (Nat.le_of_not_gt h1671703) h1671831 prime
          ·
            exact block1671831 m (Nat.le_of_not_gt h1671831) h1671959 prime
        ·
          by_cases h1672087 : m < 1672087
          ·
            exact block1671959 m (Nat.le_of_not_gt h1671959) h1672087 prime
          ·
            exact block1672087 m (Nat.le_of_not_gt h1672087) h1672215 prime
    ·
      by_cases h1672727 : m < 1672727
      ·
        by_cases h1672471 : m < 1672471
        ·
          by_cases h1672343 : m < 1672343
          ·
            exact block1672215 m (Nat.le_of_not_gt h1672215) h1672343 prime
          ·
            exact block1672343 m (Nat.le_of_not_gt h1672343) h1672471 prime
        ·
          by_cases h1672599 : m < 1672599
          ·
            exact block1672471 m (Nat.le_of_not_gt h1672471) h1672599 prime
          ·
            exact block1672599 m (Nat.le_of_not_gt h1672599) h1672727 prime
      ·
        by_cases h1672983 : m < 1672983
        ·
          by_cases h1672855 : m < 1672855
          ·
            exact block1672727 m (Nat.le_of_not_gt h1672727) h1672855 prime
          ·
            exact block1672855 m (Nat.le_of_not_gt h1672855) h1672983 prime
        ·
          by_cases h1673111 : m < 1673111
          ·
            exact block1672983 m (Nat.le_of_not_gt h1672983) h1673111 prime
          ·
            exact block1673111 m (Nat.le_of_not_gt h1673111) h1673239 prime
  ·
    by_cases h1674263 : m < 1674263
    ·
      by_cases h1673751 : m < 1673751
      ·
        by_cases h1673495 : m < 1673495
        ·
          by_cases h1673367 : m < 1673367
          ·
            exact block1673239 m (Nat.le_of_not_gt h1673239) h1673367 prime
          ·
            exact block1673367 m (Nat.le_of_not_gt h1673367) h1673495 prime
        ·
          by_cases h1673623 : m < 1673623
          ·
            exact block1673495 m (Nat.le_of_not_gt h1673495) h1673623 prime
          ·
            exact block1673623 m (Nat.le_of_not_gt h1673623) h1673751 prime
      ·
        by_cases h1674007 : m < 1674007
        ·
          by_cases h1673879 : m < 1673879
          ·
            exact block1673751 m (Nat.le_of_not_gt h1673751) h1673879 prime
          ·
            exact block1673879 m (Nat.le_of_not_gt h1673879) h1674007 prime
        ·
          by_cases h1674135 : m < 1674135
          ·
            exact block1674007 m (Nat.le_of_not_gt h1674007) h1674135 prime
          ·
            exact block1674135 m (Nat.le_of_not_gt h1674135) h1674263 prime
    ·
      by_cases h1674775 : m < 1674775
      ·
        by_cases h1674519 : m < 1674519
        ·
          by_cases h1674391 : m < 1674391
          ·
            exact block1674263 m (Nat.le_of_not_gt h1674263) h1674391 prime
          ·
            exact block1674391 m (Nat.le_of_not_gt h1674391) h1674519 prime
        ·
          by_cases h1674647 : m < 1674647
          ·
            exact block1674519 m (Nat.le_of_not_gt h1674519) h1674647 prime
          ·
            exact block1674647 m (Nat.le_of_not_gt h1674647) h1674775 prime
      ·
        by_cases h1675031 : m < 1675031
        ·
          by_cases h1674903 : m < 1674903
          ·
            exact block1674775 m (Nat.le_of_not_gt h1674775) h1674903 prime
          ·
            exact block1674903 m (Nat.le_of_not_gt h1674903) h1675031 prime
        ·
          by_cases h1675159 : m < 1675159
          ·
            exact block1675031 m (Nat.le_of_not_gt h1675031) h1675159 prime
          ·
            exact block1675159 m (Nat.le_of_not_gt h1675159) high prime


end AdjacentData
end SunA154258.SquareCertificate
