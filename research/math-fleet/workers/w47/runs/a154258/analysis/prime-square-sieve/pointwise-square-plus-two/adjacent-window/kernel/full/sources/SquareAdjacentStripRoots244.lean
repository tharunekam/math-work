import AdjacentCertificate
import SquareAdjacentStripPrimesD02S117
import SquareAdjacentStripPrimesD03S158
import SquareAdjacentStripPrimesD04S090
import SquareAdjacentStripPrimesD05S030
import SquareAdjacentStripPrimesD06S007
import SquareAdjacentStripPrimesD07S001
import SquareAdjacentStripPrimesD08S000

namespace SunA154258.SquareCertificate
namespace AdjacentData

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private def known999447 : List ℕ := [998902301357, 998982259019, 998998244213, 999042229429, 999058221797, 999082210661, 999106199783, 999126190949]
private theorem primes999447 : known999447.Forall Nat.Prime :=
  ⟨p998902301357, p998982259019, p998998244213, p999042229429, p999058221797, p999082210661, p999106199783, p999126190949⟩

private def rows999447 : List Row :=
  [.composite 3, .composite 2, .composite 11, .composite 2, .witness 998902301357 8 5,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 503,
   .composite 2, .composite 601, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 151, .composite 2, .composite 3,
   .composite 2, .composite 257, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 107, .composite 2, .composite 3, .composite 2, .witness 998982259019 10 4,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 499, .composite 2, .witness 998998244213 20 5, .composite 2, .composite 3,
   .composite 2, .composite 191, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 281, .composite 2, .composite 3, .composite 2, .witness 999042229429 5 4,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 53, .composite 2, .witness 999058221797 8 5, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 41, .composite 2, .witness 999082210661 7 4,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 193, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 999106199783 4 5, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .witness 999126190949 7 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 83, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2]

private theorem checked999447 : adjacentBlockCheck known999447 999447 rows999447 = true := by decide +kernel
private theorem block999447 (m : ℕ) (low : 999447 ≤ m) (high : m < 999575)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known999447 primes999447 999447 rows999447 checked999447 m low high prime

private def known999575 : List ℕ := [999198160621, 999222151259, 999226149767, 999246142121, 999262136153, 999306120187, 999334110881, 999342108229, 999366100477]
private theorem primes999575 : known999575.Forall Nat.Prime :=
  ⟨p999198160621, p999222151259, p999226149767, p999246142121, p999262136153, p999306120187, p999334110881, p999342108229, p999366100477⟩

private def rows999575 : List Row :=
  [.composite 5, .composite 2, .composite 199, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 79, .composite 2, .composite 73,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 999198160621 7 7,
   .composite 2, .composite 29, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 999222151259 10 4, .composite 2, .witness 999226149767 4 2, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 157,
   .composite 2, .composite 3, .composite 2, .witness 999246142121 2 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 37,
   .composite 2, .witness 999262136153 2 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 59, .composite 2, .composite 3,
   .composite 2, .composite 149, .composite 2, .composite 47, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 999306120187 10 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 29,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 999334110881 2 4, .composite 2, .composite 3,
   .composite 2, .witness 999342108229 5 4, .composite 2, .composite 479, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 163,
   .composite 2, .composite 3, .composite 2, .witness 999366100477 5 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 137,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 953, .composite 2, .composite 3,
   .composite 2, .composite 107, .composite 2]

private theorem checked999575 : adjacentBlockCheck known999575 999575 rows999575 = true := by decide +kernel
private theorem block999575 (m : ℕ) (low : 999575 ≤ m) (high : m < 999703)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known999575 primes999575 999575 rows999575 checked999575 m low high prime

private def known999703 : List ℕ := [999442077839, 999454074433, 999498062999, 999526056143, 999538053317, 999546033379, 999618036037]
private theorem primes999703 : known999703.Forall Nat.Prime :=
  ⟨p999442077839, p999454074433, p999498062999, p999526056143, p999538053317, p999546033379, p999618036037⟩

private def rows999703 : List Row :=
  [.composite 37, .composite 2, .composite 3, .composite 2, .composite 43,
   .composite 2, .composite 223, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 999442077839 4 2, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 999454074433 11 4,
   .composite 2, .composite 3, .composite 2, .composite 599, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 47,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 653, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 999498062999 4 2, .composite 2, .composite 71, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 999526056143 4 5, .composite 2, .composite 3, .composite 2, .composite 173,
   .composite 2, .witness 999538053317 8 5, .composite 2, .composite 3, .composite 2,
   .witness 999546033379 22 8, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 43, .composite 2, .composite 3, .composite 2, .composite 433,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 999618036037 5 8, .composite 2, .composite 487, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 139,
   .composite 2, .composite 167, .composite 2]

private theorem checked999703 : adjacentBlockCheck known999703 999703 rows999703 = true := by decide +kernel
private theorem block999703 (m : ℕ) (low : 999703 ≤ m) (high : m < 999831)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known999703 primes999703 999703 rows999703 checked999703 m low high prime

private def known999831 : List ℕ := [999706021597, 999725990089, 999766013669, 999814007833, 999834006811, 999862004749, 999906001681]
private theorem primes999831 : known999831.Forall Nat.Prime :=
  ⟨p999706021597, p999725990089, p999766013669, p999814007833, p999834006811, p999862004749, p999906001681⟩

private def rows999831 : List Row :=
  [.composite 3, .composite 2, .composite 23, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 283, .composite 2,
   .composite 67, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 467, .composite 2, .composite 3, .composite 2,
   .composite 37, .composite 2, .witness 999706021597 5 4, .composite 2, .composite 3,
   .composite 2, .composite 109, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 999725990089 23 5, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 127, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 691, .composite 2, .composite 3, .composite 2,
   .composite 73, .composite 2, .witness 999766013669 7 4, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 71, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 307, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 999814007833 14 8, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .witness 999834006811 10 5, .composite 2, .composite 991, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 999862004749 5 4, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 113, .composite 2, .composite 3, .composite 2,
   .composite 577, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 29, .composite 2,
   .composite 3, .composite 2, .witness 999906001681 11 8, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked999831 : adjacentBlockCheck known999831 999831 rows999831 = true := by decide +kernel
private theorem block999831 (m : ℕ) (low : 999831 ≤ m) (high : m < 999959)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known999831 primes999831 999831 rows999831 checked999831 m low high prime

private def known999959 : List ℕ := [999918001673, 999922001081, 999958000397, 999966000263, 1000005999913, 1000066000867, 1000074001357, 1000078001501, 1000162005889]
private theorem primes999959 : known999959.Forall Nat.Prime :=
  ⟨p999918001673, p999922001081, p999958000397, p999966000263, p1000005999913, p1000066000867, p1000074001357, p1000078001501, p1000162005889⟩

private def rows999959 : List Row :=
  [.witness 999918001673 2 4, .composite 2, .witness 999922001081 2 8, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .witness 999958000397 8 5, .composite 2, .composite 3, .composite 2, .witness 999966000263 4 5,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 757, .composite 2,
   .composite 3, .composite 2, .composite 101, .composite 2, .witness 1000005999913 11 4,
   .composite 2, .composite 3, .composite 2, .composite 29, .composite 2,
   .composite 293, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 47, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 41, .composite 2, .witness 1000066000867 10 7,
   .composite 2, .composite 3, .composite 2, .witness 1000074001357 5 4, .composite 2,
   .witness 1000078001501 7 4, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 353, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 53, .composite 2,
   .composite 3, .composite 2, .composite 79, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .composite 83, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 37,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 281, .composite 2, .witness 1000162005889 13 8, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2]

private theorem checked999959 : adjacentBlockCheck known999959 999959 rows999959 = true := by decide +kernel
private theorem block999959 (m : ℕ) (low : 999959 ≤ m) (high : m < 1000087)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known999959 primes999959 999959 rows999959 checked999959 m low high prime

private def known1000087 : List ℕ := [1000198009739, 1000234013501, 1000242014587, 1000266017677, 1000302022799, 1000318025279, 1000342029179, 1000366033463, 1000374034967, 1000386037223, 1000398039107, 1000422044459, 1000426045189]
private theorem primes1000087 : known1000087.Forall Nat.Prime :=
  ⟨p1000198009739, p1000234013501, p1000242014587, p1000266017677, p1000302022799, p1000318025279, p1000342029179, p1000366033463, p1000374034967, p1000386037223, p1000398039107, p1000422044459, p1000426045189⟩

private def rows1000087 : List Row :=
  [.composite 11, .composite 2, .composite 3, .composite 2, .composite 31,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 1000198009739 10 4, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 1000234013501 8 7, .composite 2, .composite 3, .composite 2, .witness 1000242014587 10 2,
   .composite 2, .composite 29, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .witness 1000266017677 5 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 37, .composite 2, .composite 3, .composite 2, .witness 1000302022799 4 2,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 617, .composite 2, .witness 1000318025279 4 2, .composite 2, .composite 3,
   .composite 2, .composite 53, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 197, .composite 2, .witness 1000342029179 10 4,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 71, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 1000366033463 4 5, .composite 2, .composite 3, .composite 2,
   .witness 1000374034967 4 2, .composite 2, .composite 263, .composite 2, .composite 3,
   .composite 2, .witness 1000386037223 4 5, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 1000398039107 10 8, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .witness 1000422044459 10 4,
   .composite 2, .witness 1000426045189 7 7, .composite 2]

private theorem checked1000087 : adjacentBlockCheck known1000087 1000087 rows1000087 = true := by decide +kernel
private theorem block1000087 (m : ℕ) (low : 1000087 ≤ m) (high : m < 1000215)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1000087 primes1000087 1000087 rows1000087 checked1000087 m low high prime

private def known1000215 : List ℕ := [1000462053359, 1000498061993, 1000506063787, 1000546074527, 1000578083299, 1000582084673, 1000606091357, 1000626097967, 1000666110793]
private theorem primes1000215 : known1000215.Forall Nat.Prime :=
  ⟨p1000462053359, p1000498061993, p1000506063787, p1000546074527, p1000578083299, p1000582084673, p1000606091357, p1000626097967, p1000666110793⟩

private def rows1000215 : List Row :=
  [.composite 3, .composite 2, .composite 19, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .witness 1000462053359 4 2, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 67, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .witness 1000498061993 2 4,
   .composite 2, .composite 3, .composite 2, .witness 1000506063787 10 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 271, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 191, .composite 2, .composite 3,
   .composite 2, .composite 89, .composite 2, .witness 1000546074527 4 2, .composite 2,
   .composite 3, .composite 2, .composite 31, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 941, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 1000578083299 10 7,
   .composite 2, .witness 1000582084673 2 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 47, .composite 2, .witness 1000606091357 7 8, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 43,
   .composite 2, .composite 3, .composite 2, .witness 1000626097967 4 2, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 71,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 701, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .witness 1000666110793 11 4, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2]

private theorem checked1000215 : adjacentBlockCheck known1000215 1000215 rows1000215 = true := by decide +kernel
private theorem block1000215 (m : ℕ) (low : 1000215 ≤ m) (high : m < 1000343)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1000215 primes1000215 1000215 rows1000215 checked1000215 m low high prime

private def known1000343 : List ℕ := [1000714127437, 1000734134681, 1000762137241, 1000786154429, 1000794157607, 1000806162401, 1000818167269, 1000846178707, 1000854181889, 1000858183601, 1000906205029, 1000914208841]
private theorem primes1000343 : known1000343.Forall Nat.Prime :=
  ⟨p1000714127437, p1000734134681, p1000762137241, p1000786154429, p1000794157607, p1000806162401, p1000818167269, p1000846178707, p1000854181889, p1000858183601, p1000906205029, p1000914208841⟩

private def rows1000343 : List Row :=
  [.composite 107, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 1000714127437 5 4,
   .composite 2, .composite 3, .composite 2, .composite 97, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 1000734134681 2 4,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 127, .composite 2, .witness 1000762137241 2 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 181,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 1000786154429 7 4, .composite 2, .composite 3, .composite 2, .witness 1000794157607 4 2,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .witness 1000806162401 2 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 1000818167269 5 4, .composite 2, .composite 269, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 907, .composite 2,
   .witness 1000846178707 10 7, .composite 2, .composite 3, .composite 2, .witness 1000854181889 2 8,
   .composite 2, .witness 1000858183601 2 8, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 563, .composite 2,
   .witness 1000906205029 7 7, .composite 2, .composite 3, .composite 2, .witness 1000914208841 2 4,
   .composite 2, .composite 173, .composite 2, .composite 3, .composite 2,
   .composite 31, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 769, .composite 2]

private theorem checked1000343 : adjacentBlockCheck known1000343 1000343 rows1000343 = true := by decide +kernel
private theorem block1000343 (m : ℕ) (low : 1000343 ≤ m) (high : m < 1000471)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1000343 primes1000343 1000343 rows1000343 checked1000343 m low high prime

private def known1000471 : List ℕ := [1001014257041, 1001074288199, 1001082292619, 1001094299021, 1001154332917, 1001158335019, 1001178346919]
private theorem primes1000471 : known1000471.Forall Nat.Prime :=
  ⟨p1001014257041, p1001074288199, p1001082292619, p1001094299021, p1001154332917, p1001158335019, p1001178346919⟩

private def rows1000471 : List Row :=
  [.composite 29, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .composite 43, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 311, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 523, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1001014257041 2 4, .composite 2, .composite 3, .composite 2,
   .composite 67, .composite 2, .composite 307, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 29, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1001074288199 4 7, .composite 2, .composite 3, .composite 2,
   .witness 1001082292619 10 4, .composite 2, .composite 463, .composite 2, .composite 3,
   .composite 2, .witness 1001094299021 8 7, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 337, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 157, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 43, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 1001154332917 5 4, .composite 2, .witness 1001158335019 10 7, .composite 2,
   .composite 3, .composite 2, .composite 47, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 1001178346919 4 2, .composite 2,
   .composite 37, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 13, .composite 2]

private theorem checked1000471 : adjacentBlockCheck known1000471 1000471 rows1000471 = true := by decide +kernel
private theorem block1000471 (m : ℕ) (low : 1000471 ≤ m) (high : m < 1000599)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1000471 primes1000471 1000471 rows1000471 checked1000471 m low high prime

private def known1000599 : List ℕ := [1001218370827, 1001238382709, 1001242385639, 1001278408243, 1001302423789, 1001334444793, 1001338447553, 1001358461029, 1001382477427, 1001394485807, 1001442519839, 1001446522667]
private theorem primes1000599 : known1000599.Forall Nat.Prime :=
  ⟨p1001218370827, p1001238382709, p1001242385639, p1001278408243, p1001302423789, p1001334444793, p1001338447553, p1001358461029, p1001382477427, p1001394485807, p1001442519839, p1001446522667⟩

private def rows1000599 : List Row :=
  [.composite 3, .composite 2, .composite 7, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 101, .composite 2,
   .witness 1001218370827 10 2, .composite 2, .composite 3, .composite 2, .composite 331,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 1001238382709 7 8, .composite 2, .witness 1001242385639 4 2, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 89, .composite 2,
   .composite 3, .composite 2, .composite 479, .composite 2, .composite 127,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .witness 1001278408243 10 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .witness 1001302423789 5 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .composite 433,
   .composite 2, .composite 3, .composite 2, .witness 1001334444793 11 4, .composite 2,
   .witness 1001338447553 2 4, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 1001358461029 5 4, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 41, .composite 2,
   .composite 3, .composite 2, .witness 1001382477427 10 2, .composite 2, .composite 53,
   .composite 2, .composite 3, .composite 2, .witness 1001394485807 4 2, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 131, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 421, .composite 2,
   .composite 3, .composite 2, .witness 1001442519839 4 2, .composite 2, .witness 1001446522667 10 4,
   .composite 2, .composite 3, .composite 2]

private theorem checked1000599 : adjacentBlockCheck known1000599 1000599 rows1000599 = true := by decide +kernel
private theorem block1000599 (m : ℕ) (low : 1000599 ≤ m) (high : m < 1000727)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1000599 primes1000599 1000599 rows1000599 checked1000599 m low high prime

private def known1000727 : List ℕ := [1001526582157, 1001554603727, 1001586628397, 1001658687229, 1001694717347, 1001698720793]
private theorem primes1000727 : known1000727.Forall Nat.Prime :=
  ⟨p1001526582157, p1001554603727, p1001586628397, p1001658687229, p1001694717347, p1001698720793⟩

private def rows1000727 : List Row :=
  [.composite 7, .composite 2, .composite 109, .composite 2, .composite 3,
   .composite 2, .composite 809, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 673,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 73, .composite 2, .composite 373, .composite 2, .composite 3,
   .composite 2, .witness 1001526582157 5 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 47,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 1001554603727 4 2, .composite 2, .composite 3, .composite 2, .composite 467,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 179, .composite 2, .composite 3,
   .composite 2, .witness 1001586628397 7 8, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .composite 277,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 59, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .composite 409, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 1001658687229 5 4, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 397, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 227, .composite 2, .composite 3, .composite 2,
   .witness 1001694717347 10 4, .composite 2, .witness 1001698720793 2 4, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2]

private theorem checked1000727 : adjacentBlockCheck known1000727 1000727 rows1000727 = true := by decide +kernel
private theorem block1000727 (m : ℕ) (low : 1000727 ≤ m) (high : m < 1000855)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1000727 primes1000727 1000727 rows1000727 checked1000727 m low high prime

private def known1000855 : List ℕ := [1001718737641, 1001722741267, 1001778790099, 1001814822641, 1001838844507, 1001842848217, 1001862866759, 1001938938899, 1001946946709, 1001962962349]
private theorem primes1000855 : known1000855.Forall Nat.Prime :=
  ⟨p1001718737641, p1001722741267, p1001778790099, p1001814822641, p1001838844507, p1001842848217, p1001862866759, p1001938938899, p1001946946709, p1001962962349⟩

private def rows1000855 : List Row :=
  [.composite 5, .composite 2, .composite 3, .composite 2, .witness 1001718737641 13 4,
   .composite 2, .witness 1001722741267 10 2, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 569, .composite 2, .composite 241, .composite 2,
   .composite 3, .composite 2, .composite 29, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 1001778790099 10 7,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 31, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 73, .composite 2,
   .composite 3, .composite 2, .witness 1001814822641 2 4, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 67, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 1001838844507 10 2,
   .composite 2, .witness 1001842848217 2 5, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 839, .composite 2, .composite 3,
   .composite 2, .witness 1001862866759 4 2, .composite 2, .composite 41, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 61,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 197, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 571, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .witness 1001938938899 10 4,
   .composite 2, .composite 3, .composite 2, .witness 1001946946709 7 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 1001962962349 5 4, .composite 2]

private theorem checked1000855 : adjacentBlockCheck known1000855 1000855 rows1000855 = true := by decide +kernel
private theorem block1000855 (m : ℕ) (low : 1000855 ≤ m) (high : m < 1000983)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1000855 primes1000855 1000855 rows1000855 checked1000855 m low high prime

private def known1000983 : List ℕ := [1001998997947, 1002007005997, 1002035034277, 1002047046527, 1002055054717, 1002083083619, 1002139142759, 1002163168553, 1002175181561, 1002179185867, 1002187194641, 1002215225441]
private theorem primes1000983 : known1000983.Forall Nat.Prime :=
  ⟨p1001998997947, p1002007005997, p1002035034277, p1002047046527, p1002055054717, p1002083083619, p1002139142759, p1002163168553, p1002175181561, p1002179185867, p1002187194641, p1002215225441⟩

private def rows1000983 : List Row :=
  [.composite 3, .composite 2, .composite 5, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 419, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 43,
   .composite 2, .witness 1001998997947 10 2, .composite 2, .composite 3, .composite 2,
   .witness 1002007005997 5 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 79, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 1002035034277 5 4,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 1002047046527 4 2, .composite 2, .composite 3, .composite 2, .witness 1002055054717 5 4,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .witness 1002083083619 10 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 67,
   .composite 2, .composite 3, .composite 2, .composite 29, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 103,
   .composite 2, .composite 137, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 1002139142759 4 2, .composite 2, .composite 61, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 1002163168553 2 4, .composite 2,
   .composite 31, .composite 2, .composite 3, .composite 2, .witness 1002175181561 2 4,
   .composite 2, .witness 1002179185867 10 2, .composite 2, .composite 3, .composite 2,
   .witness 1002187194641 2 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 971, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 1002215225441 2 4,
   .composite 2, .composite 3, .composite 2]

private theorem checked1000983 : adjacentBlockCheck known1000983 1000983 rows1000983 = true := by decide +kernel
private theorem block1000983 (m : ℕ) (low : 1000983 ≤ m) (high : m < 1001111)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1000983 primes1000983 1000983 rows1000983 checked1000983 m low high prime

private def known1001111 : List ℕ := [1002247261051, 1002307329313, 1002319343237, 1002347375833, 1002355385327, 1002383418301, 1002395432807, 1002439485959, 1002475530107]
private theorem primes1001111 : known1001111.Forall Nat.Prime :=
  ⟨p1002247261051, p1002307329313, p1002319343237, p1002347375833, p1002355385327, p1002383418301, p1002395432807, p1002439485959, p1002475530107⟩

private def rows1001111 : List Row :=
  [.composite 181, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 1002247261051 10 5, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 149, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 97, .composite 2, .composite 3, .composite 2,
   .composite 127, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 491, .composite 2,
   .composite 3, .composite 2, .witness 1002307329313 11 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 1002319343237 8 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 59, .composite 2, .witness 1002347375833 11 4, .composite 2, .composite 3,
   .composite 2, .witness 1002355385327 4 2, .composite 2, .composite 41, .composite 2,
   .composite 3, .composite 2, .composite 37, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 1002383418301 7 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1002395432807 4 2, .composite 2, .composite 3, .composite 2,
   .composite 233, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 31, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 1002439485959 4 2, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 337, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 131, .composite 2, .composite 3,
   .composite 2, .witness 1002475530107 10 4, .composite 2]

private theorem checked1001111 : adjacentBlockCheck known1001111 1001111 rows1001111 = true := by decide +kernel
private theorem block1001111 (m : ℕ) (low : 1001111 ≤ m) (high : m < 1001239)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1001111 primes1001111 1001111 rows1001111 checked1001111 m low high prime

private def known1001239 : List ℕ := [1002535605287, 1002559635829, 1002583666241, 1002607697747, 1002623718659, 1002643745039, 1002647750317, 1002655760917, 1002695814383, 1002707830387]
private theorem primes1001239 : known1001239.Forall Nat.Prime :=
  ⟨p1002535605287, p1002559635829, p1002583666241, p1002607697747, p1002623718659, p1002643745039, p1002647750317, p1002655760917, p1002695814383, p1002707830387⟩

private def rows1001239 : List Row :=
  [.composite 251, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 359, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 37, .composite 2,
   .composite 3, .composite 2, .composite 41, .composite 2, .composite 103,
   .composite 2, .composite 3, .composite 2, .witness 1002535605287 4 2, .composite 2,
   .composite 31, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 1002559635829 5 4, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 1002583666241 2 8, .composite 2, .composite 113,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .witness 1002607697747 10 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 163, .composite 2, .witness 1002623718659 10 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .witness 1002643745039 4 2, .composite 2, .witness 1002647750317 5 4,
   .composite 2, .composite 3, .composite 2, .witness 1002655760917 5 4, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 137,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 89, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 1002695814383 4 5, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .witness 1002707830387 10 7,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 439, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 5, .composite 2]

private theorem checked1001239 : adjacentBlockCheck known1001239 1001239 rows1001239 = true := by decide +kernel
private theorem block1001239 (m : ℕ) (low : 1001239 ≤ m) (high : m < 1001367)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1001239 primes1001239 1001239 rows1001239 checked1001239 m low high prime

private def known1001367 : List ℕ := [1002739873991, 1002763906667, 1002775923749, 1002779929267, 1002803962789, 1002823990843, 1002864047749, 1002896093281, 1002920128669, 1002936151993, 1002984223037]
private theorem primes1001367 : known1001367.Forall Nat.Prime :=
  ⟨p1002739873991, p1002763906667, p1002775923749, p1002779929267, p1002803962789, p1002823990843, p1002864047749, p1002896093281, p1002920128669, p1002936151993, p1002984223037⟩

private def rows1001367 : List Row :=
  [.composite 3, .composite 2, .witness 1002739873991 4 7, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .witness 1002763906667 10 8,
   .composite 2, .composite 109, .composite 2, .composite 3, .composite 2,
   .witness 1002775923749 7 4, .composite 2, .witness 1002779929267 10 2, .composite 2, .composite 3,
   .composite 2, .composite 31, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 1002803962789 5 4,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .witness 1002823990843 10 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 229, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 887, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .witness 1002864047749 5 4,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 61, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .witness 1002896093281 11 8, .composite 2, .composite 67, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 1002920128669 5 4, .composite 2, .composite 353,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 1002936151993 11 4, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 193, .composite 2, .composite 37, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .witness 1002984223037 8 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked1001367 : adjacentBlockCheck known1001367 1001367 rows1001367 = true := by decide +kernel
private theorem block1001367 (m : ℕ) (low : 1001367 ≤ m) (high : m < 1001495)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1001367 primes1001367 1001367 rows1001367 checked1001367 m low high prime

private def known1001495 : List ℕ := [1003004252981, 1003056331561, 1003064343949, 1003100398907, 1003104405577, 1003128442957, 1003140461759, 1003176518543, 1003188537587, 1003244627621]
private theorem primes1001495 : known1001495.Forall Nat.Prime :=
  ⟨p1003004252981, p1003056331561, p1003064343949, p1003100398907, p1003104405577, p1003128442957, p1003140461759, p1003176518543, p1003188537587, p1003244627621⟩

private def rows1001495 : List Row :=
  [.composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 1003004252981 7 4, .composite 2, .composite 157, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 43, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 113,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 1003056331561 2 7, .composite 2, .composite 3,
   .composite 2, .witness 1003064343949 5 4, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 283, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 367, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 1003100398907 10 8,
   .composite 2, .witness 1003104405577 2 5, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 547, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .witness 1003128442957 5 4, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 1003140461759 4 2,
   .composite 2, .composite 3, .composite 2, .composite 29, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 31,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 1003176518543 4 5, .composite 2, .composite 3,
   .composite 2, .composite 823, .composite 2, .witness 1003188537587 10 4, .composite 2,
   .composite 3, .composite 2, .composite 71, .composite 2, .composite 43,
   .composite 2, .composite 3, .composite 2, .composite 953, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 47, .composite 2, .composite 3,
   .composite 2, .witness 1003244627621 7 4, .composite 2]

private theorem checked1001495 : adjacentBlockCheck known1001495 1001495 rows1001495 = true := by decide +kernel
private theorem block1001495 (m : ℕ) (low : 1001495 ≤ m) (high : m < 1001623)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1001495 primes1001495 1001495 rows1001495 checked1001495 m low high prime

private def known1001623 : List ℕ := [1003260653617, 1003280686319, 1003320752257, 1003340785549, 1003368832049, 1003376845943, 1003428934181, 1003448968727, 1003489037869]
private theorem primes1001623 : known1001623.Forall Nat.Prime :=
  ⟨p1003260653617, p1003280686319, p1003320752257, p1003340785549, p1003368832049, p1003376845943, p1003428934181, p1003448968727, p1003489037869⟩

private def rows1001623 : List Row :=
  [.composite 7, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .witness 1003260653617 2 5, .composite 2, .composite 3, .composite 2,
   .composite 73, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 1003280686319 4 2, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 53,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 937, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .witness 1003320752257 2 5, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 1003340785549 5 4, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 983,
   .composite 2, .composite 3, .composite 2, .composite 61, .composite 2,
   .witness 1003368832049 2 8, .composite 2, .composite 3, .composite 2, .witness 1003376845943 4 5,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 37, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 47, .composite 2,
   .witness 1003428934181 8 7, .composite 2, .composite 3, .composite 2, .composite 67,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .witness 1003448968727 4 2, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 701, .composite 2, .composite 311, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .witness 1003489037869 7 7, .composite 2, .composite 3, .composite 2, .composite 29,
   .composite 2, .composite 7, .composite 2]

private theorem checked1001623 : adjacentBlockCheck known1001623 1001623 rows1001623 = true := by decide +kernel
private theorem block1001623 (m : ℕ) (low : 1001623 ≤ m) (high : m < 1001751)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1001623 primes1001623 1001623 rows1001623 checked1001623 m low high prime

private def known1001751 : List ℕ := [1003569178867, 1003597229183, 1003605243539, 1003617265153, 1003621272097, 1003645315979, 1003665352537, 1003681381897]
private theorem primes1001751 : known1001751.Forall Nat.Prime :=
  ⟨p1003569178867, p1003597229183, p1003605243539, p1003617265153, p1003621272097, p1003645315979, p1003665352537, p1003681381897⟩

private def rows1001751 : List Row :=
  [.composite 3, .composite 2, .composite 41, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 59, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 43, .composite 2, .composite 139, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 73, .composite 2,
   .composite 3, .composite 2, .witness 1003569178867 10 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 347, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1003597229183 4 5, .composite 2, .composite 3, .composite 2,
   .witness 1003605243539 10 4, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .witness 1003617265153 11 4, .composite 2, .witness 1003621272097 14 4, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 1003645315979 10 4, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .witness 1003665352537 2 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 241, .composite 2, .witness 1003681381897 2 5, .composite 2,
   .composite 3, .composite 2, .composite 173, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 37, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .composite 601, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 89, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked1001751 : adjacentBlockCheck known1001751 1001751 rows1001751 = true := by decide +kernel
private theorem block1001751 (m : ℕ) (low : 1001751 ≤ m) (high : m < 1001879)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1001751 primes1001751 1001751 rows1001751 checked1001751 m low high prime

private def known1001879 : List ℕ := [1003825651919, 1003869736487, 1003885767403, 1003897790801, 1003909813681, 1003957908341, 1003965924337, 1003969932067, 1003981956097]
private theorem primes1001879 : known1001879.Forall Nat.Prime :=
  ⟨p1003825651919, p1003869736487, p1003885767403, p1003897790801, p1003909813681, p1003957908341, p1003965924337, p1003969932067, p1003981956097⟩

private def rows1001879 : List Row :=
  [.composite 59, .composite 2, .composite 71, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 271, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 83,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 47, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 277, .composite 2, .witness 1003825651919 4 2, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 29, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .witness 1003869736487 4 2,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 223, .composite 2, .witness 1003885767403 10 5, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 1003897790801 2 4, .composite 2,
   .composite 3, .composite 2, .composite 31, .composite 2, .witness 1003909813681 11 8,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 359, .composite 2, .composite 113, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 1003957908341 8 7, .composite 2,
   .composite 3, .composite 2, .witness 1003965924337 2 5, .composite 2, .witness 1003969932067 10 7,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 1003981956097 2 5, .composite 2, .composite 3, .composite 2, .composite 47,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 41, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2]

private theorem checked1001879 : adjacentBlockCheck known1001879 1001879 rows1001879 = true := by decide +kernel
private theorem block1001879 (m : ℕ) (low : 1001879 ≤ m) (high : m < 1002007)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1001879 primes1001879 1001879 rows1001879 checked1001879 m low high prime

private def known1002007 : List ℕ := [1004038068109, 1004102198389, 1004126247541, 1004150297149, 1004158313927, 1004170338869, 1004186372261, 1004206414199, 1004222447873, 1004246498461]
private theorem primes1002007 : known1002007.Forall Nat.Prime :=
  ⟨p1004038068109, p1004102198389, p1004126247541, p1004150297149, p1004158313927, p1004170338869, p1004186372261, p1004206414199, p1004222447873, p1004246498461⟩

private def rows1002007 : List Row :=
  [.composite 769, .composite 2, .composite 3, .composite 2, .composite 733,
   .composite 2, .composite 31, .composite 2, .composite 3, .composite 2,
   .witness 1004038068109 7 7, .composite 2, .composite 131, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 61, .composite 2, .witness 1004102198389 5 4, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 83, .composite 2, .witness 1004126247541 7 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 1004150297149 7 7, .composite 2, .composite 3, .composite 2,
   .witness 1004158313927 4 2, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .witness 1004170338869 7 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .witness 1004186372261 7 4,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 673, .composite 2, .composite 3, .composite 2, .witness 1004206414199 4 2,
   .composite 2, .composite 283, .composite 2, .composite 3, .composite 2,
   .composite 97, .composite 2, .witness 1004222447873 2 4, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 67, .composite 2, .witness 1004246498461 7 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 11, .composite 2]

private theorem checked1002007 : adjacentBlockCheck known1002007 1002007 rows1002007 = true := by decide +kernel
private theorem block1002007 (m : ℕ) (low : 1002007 ≤ m) (high : m < 1002135)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1002007 primes1002007 1002007 rows1002007 checked1002007 m low high prime

private def known1002135 : List ℕ := [1004290592387, 1004302618021, 1004306626789, 1004350721917, 1004386800311, 1004458959521, 1004487022061, 1004499048913, 1004519093233, 1004523103061]
private theorem primes1002135 : known1002135.Forall Nat.Prime :=
  ⟨p1004290592387, p1004302618021, p1004306626789, p1004350721917, p1004386800311, p1004458959521, p1004487022061, p1004499048913, p1004519093233, p1004523103061⟩

private def rows1002135 : List Row :=
  [.composite 3, .composite 2, .composite 31, .composite 2, .composite 197,
   .composite 2, .composite 3, .composite 2, .witness 1004290592387 10 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 1004302618021 7 7,
   .composite 2, .witness 1004306626789 5 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 619, .composite 2, .composite 41, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 1004350721917 5 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 47, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 151, .composite 2, .composite 3,
   .composite 2, .witness 1004386800311 4 7, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 647, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 73, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 101, .composite 2,
   .composite 3, .composite 2, .witness 1004458959521 2 4, .composite 2, .composite 89,
   .composite 2, .composite 3, .composite 2, .composite 59, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 1004487022061 7 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 1004499048913 11 4, .composite 2, .composite 3,
   .composite 2, .composite 373, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 1004519093233 14 8, .composite 2, .witness 1004523103061 7 4,
   .composite 2, .composite 3, .composite 2]

private theorem checked1002135 : adjacentBlockCheck known1002135 1002135 rows1002135 = true := by decide +kernel
private theorem block1002135 (m : ℕ) (low : 1002135 ≤ m) (high : m < 1002263)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1002135 primes1002135 1002135 rows1002135 checked1002135 m low high prime

private def known1002263 : List ℕ := [1004531121149, 1004583239509, 1004603285381, 1004687480273, 1004691489587, 1004699508401, 1004703517739, 1004723564861, 1004727574099, 1004759650121]
private theorem primes1002263 : known1002263.Forall Nat.Prime :=
  ⟨p1004531121149, p1004583239509, p1004603285381, p1004687480273, p1004691489587, p1004699508401, p1004703517739, p1004723564861, p1004727574099, p1004759650121⟩

private def rows1002263 : List Row :=
  [.witness 1004531121149 7 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 367,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 53, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .witness 1004583239509 5 4, .composite 2, .composite 3, .composite 2,
   .composite 37, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 1004603285381 7 4, .composite 2, .composite 97, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 383, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 241, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 139, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 1004687480273 2 4, .composite 2,
   .witness 1004691489587 10 4, .composite 2, .composite 3, .composite 2, .witness 1004699508401 2 4,
   .composite 2, .witness 1004703517739 10 4, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 1004723564861 7 4, .composite 2, .witness 1004727574099 10 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 37,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 43, .composite 2, .composite 3, .composite 2, .witness 1004759650121 2 4,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 53, .composite 2]

private theorem checked1002263 : adjacentBlockCheck known1002263 1002263 rows1002263 = true := by decide +kernel
private theorem block1002263 (m : ℕ) (low : 1002263 ≤ m) (high : m < 1002391)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1002263 primes1002263 1002263 rows1002263 checked1002263 m low high prime

private def known1002391 : List ℕ := [1004811774229, 1004859890267, 1004871919477, 1004908007381, 1004920036837, 1004940086069, 1004968155353, 1004980184183, 1004992214879, 1005012264983, 1005028304933, 1005040335281]
private theorem primes1002391 : known1002391.Forall Nat.Prime :=
  ⟨p1004811774229, p1004859890267, p1004871919477, p1004908007381, p1004920036837, p1004940086069, p1004968155353, p1004980184183, p1004992214879, p1005012264983, p1005028304933, p1005040335281⟩

private def rows1002391 : List Row :=
  [.composite 13, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 421, .composite 2, .witness 1004811774229 7 7, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .composite 61, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1004859890267 10 4, .composite 2, .composite 3, .composite 2,
   .composite 79, .composite 2, .witness 1004871919477 5 4, .composite 2, .composite 3,
   .composite 2, .composite 643, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 1004908007381 7 4, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1004920036837 5 4, .composite 2, .composite 3, .composite 2,
   .composite 211, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 1004940086069 7 4, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 503, .composite 2,
   .witness 1004968155353 2 4, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1004980184183 16 2, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 1004992214879 4 7, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 103, .composite 2,
   .composite 3, .composite 2, .witness 1005012264983 4 5, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 31, .composite 2,
   .witness 1005028304933 8 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1005040335281 2 4, .composite 2]

private theorem checked1002391 : adjacentBlockCheck known1002391 1002391 rows1002391 = true := by decide +kernel
private theorem block1002391 (m : ℕ) (low : 1002391 ≤ m) (high : m < 1002519)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1002391 primes1002391 1002391 rows1002391 checked1002391 m low high prime

private def known1002519 : List ℕ := [1005052365077, 1005060385717, 1005112517797, 1005144599749, 1005160640927, 1005172671721, 1005244859117, 1005252879907]
private theorem primes1002519 : known1002519.Forall Nat.Prime :=
  ⟨p1005052365077, p1005060385717, p1005112517797, p1005144599749, p1005160640927, p1005172671721, p1005244859117, p1005252879907⟩

private def rows1002519 : List Row :=
  [.composite 3, .composite 2, .composite 13, .composite 2, .witness 1005052365077 7 8,
   .composite 2, .composite 3, .composite 2, .witness 1005060385717 5 4, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 313, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .witness 1005112517797 5 4,
   .composite 2, .composite 3, .composite 2, .composite 47, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .composite 269,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 1005144599749 5 4, .composite 2, .composite 31, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 1005160640927 4 2, .composite 2,
   .composite 3, .composite 2, .composite 773, .composite 2, .witness 1005172671721 2 7,
   .composite 2, .composite 3, .composite 2, .composite 59, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 53, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 139, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 163,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 1005244859117 8 5, .composite 2, .composite 3, .composite 2, .witness 1005252879907 10 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 919, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 677, .composite 2,
   .composite 3, .composite 2, .composite 691, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2]

private theorem checked1002519 : adjacentBlockCheck known1002519 1002519 rows1002519 = true := by decide +kernel
private theorem block1002519 (m : ℕ) (low : 1002519 ≤ m) (high : m < 1002647)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1002519 primes1002519 1002519 rows1002519 checked1002519 m low high prime

private def known1002647 : List ℕ := [1005301006583, 1005313038347, 1005365176853, 1005425338441, 1005433360343, 1005445392793, 1005449403601, 1005485502097, 1005509567947, 1005541656193, 1005545667317, 1005553689509]
private theorem primes1002647 : known1002647.Forall Nat.Prime :=
  ⟨p1005301006583, p1005313038347, p1005365176853, p1005425338441, p1005433360343, p1005445392793, p1005449403601, p1005485502097, p1005509567947, p1005541656193, p1005545667317, p1005553689509⟩

private def rows1002647 : List Row :=
  [.witness 1005301006583 4 5, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .witness 1005313038347 10 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 419, .composite 2, .composite 3, .composite 2, .composite 317,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .witness 1005365176853 8 7, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 97, .composite 2, .composite 109,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 107, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 53, .composite 2, .witness 1005425338441 13 4, .composite 2, .composite 3,
   .composite 2, .witness 1005433360343 4 5, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 1005445392793 2 7, .composite 2, .witness 1005449403601 13 4,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 29, .composite 2, .composite 3, .composite 2,
   .composite 37, .composite 2, .witness 1005485502097 2 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .witness 1005509567947 10 2,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 199,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .witness 1005541656193 11 4, .composite 2, .witness 1005545667317 8 5, .composite 2, .composite 3,
   .composite 2, .witness 1005553689509 7 4, .composite 2]

private theorem checked1002647 : adjacentBlockCheck known1002647 1002647 rows1002647 = true := by decide +kernel
private theorem block1002647 (m : ℕ) (low : 1002647 ≤ m) (high : m < 1002775)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1002647 primes1002647 1002647 rows1002647 checked1002647 m low high prime

private def known1002775 : List ℕ := [1005581767367, 1005601823207, 1005625890029, 1005641935481, 1005649958039, 1005710127761, 1005714139439, 1005722162441, 1005734196529, 1005750242597, 1005782334581, 1005794369423, 1005806404147]
private theorem primes1002775 : known1002775.Forall Nat.Prime :=
  ⟨p1005581767367, p1005601823207, p1005625890029, p1005641935481, p1005649958039, p1005710127761, p1005714139439, p1005722162441, p1005734196529, p1005750242597, p1005782334581, p1005794369423, p1005806404147⟩

private def rows1002775 : List Row :=
  [.composite 5, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 1005581767367 4 2, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .witness 1005601823207 4 2, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 43, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 1005625890029 7 8,
   .composite 2, .composite 37, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 1005641935481 2 4, .composite 2, .composite 3,
   .composite 2, .witness 1005649958039 4 2, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 101,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .witness 1005710127761 2 8, .composite 2, .witness 1005714139439 4 7, .composite 2,
   .composite 3, .composite 2, .witness 1005722162441 2 4, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .witness 1005734196529 13 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 1005750242597 8 5, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 1005782334581 8 7, .composite 2, .composite 43,
   .composite 2, .composite 3, .composite 2, .witness 1005794369423 4 5, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 1005806404147 10 2,
   .composite 2, .composite 41, .composite 2]

private theorem checked1002775 : adjacentBlockCheck known1002775 1002775 rows1002775 = true := by decide +kernel
private theorem block1002775 (m : ℕ) (low : 1002775 ≤ m) (high : m < 1002903)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1002775 primes1002775 1002775 rows1002775 checked1002775 m low high prime

private def known1002903 : List ℕ := [1005834485561, 1005842508863, 1005866578853, 1005870590759, 1005954838703, 1005966874379, 1006011005617, 1006015017769, 1006047114353]
private theorem primes1002903 : known1002903.Forall Nat.Prime :=
  ⟨p1005834485561, p1005842508863, p1005866578853, p1005870590759, p1005954838703, p1005966874379, p1006011005617, p1006015017769, p1006047114353⟩

private def rows1002903 : List Row :=
  [.composite 3, .composite 2, .composite 5, .composite 2, .composite 29,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 1005834485561 2 4, .composite 2, .composite 3, .composite 2, .witness 1005842508863 4 5,
   .composite 2, .composite 53, .composite 2, .composite 3, .composite 2,
   .composite 67, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 1005866578853 8 7, .composite 2, .witness 1005870590759 4 2, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 59, .composite 2,
   .composite 31, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 37, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 271, .composite 2,
   .witness 1005954838703 4 5, .composite 2, .composite 3, .composite 2, .composite 137,
   .composite 2, .witness 1005966874379 10 4, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 373,
   .composite 2, .composite 3, .composite 2, .witness 1006011005617 14 4, .composite 2,
   .witness 1006015017769 13 4, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 1006047114353 2 4, .composite 2, .composite 193, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 47,
   .composite 2, .composite 3, .composite 2]

private theorem checked1002903 : adjacentBlockCheck known1002903 1002903 rows1002903 = true := by decide +kernel
private theorem block1002903 (m : ℕ) (low : 1002903 ≤ m) (high : m < 1003031)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1002903 primes1002903 1002903 rows1002903 checked1002903 m low high prime

private def known1003031 : List ℕ := [1006087235341, 1006107296377, 1006183529567, 1006191554219, 1006203591241, 1006215628513, 1006227665837, 1006231678259, 1006275815681, 1006291865713]
private theorem primes1003031 : known1003031.Forall Nat.Prime :=
  ⟨p1006087235341, p1006107296377, p1006183529567, p1006191554219, p1006203591241, p1006215628513, p1006227665837, p1006231678259, p1006275815681, p1006291865713⟩

private def rows1003031 : List Row :=
  [.composite 101, .composite 2, .composite 37, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 1006087235341 7 7, .composite 2,
   .composite 3, .composite 2, .composite 971, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 1006107296377 2 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 43, .composite 2, .composite 79, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 601, .composite 2,
   .composite 3, .composite 2, .composite 157, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1006183529567 4 2, .composite 2, .composite 3, .composite 2,
   .witness 1006191554219 10 4, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 1006203591241 2 7, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .witness 1006215628513 11 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 1006227665837 8 5, .composite 2,
   .witness 1006231678259 10 4, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 103, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 109, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .witness 1006275815681 2 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 29, .composite 2,
   .witness 1006291865713 2 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 41, .composite 2, .composite 3, .composite 2,
   .composite 827, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 557, .composite 2]

private theorem checked1003031 : adjacentBlockCheck known1003031 1003031 rows1003031 = true := by decide +kernel
private theorem block1003031 (m : ℕ) (low : 1003031 ≤ m) (high : m < 1003159)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1003031 primes1003031 1003031 rows1003031 checked1003031 m low high prime

private def known1003159 : List ℕ := [1006396195081, 1006408233577, 1006412245957, 1006492503637, 1006528621079, 1006556712527, 1006568751817]
private theorem primes1003159 : known1003159.Forall Nat.Prime :=
  ⟨p1006396195081, p1006408233577, p1006412245957, p1006492503637, p1006528621079, p1006556712527, p1006568751817⟩

private def rows1003159 : List Row :=
  [.composite 71, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 167, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 587,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .witness 1006396195081 2 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 1006408233577 2 5, .composite 2, .witness 1006412245957 5 8, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 811, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 379,
   .composite 2, .composite 3, .composite 2, .composite 149, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 41, .composite 2, .composite 389, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .witness 1006492503637 5 8, .composite 2, .composite 421,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 31,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 1006528621079 4 2, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 61, .composite 2,
   .composite 3, .composite 2, .composite 97, .composite 2, .witness 1006556712527 4 2,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .witness 1006568751817 2 5, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 5, .composite 2]

private theorem checked1003159 : adjacentBlockCheck known1003159 1003159 rows1003159 = true := by decide +kernel
private theorem block1003159 (m : ℕ) (low : 1003159 ≤ m) (high : m < 1003287)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1003159 primes1003159 1003159 rows1003159 checked1003159 m low high prime

private def known1003287 : List ℕ := [1006592830673, 1006624936237, 1006685135507, 1006709215793, 1006713229189, 1006733296133, 1006737309601, 1006745336627, 1006749350107, 1006773431149, 1006805539169, 1006833634393]
private theorem primes1003287 : known1003287.Forall Nat.Prime :=
  ⟨p1006592830673, p1006624936237, p1006685135507, p1006709215793, p1006713229189, p1006733296133, p1006737309601, p1006745336627, p1006749350107, p1006773431149, p1006805539169, p1006833634393⟩

private def rows1003287 : List Row :=
  [.composite 3, .composite 2, .composite 7, .composite 2, .witness 1006592830673 2 4,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 89, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 1006624936237 5 4, .composite 2, .composite 47, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 43, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .witness 1006685135507 10 4, .composite 2, .composite 107, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 1006709215793 2 4, .composite 2, .witness 1006713229189 5 4,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .witness 1006733296133 8 7,
   .composite 2, .witness 1006737309601 2 7, .composite 2, .composite 3, .composite 2,
   .witness 1006745336627 10 4, .composite 2, .witness 1006749350107 10 2, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .witness 1006773431149 5 4,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 41, .composite 2, .composite 3, .composite 2,
   .witness 1006805539169 2 8, .composite 2, .composite 619, .composite 2, .composite 3,
   .composite 2, .composite 37, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .witness 1006833634393 11 8,
   .composite 2, .composite 3, .composite 2]

private theorem checked1003287 : adjacentBlockCheck known1003287 1003287 rows1003287 = true := by decide +kernel
private theorem block1003287 (m : ℕ) (low : 1003287 ≤ m) (high : m < 1003415)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1003287 primes1003287 1003287 rows1003287 checked1003287 m low high prime

private def known1003415 : List ℕ := [1006845675877, 1006877785481, 1006937992201, 1006950033959, 1007026298987, 1007046369269]
private theorem primes1003415 : known1003415.Forall Nat.Prime :=
  ⟨p1006845675877, p1006877785481, p1006937992201, p1006950033959, p1007026298987, p1007046369269⟩

private def rows1003415 : List Row :=
  [.composite 5, .composite 2, .witness 1006845675877 5 4, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .composite 797, .composite 2,
   .composite 3, .composite 2, .composite 127, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 1006877785481 2 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 31,
   .composite 2, .composite 139, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 281, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .witness 1006937992201 2 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 1006950033959 4 2,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 37, .composite 2, .composite 3,
   .composite 2, .composite 613, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 29, .composite 2, .composite 499,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 31, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 1007026298987 10 4, .composite 2, .composite 3,
   .composite 2, .composite 61, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 1007046369269 7 4, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 103,
   .composite 2, .composite 59, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 79, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2]

private theorem checked1003415 : adjacentBlockCheck known1003415 1003415 rows1003415 = true := by decide +kernel
private theorem block1003415 (m : ℕ) (low : 1003415 ≤ m) (high : m < 1003543)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1003415 primes1003415 1003415 rows1003415 checked1003415 m low high prime

theorem group999447 (m : ℕ) (low : 999447 ≤ m) (high : m < 1003543)
    (prime : m.Prime) : AdjacentRepresented m := by
  by_cases h1001495 : m < 1001495
  ·
    by_cases h1000471 : m < 1000471
    ·
      by_cases h999959 : m < 999959
      ·
        by_cases h999703 : m < 999703
        ·
          by_cases h999575 : m < 999575
          ·
            exact block999447 m low h999575 prime
          ·
            exact block999575 m (Nat.le_of_not_gt h999575) h999703 prime
        ·
          by_cases h999831 : m < 999831
          ·
            exact block999703 m (Nat.le_of_not_gt h999703) h999831 prime
          ·
            exact block999831 m (Nat.le_of_not_gt h999831) h999959 prime
      ·
        by_cases h1000215 : m < 1000215
        ·
          by_cases h1000087 : m < 1000087
          ·
            exact block999959 m (Nat.le_of_not_gt h999959) h1000087 prime
          ·
            exact block1000087 m (Nat.le_of_not_gt h1000087) h1000215 prime
        ·
          by_cases h1000343 : m < 1000343
          ·
            exact block1000215 m (Nat.le_of_not_gt h1000215) h1000343 prime
          ·
            exact block1000343 m (Nat.le_of_not_gt h1000343) h1000471 prime
    ·
      by_cases h1000983 : m < 1000983
      ·
        by_cases h1000727 : m < 1000727
        ·
          by_cases h1000599 : m < 1000599
          ·
            exact block1000471 m (Nat.le_of_not_gt h1000471) h1000599 prime
          ·
            exact block1000599 m (Nat.le_of_not_gt h1000599) h1000727 prime
        ·
          by_cases h1000855 : m < 1000855
          ·
            exact block1000727 m (Nat.le_of_not_gt h1000727) h1000855 prime
          ·
            exact block1000855 m (Nat.le_of_not_gt h1000855) h1000983 prime
      ·
        by_cases h1001239 : m < 1001239
        ·
          by_cases h1001111 : m < 1001111
          ·
            exact block1000983 m (Nat.le_of_not_gt h1000983) h1001111 prime
          ·
            exact block1001111 m (Nat.le_of_not_gt h1001111) h1001239 prime
        ·
          by_cases h1001367 : m < 1001367
          ·
            exact block1001239 m (Nat.le_of_not_gt h1001239) h1001367 prime
          ·
            exact block1001367 m (Nat.le_of_not_gt h1001367) h1001495 prime
  ·
    by_cases h1002519 : m < 1002519
    ·
      by_cases h1002007 : m < 1002007
      ·
        by_cases h1001751 : m < 1001751
        ·
          by_cases h1001623 : m < 1001623
          ·
            exact block1001495 m (Nat.le_of_not_gt h1001495) h1001623 prime
          ·
            exact block1001623 m (Nat.le_of_not_gt h1001623) h1001751 prime
        ·
          by_cases h1001879 : m < 1001879
          ·
            exact block1001751 m (Nat.le_of_not_gt h1001751) h1001879 prime
          ·
            exact block1001879 m (Nat.le_of_not_gt h1001879) h1002007 prime
      ·
        by_cases h1002263 : m < 1002263
        ·
          by_cases h1002135 : m < 1002135
          ·
            exact block1002007 m (Nat.le_of_not_gt h1002007) h1002135 prime
          ·
            exact block1002135 m (Nat.le_of_not_gt h1002135) h1002263 prime
        ·
          by_cases h1002391 : m < 1002391
          ·
            exact block1002263 m (Nat.le_of_not_gt h1002263) h1002391 prime
          ·
            exact block1002391 m (Nat.le_of_not_gt h1002391) h1002519 prime
    ·
      by_cases h1003031 : m < 1003031
      ·
        by_cases h1002775 : m < 1002775
        ·
          by_cases h1002647 : m < 1002647
          ·
            exact block1002519 m (Nat.le_of_not_gt h1002519) h1002647 prime
          ·
            exact block1002647 m (Nat.le_of_not_gt h1002647) h1002775 prime
        ·
          by_cases h1002903 : m < 1002903
          ·
            exact block1002775 m (Nat.le_of_not_gt h1002775) h1002903 prime
          ·
            exact block1002903 m (Nat.le_of_not_gt h1002903) h1003031 prime
      ·
        by_cases h1003287 : m < 1003287
        ·
          by_cases h1003159 : m < 1003159
          ·
            exact block1003031 m (Nat.le_of_not_gt h1003031) h1003159 prime
          ·
            exact block1003159 m (Nat.le_of_not_gt h1003159) h1003287 prime
        ·
          by_cases h1003415 : m < 1003415
          ·
            exact block1003287 m (Nat.le_of_not_gt h1003287) h1003415 prime
          ·
            exact block1003415 m (Nat.le_of_not_gt h1003415) high prime


end AdjacentData
end SunA154258.SquareCertificate
