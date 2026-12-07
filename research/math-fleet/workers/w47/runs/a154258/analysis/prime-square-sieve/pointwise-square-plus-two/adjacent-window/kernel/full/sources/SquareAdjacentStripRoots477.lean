import AdjacentCertificate
import SquareAdjacentStripPrimesD02S128
import SquareAdjacentStripPrimesD03S206
import SquareAdjacentStripPrimesD04S137
import SquareAdjacentStripPrimesD05S051
import SquareAdjacentStripPrimesD06S013
import SquareAdjacentStripPrimesD07S002

namespace SunA154258.SquareCertificate
namespace AdjacentData

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private def known1953815 : List ℕ := [3817416500017, 3817424315233, 3817447761217, 3817486837919, 3817557176441, 3817580622743, 3817604069159, 3817729117793, 3817768195877]
private theorem primes1953815 : known1953815.Forall Nat.Prime :=
  ⟨p3817416500017, p3817424315233, p3817447761217, p3817486837919, p3817557176441, p3817580622743, p3817604069159, p3817729117793, p3817768195877⟩

private def rows1953815 : List Row :=
  [.composite 5, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .witness 3817416500017 2 5, .composite 2, .witness 3817424315233 11 4, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .witness 3817447761217 2 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3817486837919 4 2,
   .composite 2, .composite 479, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 601, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .witness 3817557176441 2 4, .composite 2, .composite 37,
   .composite 2, .composite 3, .composite 2, .witness 3817580622743 4 5, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3817604069159 4 2,
   .composite 2, .composite 97, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 43, .composite 2, .composite 3,
   .composite 2, .composite 163, .composite 2, .composite 113, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 331, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 31,
   .composite 2, .witness 3817729117793 2 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 79, .composite 2, .composite 3,
   .composite 2, .witness 3817768195877 8 5, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 139, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 41, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2]

private theorem checked1953815 : adjacentBlockCheck known1953815 1953815 rows1953815 = true := by decide +kernel
private theorem block1953815 (m : ℕ) (low : 1953815 ≤ m) (high : m < 1953943)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1953815 primes1953815 1953815 rows1953815 checked1953815 m low high prime

private def known1953943 : List ℕ := [3817893247171, 3817916694593, 3817987037063, 3818026116467, 3818049564227, 3818127723997, 3818244964921]
private theorem primes1953943 : known1953943.Forall Nat.Prime :=
  ⟨p3817893247171, p3817916694593, p3817987037063, p3818026116467, p3818049564227, p3818127723997, p3818244964921⟩

private def rows1953943 : List Row :=
  [.witness 3817893247171 10 5, .composite 2, .composite 3, .composite 2, .composite 389,
   .composite 2, .witness 3817916694593 2 4, .composite 2, .composite 3, .composite 2,
   .composite 829, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3817987037063 4 5,
   .composite 2, .composite 3, .composite 2, .composite 257, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3818026116467 10 4,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .witness 3818049564227 10 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 439, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 3818127723997 5 4, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 1283, .composite 2, .composite 3, .composite 2,
   .composite 61, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 41, .composite 2, .composite 59, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 1201,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .witness 3818244964921 2 7, .composite 2, .composite 3, .composite 2, .composite 359,
   .composite 2, .composite 617, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 887, .composite 2,
   .composite 683, .composite 2, .composite 3, .composite 2, .composite 167,
   .composite 2, .composite 13, .composite 2]

private theorem checked1953943 : adjacentBlockCheck known1953943 1953943 rows1953943 = true := by decide +kernel
private theorem block1953943 (m : ℕ) (low : 1953943 ≤ m) (high : m < 1954071)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1953943 primes1953943 1953943 rows1953943 checked1953943 m low high prime

private def known1954071 : List ℕ := [3818456003507, 3818495085407, 3818549800297, 3818706130747, 3818713947401, 3818729580647, 3818737397269, 3818807747149, 3818846830961, 3818870281223]
private theorem primes1954071 : known1954071.Forall Nat.Prime :=
  ⟨p3818456003507, p3818495085407, p3818549800297, p3818706130747, p3818713947401, p3818729580647, p3818737397269, p3818807747149, p3818846830961, p3818870281223⟩

private def rows1954071 : List Row :=
  [.composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 883, .composite 2,
   .composite 37, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3818456003507 10 4, .composite 2, .composite 3, .composite 2,
   .composite 151, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .witness 3818495085407 4 2, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 113, .composite 2,
   .witness 3818549800297 2 5, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 587, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 433, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .witness 3818706130747 10 2, .composite 2, .witness 3818713947401 2 4, .composite 2, .composite 3,
   .composite 2, .witness 3818729580647 4 2, .composite 2, .witness 3818737397269 5 4, .composite 2,
   .composite 3, .composite 2, .composite 53, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 233, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3818807747149 7 7, .composite 2, .composite 3, .composite 2,
   .composite 271, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 3818846830961 2 4, .composite 2, .composite 67, .composite 2,
   .composite 3, .composite 2, .witness 3818870281223 4 5, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked1954071 : adjacentBlockCheck known1954071 1954071 rows1954071 = true := by decide +kernel
private theorem block1954071 (m : ℕ) (low : 1954071 ≤ m) (high : m < 1954199)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1954071 primes1954071 1954071 rows1954071 checked1954071 m low high prime

private def known1954199 : List ℕ := [3818964083063, 3819018801121, 3819042248159, 3819081336997, 3819182958433, 3819206409797, 3819245495509, 3819253312513, 3819276764197, 3819292398547, 3819339301781, 3819362753753]
private theorem primes1954199 : known1954199.Forall Nat.Prime :=
  ⟨p3818964083063, p3819018801121, p3819042248159, p3819081336997, p3819182958433, p3819206409797, p3819245495509, p3819253312513, p3819276764197, p3819292398547, p3819339301781, p3819362753753⟩

private def rows1954199 : List Row :=
  [.composite 13, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 47,
   .composite 2, .composite 3, .composite 2, .witness 3818964083063 4 5, .composite 2,
   .composite 103, .composite 2, .composite 3, .composite 2, .composite 29,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 37, .composite 2, .witness 3819018801121 13 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3819042248159 16 10, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .composite 227,
   .composite 2, .composite 3, .composite 2, .witness 3819081336997 5 4, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 97, .composite 2, .composite 109, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .witness 3819182958433 11 4,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .witness 3819206409797 8 5, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3819245495509 5 4, .composite 2, .witness 3819253312513 2 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3819276764197 5 4, .composite 2,
   .composite 3, .composite 2, .witness 3819292398547 10 2, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 43, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3819339301781 8 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3819362753753 2 4, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2]

private theorem checked1954199 : adjacentBlockCheck known1954199 1954199 rows1954199 = true := by decide +kernel
private theorem block1954199 (m : ℕ) (low : 1954199 ≤ m) (high : m < 1954327)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1954199 primes1954199 1954199 rows1954199 checked1954199 m low high prime

private def known1954327 : List ℕ := [3819394022921, 3819456561461, 3819480013621, 3819511283437, 3819526917649, 3819534735691, 3819550370677, 3819558187993, 3819573822313, 3819628545599, 3819644180873, 3819722356859, 3819769262921, 3819784898327, 3819839622311]
private theorem primes1954327 : known1954327.Forall Nat.Prime :=
  ⟨p3819394022921, p3819456561461, p3819480013621, p3819511283437, p3819526917649, p3819534735691, p3819550370677, p3819558187993, p3819573822313, p3819628545599, p3819644180873, p3819722356859, p3819769262921, p3819784898327, p3819839622311⟩

private def rows1954327 : List Row :=
  [.witness 3819394022921 2 4, .composite 2, .composite 3, .composite 2, .composite 487,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .witness 3819456561461 8 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3819480013621 7 7, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3819511283437 5 4, .composite 2, .composite 3, .composite 2, .witness 3819526917649 13 8,
   .composite 2, .witness 3819534735691 10 5, .composite 2, .composite 3, .composite 2,
   .witness 3819550370677 5 4, .composite 2, .witness 3819558187993 2 7, .composite 2, .composite 3,
   .composite 2, .witness 3819573822313 14 8, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3819628545599 4 7, .composite 2, .composite 3, .composite 2, .witness 3819644180873 2 4,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 1171, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 641, .composite 2, .witness 3819722356859 10 4,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 71, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 3819769262921 2 4, .composite 2, .composite 3, .composite 2,
   .witness 3819784898327 4 2, .composite 2, .composite 41, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .witness 3819839622311 4 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 37,
   .composite 2, .composite 97, .composite 2]

private theorem checked1954327 : adjacentBlockCheck known1954327 1954327 rows1954327 = true := by decide +kernel
private theorem block1954327 (m : ℕ) (low : 1954327 ≤ m) (high : m < 1954455)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1954327 primes1954327 1954327 rows1954327 checked1954327 m low high prime

private def known1954455 : List ℕ := [3820003797263, 3820019433161, 3820027251113, 3820160157521, 3820191429959, 3820238338837, 3820277429807, 3820355612317]
private theorem primes1954455 : known1954455.Forall Nat.Prime :=
  ⟨p3820003797263, p3820019433161, p3820027251113, p3820160157521, p3820191429959, p3820238338837, p3820277429807, p3820355612317⟩

private def rows1954455 : List Row :=
  [.composite 3, .composite 2, .composite 31, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 53, .composite 2, .witness 3820003797263 4 5, .composite 2,
   .composite 3, .composite 2, .witness 3820019433161 2 4, .composite 2, .witness 3820027251113 2 4,
   .composite 2, .composite 3, .composite 2, .composite 59, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 677,
   .composite 2, .composite 61, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 3820160157521 2 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 89,
   .composite 2, .witness 3820191429959 4 2, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .witness 3820238338837 5 4, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .witness 3820277429807 4 2, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 71,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 83, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .witness 3820355612317 5 4, .composite 2,
   .composite 3, .composite 2, .composite 661, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2]

private theorem checked1954455 : adjacentBlockCheck known1954455 1954455 rows1954455 = true := by decide +kernel
private theorem block1954455 (m : ℕ) (low : 1954455 ≤ m) (high : m < 1954583)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1954455 primes1954455 1954455 rows1954455 checked1954455 m low high prime

private def known1954583 : List ℕ := [3820449432407, 3820488523921, 3820511979749, 3820543253629, 3820566709051, 3820613620301, 3820652713193, 3820699624909, 3820769993039, 3820816905461, 3820848180577, 3820887274669]
private theorem primes1954583 : known1954583.Forall Nat.Prime :=
  ⟨p3820449432407, p3820488523921, p3820511979749, p3820543253629, p3820566709051, p3820613620301, p3820652713193, p3820699624909, p3820769993039, p3820816905461, p3820848180577, p3820887274669⟩

private def rows1954583 : List Row :=
  [.composite 499, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 67, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3820449432407 4 2,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3820488523921 11 8,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .witness 3820511979749 7 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 181, .composite 2, .witness 3820543253629 5 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3820566709051 10 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 541, .composite 2, .composite 3, .composite 2, .composite 233,
   .composite 2, .witness 3820613620301 7 4, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3820652713193 2 4, .composite 2, .composite 43, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 127,
   .composite 2, .composite 3, .composite 2, .witness 3820699624909 5 4, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 307, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3820769993039 4 2, .composite 2, .composite 283, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 3820816905461 7 4, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 79,
   .composite 2, .witness 3820848180577 2 5, .composite 2, .composite 3, .composite 2,
   .composite 421, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3820887274669 5 4, .composite 2]

private theorem checked1954583 : adjacentBlockCheck known1954583 1954583 rows1954583 = true := by decide +kernel
private theorem block1954583 (m : ℕ) (low : 1954583 ≤ m) (high : m < 1954711)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1954583 primes1954583 1954583 rows1954583 checked1954583 m low high prime

private def known1954711 : List ℕ := [3820918549993, 3821012377069, 3821059290947, 3821082748037, 3821098386167, 3821121843349, 3821286045697, 3821317322377]
private theorem primes1954711 : known1954711.Forall Nat.Prime :=
  ⟨p3820918549993, p3821012377069, p3821059290947, p3821082748037, p3821098386167, p3821121843349, p3821286045697, p3821317322377⟩

private def rows1954711 : List Row :=
  [.composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3820918549993 11 4, .composite 2, .composite 3, .composite 2,
   .composite 73, .composite 2, .composite 271, .composite 2, .composite 3,
   .composite 2, .composite 173, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .witness 3821012377069 5 4, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .composite 241, .composite 2, .witness 3821059290947 10 4, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 3821082748037 8 5, .composite 2,
   .composite 3, .composite 2, .witness 3821098386167 4 2, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3821121843349 5 4, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 239, .composite 2, .composite 107, .composite 2, .composite 3,
   .composite 2, .composite 113, .composite 2, .composite 277, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 821, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 157, .composite 2, .composite 3, .composite 2,
   .witness 3821286045697 2 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 857, .composite 2, .witness 3821317322377 14 4, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 31, .composite 2,
   .composite 197, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 103, .composite 2]

private theorem checked1954711 : adjacentBlockCheck known1954711 1954711 rows1954711 = true := by decide +kernel
private theorem block1954711 (m : ℕ) (low : 1954711 ≤ m) (high : m < 1954839)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1954711 primes1954711 1954711 rows1954711 checked1954711 m low high prime

private def known1954839 : List ℕ := [3821528445949, 3821544084959, 3821591002301, 3821661378637, 3821763034487, 3821802133187, 3821833412347, 3821856871837, 3821880331307]
private theorem primes1954839 : known1954839.Forall Nat.Prime :=
  ⟨p3821528445949, p3821544084959, p3821591002301, p3821661378637, p3821763034487, p3821802133187, p3821833412347, p3821856871837, p3821880331307⟩

private def rows1954839 : List Row :=
  [.composite 3, .composite 2, .composite 7, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 67, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 61, .composite 2,
   .composite 3, .composite 2, .composite 47, .composite 2, .witness 3821528445949 7 7,
   .composite 2, .composite 3, .composite 2, .witness 3821544084959 4 7, .composite 2,
   .composite 263, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3821591002301 7 4, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 727,
   .composite 2, .composite 3, .composite 2, .witness 3821661378637 5 4, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 131,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 29, .composite 2, .composite 41, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .witness 3821763034487 4 2,
   .composite 2, .composite 3, .composite 2, .composite 337, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3821802133187 10 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .witness 3821833412347 10 2, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3821856871837 5 4, .composite 2,
   .composite 3, .composite 2, .composite 719, .composite 2, .witness 3821880331307 10 4,
   .composite 2, .composite 3, .composite 2]

private theorem checked1954839 : adjacentBlockCheck known1954839 1954839 rows1954839 = true := by decide +kernel
private theorem block1954839 (m : ℕ) (low : 1954839 ≤ m) (high : m < 1954967)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1954839 primes1954839 1954839 rows1954839 checked1954839 m low high prime

private def known1954967 : List ℕ := [3821974170107, 3821989808927, 3822107110429, 3822130570703, 3822154030921, 3822208772201, 3822302614861]
private theorem primes1954967 : known1954967.Forall Nat.Prime :=
  ⟨p3821974170107, p3821989808927, p3822107110429, p3822130570703, p3822154030921, p3822208772201, p3822302614861⟩

private def rows1954967 : List Row :=
  [.composite 7, .composite 2, .composite 37, .composite 2, .composite 3,
   .composite 2, .composite 229, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3821974170107 10 4, .composite 2, .composite 3, .composite 2, .witness 3821989808927 16 7,
   .composite 2, .composite 67, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 257, .composite 2, .composite 3,
   .composite 2, .composite 41, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 53,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .witness 3822107110429 5 4,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 3822130570703 4 5, .composite 2, .composite 149, .composite 2, .composite 3,
   .composite 2, .witness 3822154030921 2 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 251, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3822208772201 2 4, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 601, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 47, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .witness 3822302614861 7 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 31, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 1277, .composite 2, .composite 701, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2]

private theorem checked1954967 : adjacentBlockCheck known1954967 1954967 rows1954967 = true := by decide +kernel
private theorem block1954967 (m : ℕ) (low : 1954967 ≤ m) (high : m < 1955095)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1954967 primes1954967 1954967 rows1954967 checked1954967 m low high prime

private def known1955095 : List ℕ := [3822412099757, 3822466842757, 3822505945127, 3822537227083, 3822560688767, 3822576329879, 3822724922021, 3822740563487, 3822795308807, 3822818771131]
private theorem primes1955095 : known1955095.Forall Nat.Prime :=
  ⟨p3822412099757, p3822466842757, p3822505945127, p3822537227083, p3822560688767, p3822576329879, p3822724922021, p3822740563487, p3822795308807, p3822818771131⟩

private def rows1955095 : List Row :=
  [.composite 5, .composite 2, .composite 3, .composite 2, .witness 3822412099757 8 5,
   .composite 2, .composite 461, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 61, .composite 2, .witness 3822466842757 5 4, .composite 2,
   .composite 3, .composite 2, .composite 37, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .witness 3822505945127 4 2, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .witness 3822537227083 10 5, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3822560688767 4 2, .composite 2, .composite 3,
   .composite 2, .witness 3822576329879 4 2, .composite 2, .composite 1123, .composite 2,
   .composite 3, .composite 2, .composite 607, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 73,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 41, .composite 2, .composite 3,
   .composite 2, .composite 79, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 3822724922021 7 4,
   .composite 2, .composite 3, .composite 2, .witness 3822740563487 4 2, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 293,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3822795308807 4 2, .composite 2, .composite 3,
   .composite 2, .composite 31, .composite 2, .witness 3822818771131 10 5, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .composite 29,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 17, .composite 2]

private theorem checked1955095 : adjacentBlockCheck known1955095 1955095 rows1955095 = true := by decide +kernel
private theorem block1955095 (m : ℕ) (low : 1955095 ≤ m) (high : m < 1955223)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1955095 primes1955095 1955095 rows1955095 checked1955095 m low high prime

private def known1955223 : List ℕ := [3822951726157, 3823006472947, 3823115967787, 3823123788907, 3823147252361, 3823170698131, 3823327140881]
private theorem primes1955223 : known1955223.Forall Nat.Prime :=
  ⟨p3822951726157, p3823006472947, p3823115967787, p3823123788907, p3823147252361, p3823170698131, p3823327140881⟩

private def rows1955223 : List Row :=
  [.composite 3, .composite 2, .composite 5, .composite 2, .composite 1259,
   .composite 2, .composite 3, .composite 2, .composite 83, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3822951726157 5 4,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 991, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 41, .composite 2, .witness 3823006472947 10 2, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 311,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 31, .composite 2, .composite 3, .composite 2, .composite 29,
   .composite 2, .composite 71, .composite 2, .composite 3, .composite 2,
   .composite 617, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3823115967787 10 2, .composite 2, .witness 3823123788907 10 2, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3823147252361 2 4,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .witness 3823170698131 22 4, .composite 2, .composite 3, .composite 2, .composite 587,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 313, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 811, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 53, .composite 2, .composite 3, .composite 2,
   .witness 3823327140881 2 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 37, .composite 2, .composite 47, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2]

private theorem checked1955223 : adjacentBlockCheck known1955223 1955223 rows1955223 = true := by decide +kernel
private theorem block1955223 (m : ℕ) (low : 1955223 ≤ m) (high : m < 1955351)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1955223 primes1955223 1955223 rows1955223 checked1955223 m low high prime

private def known1955351 : List ℕ := [3823514853541, 3823546140877, 3823585249021, 3823616535481, 3823655643869, 3823851184079]
private theorem primes1955351 : known1955351.Forall Nat.Prime :=
  ⟨p3823514853541, p3823546140877, p3823585249021, p3823616535481, p3823655643869, p3823851184079⟩

private def rows1955351 : List Row :=
  [.composite 109, .composite 2, .composite 809, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 643, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 1093, .composite 2, .composite 3, .composite 2,
   .witness 3823514853541 17 5, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 3823546140877 5 8, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3823585249021 7 7, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3823616535481 2 7, .composite 2, .composite 3, .composite 2,
   .composite 71, .composite 2, .composite 37, .composite 2, .composite 3,
   .composite 2, .witness 3823655643869 7 4, .composite 2, .composite 89, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 229, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 29, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .composite 577, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3823851184079 16 10, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 61, .composite 2]

private theorem checked1955351 : adjacentBlockCheck known1955351 1955351 rows1955351 = true := by decide +kernel
private theorem block1955351 (m : ℕ) (low : 1955351 ≤ m) (high : m < 1955479)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1955351 primes1955351 1955351 rows1955351 checked1955351 m low high prime

private def known1955479 : List ℕ := [3823937229109, 3823945051057, 3823984160993, 3824007627029, 3824015449027, 3824062381397, 3824101491941, 3824109314063, 3824132779367, 3824148424753, 3824289224087, 3824320514557, 3824343981481]
private theorem primes1955479 : known1955479.Forall Nat.Prime :=
  ⟨p3823937229109, p3823945051057, p3823984160993, p3824007627029, p3824015449027, p3824062381397, p3824101491941, p3824109314063, p3824132779367, p3824148424753, p3824289224087, p3824320514557, p3824343981481⟩

private def rows1955479 : List Row :=
  [.composite 281, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3823937229109 5 4, .composite 2, .witness 3823945051057 2 5, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 523, .composite 2,
   .composite 3, .composite 2, .witness 3823984160993 2 4, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .witness 3824007627029 7 4, .composite 2,
   .witness 3824015449027 10 2, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 937, .composite 2, .witness 3824062381397 8 5, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 3824101491941 7 4, .composite 2, .witness 3824109314063 4 5,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .witness 3824132779367 16 7, .composite 2, .composite 3, .composite 2, .witness 3824148424753 11 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 1151, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 29, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 83,
   .composite 2, .composite 3, .composite 2, .composite 769, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 31,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3824289224087 16 7, .composite 2, .composite 499, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3824320514557 5 4, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .witness 3824343981481 2 7,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 61, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 5, .composite 2]

private theorem checked1955479 : adjacentBlockCheck known1955479 1955479 rows1955479 = true := by decide +kernel
private theorem block1955479 (m : ℕ) (low : 1955479 ≤ m) (high : m < 1955607)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1955479 primes1955479 1955479 rows1955479 checked1955479 m low high prime

private def known1955607 : List ℕ := [3824406560879, 3824500430501, 3824531720879, 3824649060217, 3824711641967, 3824735110187, 3824805514993]
private theorem primes1955607 : known1955607.Forall Nat.Prime :=
  ⟨p3824406560879, p3824500430501, p3824531720879, p3824649060217, p3824711641967, p3824735110187, p3824805514993⟩

private def rows1955607 : List Row :=
  [.composite 3, .composite 2, .witness 3824406560879 4 2, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 97, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 47, .composite 2, .composite 3, .composite 2,
   .composite 557, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .witness 3824500430501 8 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 3824531720879 4 2,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 53, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 41, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 193, .composite 2, .witness 3824649060217 2 5,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 401, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 43, .composite 2, .composite 3, .composite 2,
   .witness 3824711641967 4 2, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .witness 3824735110187 10 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 131, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .witness 3824805514993 11 8,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .composite 47, .composite 2, .composite 1217, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 83, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2]

private theorem checked1955607 : adjacentBlockCheck known1955607 1955607 rows1955607 = true := by decide +kernel
private theorem block1955607 (m : ℕ) (low : 1955607 ≤ m) (high : m < 1955735)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1955607 primes1955607 1955607 rows1955607 checked1955607 m low high prime

private def known1955735 : List ℕ := [3824946327947, 3825001089113, 3825040204379, 3825048027527, 3825063673489, 3825157551599, 3825188844241, 3825227960707, 3825259253909, 3825274900541, 3825306193901]
private theorem primes1955735 : known1955735.Forall Nat.Prime :=
  ⟨p3824946327947, p3825001089113, p3825040204379, p3825048027527, p3825063673489, p3825157551599, p3825188844241, p3825227960707, p3825259253909, p3825274900541, p3825306193901⟩

private def rows1955735 : List Row :=
  [.composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 41, .composite 2, .composite 73, .composite 2,
   .composite 3, .composite 2, .witness 3824946327947 10 4, .composite 2, .composite 157,
   .composite 2, .composite 3, .composite 2, .composite 53, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .witness 3825001089113 2 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .witness 3825040204379 10 4, .composite 2, .witness 3825048027527 4 2, .composite 2,
   .composite 3, .composite 2, .witness 3825063673489 13 4, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 37, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 59, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 67, .composite 2, .composite 3,
   .composite 2, .witness 3825157551599 4 2, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 3825188844241 13 4,
   .composite 2, .composite 3, .composite 2, .composite 283, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3825227960707 10 2,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3825259253909 7 4, .composite 2, .composite 3,
   .composite 2, .witness 3825274900541 7 4, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .witness 3825306193901 7 4,
   .composite 2, .composite 3, .composite 2, .composite 61, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 37, .composite 2, .composite 3,
   .composite 2, .composite 433, .composite 2]

private theorem checked1955735 : adjacentBlockCheck known1955735 1955735 rows1955735 = true := by decide +kernel
private theorem block1955735 (m : ℕ) (low : 1955735 ≤ m) (high : m < 1955863)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1955735 primes1955735 1955735 rows1955735 checked1955735 m low high prime

private def known1955863 : List ℕ := [3825439192121, 3825493955783, 3825517427447, 3825697371709, 3825767785681, 3825775609661, 3825846024503, 3825869495761]
private theorem primes1955863 : known1955863.Forall Nat.Prime :=
  ⟨p3825439192121, p3825493955783, p3825517427447, p3825697371709, p3825767785681, p3825775609661, p3825846024503, p3825869495761⟩

private def rows1955863 : List Row :=
  [.composite 7, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 139, .composite 2, .composite 3, .composite 2,
   .witness 3825439192121 2 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 647, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3825493955783 16 2,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 3825517427447 4 2, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 151, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 59, .composite 2, .composite 1051, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 149, .composite 2, .composite 3, .composite 2, .composite 127,
   .composite 2, .composite 853, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3825697371709 5 4, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 1097, .composite 2,
   .composite 89, .composite 2, .composite 3, .composite 2, .witness 3825767785681 2 7,
   .composite 2, .witness 3825775609661 7 4, .composite 2, .composite 3, .composite 2,
   .composite 29, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 199, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3825846024503 4 5,
   .composite 2, .composite 3, .composite 2, .composite 383, .composite 2,
   .witness 3825869495761 11 8, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 7, .composite 2]

private theorem checked1955863 : adjacentBlockCheck known1955863 1955863 rows1955863 = true := by decide +kernel
private theorem block1955863 (m : ℕ) (low : 1955863 ≤ m) (high : m < 1955991)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1955863 primes1955863 1955863 rows1955863 checked1955863 m low high prime

private def known1955991 : List ℕ := [3825939911999, 3825979032059, 3826049448839, 3826119866039, 3826127690323, 3826284175843, 3826292000261, 3826362419857]
private theorem primes1955991 : known1955991.Forall Nat.Prime :=
  ⟨p3825939911999, p3825979032059, p3826049448839, p3826119866039, p3826127690323, p3826284175843, p3826292000261, p3826362419857⟩

private def rows1955991 : List Row :=
  [.composite 3, .composite 2, .composite 13, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 47, .composite 2,
   .witness 3825939911999 4 2, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 31, .composite 2, .composite 3, .composite 2,
   .witness 3825979032059 10 4, .composite 2, .composite 197, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 461, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3826049448839 4 2, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 281, .composite 2, .composite 251, .composite 2, .composite 3,
   .composite 2, .witness 3826119866039 4 7, .composite 2, .witness 3826127690323 10 5, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 83, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 101, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 1319, .composite 2, .composite 29, .composite 2,
   .composite 3, .composite 2, .composite 613, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3826284175843 10 5, .composite 2,
   .witness 3826292000261 7 4, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 1013, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .witness 3826362419857 2 5, .composite 2,
   .composite 3, .composite 2, .composite 43, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked1955991 : adjacentBlockCheck known1955991 1955991 rows1955991 = true := by decide +kernel
private theorem block1955991 (m : ℕ) (low : 1955991 ≤ m) (high : m < 1956119)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1955991 primes1955991 1955991 rows1955991 checked1955991 m low high prime

private def known1956119 : List ℕ := [3826565857753, 3826597156559, 3826636279997, 3826730176393, 3826761476513, 3826784951027, 3826871025119]
private theorem primes1956119 : known1956119.Forall Nat.Prime :=
  ⟨p3826565857753, p3826597156559, p3826636279997, p3826730176393, p3826761476513, p3826784951027, p3826871025119⟩

private def rows1956119 : List Row :=
  [.composite 11, .composite 2, .composite 71, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .composite 31, .composite 2, .composite 739,
   .composite 2, .composite 3, .composite 2, .composite 29, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 41, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 3826565857753 2 7, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 503, .composite 2,
   .witness 3826597156559 4 2, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3826636279997 8 5, .composite 2, .composite 73, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 47, .composite 2,
   .composite 3, .composite 2, .composite 359, .composite 2, .composite 31,
   .composite 2, .composite 3, .composite 2, .composite 241, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3826730176393 14 8,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 61, .composite 2, .witness 3826761476513 2 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3826784951027 10 4, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 109,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 41,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3826871025119 4 2, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2]

private theorem checked1956119 : adjacentBlockCheck known1956119 1956119 rows1956119 = true := by decide +kernel
private theorem block1956119 (m : ℕ) (low : 1956119 ≤ m) (high : m < 1956247)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1956119 primes1956119 1956119 rows1956119 checked1956119 m low high prime

private def known1956247 : List ℕ := [3826941450023, 3827058826291, 3827066651519, 3827105776873, 3827160553967, 3827199680309, 3827223156217, 3827254457549, 3827270106661, 3827340536641]
private theorem primes1956247 : known1956247.Forall Nat.Prime :=
  ⟨p3826941450023, p3827058826291, p3827066651519, p3827105776873, p3827160553967, p3827199680309, p3827223156217, p3827254457549, p3827270106661, p3827340536641⟩

private def rows1956247 : List Row :=
  [.composite 409, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .witness 3826941450023 4 5, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 59, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 823,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 79, .composite 2, .composite 3, .composite 2, .composite 47,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 3827058826291 10 5, .composite 2, .witness 3827066651519 4 2, .composite 2, .composite 3,
   .composite 2, .composite 449, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3827105776873 11 8, .composite 2, .composite 37,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 593, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 3827160553967 4 2, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 743, .composite 2, .composite 3,
   .composite 2, .witness 3827199680309 7 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3827223156217 2 5, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3827254457549 7 4, .composite 2, .composite 3, .composite 2, .witness 3827270106661 17 5,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 229, .composite 2, .composite 271, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3827340536641 13 4, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 43,
   .composite 2, .composite 19, .composite 2]

private theorem checked1956247 : adjacentBlockCheck known1956247 1956247 rows1956247 = true := by decide +kernel
private theorem block1956247 (m : ℕ) (low : 1956247 ≤ m) (high : m < 1956375)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1956247 primes1956247 1956247 rows1956247 checked1956247 m low high prime

private def known1956375 : List ℕ := [3827465744441, 3827575303553, 3827622257737, 3827630083477, 3827653560551, 3827817903341]
private theorem primes1956375 : known1956375.Forall Nat.Prime :=
  ⟨p3827465744441, p3827575303553, p3827622257737, p3827630083477, p3827653560551, p3827817903341⟩

private def rows1956375 : List Row :=
  [.composite 3, .composite 2, .composite 17, .composite 2, .composite 31,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 53,
   .composite 2, .witness 3827465744441 2 8, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 41, .composite 2, .composite 3,
   .composite 2, .composite 1321, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .composite 197, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 191, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3827575303553 2 4,
   .composite 2, .composite 863, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .witness 3827622257737 2 5, .composite 2, .witness 3827630083477 5 4, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 3827653560551 4 7,
   .composite 2, .composite 3, .composite 2, .composite 821, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 43, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 773, .composite 2,
   .composite 3, .composite 2, .composite 67, .composite 2, .composite 47,
   .composite 2, .composite 3, .composite 2, .composite 73, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 3827817903341 7 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 701, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 137, .composite 2, .composite 59,
   .composite 2, .composite 3, .composite 2]

private theorem checked1956375 : adjacentBlockCheck known1956375 1956375 rows1956375 = true := by decide +kernel
private theorem block1956375 (m : ℕ) (low : 1956375 ≤ m) (high : m < 1956503)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1956375 primes1956375 1956375 rows1956375 checked1956375 m low high prime

private def known1956503 : List ℕ := [3827958771121, 3827997901709, 3828005727797, 3828021380081, 3828099641713, 3828217035701, 3828240514913, 3828279646799, 3828326605319, 3828334431589]
private theorem primes1956503 : known1956503.Forall Nat.Prime :=
  ⟨p3827958771121, p3827997901709, p3828005727797, p3828021380081, p3828099641713, p3828217035701, p3828240514913, p3828279646799, p3828326605319, p3828334431589⟩

private def rows1956503 : List Row :=
  [.composite 31, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 953, .composite 2, .composite 307, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3827958771121 2 7,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 37, .composite 2, .composite 3, .composite 2, .witness 3827997901709 7 4,
   .composite 2, .witness 3828005727797 8 5, .composite 2, .composite 3, .composite 2,
   .witness 3828021380081 2 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 919, .composite 2,
   .witness 3828099641713 11 4, .composite 2, .composite 3, .composite 2, .composite 1129,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 1213, .composite 2, .composite 659, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .witness 3828217035701 8 7, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .witness 3828240514913 2 4, .composite 2, .composite 3, .composite 2,
   .composite 79, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3828279646799 4 2, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 577,
   .composite 2, .composite 3, .composite 2, .witness 3828326605319 4 2, .composite 2,
   .witness 3828334431589 7 7, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 439, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 43, .composite 2]

private theorem checked1956503 : adjacentBlockCheck known1956503 1956503 rows1956503 = true := by decide +kernel
private theorem block1956503 (m : ℕ) (low : 1956503 ≤ m) (high : m < 1956631)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1956503 primes1956503 1956503 rows1956503 checked1956503 m low high prime

private def known1956631 : List ℕ := [3828404869721, 3828428349673, 3828490962389, 3828545748869, 3828749244949, 3828819687073, 3828843167881, 3828866648821]
private theorem primes1956631 : known1956631.Forall Nat.Prime :=
  ⟨p3828404869721, p3828428349673, p3828490962389, p3828545748869, p3828749244949, p3828819687073, p3828843167881, p3828866648821⟩

private def rows1956631 : List Row :=
  [.witness 3828404869721 2 8, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3828428349673 11 4, .composite 2, .composite 3, .composite 2,
   .composite 1153, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .witness 3828490962389 7 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 29, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3828545748869 7 4, .composite 2, .composite 3, .composite 2,
   .composite 37, .composite 2, .composite 101, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 61, .composite 2, .composite 3, .composite 2,
   .composite 881, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 53, .composite 2, .composite 107, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3828749244949 5 4, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 433, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 347, .composite 2, .composite 3,
   .composite 2, .witness 3828819687073 11 4, .composite 2, .composite 167, .composite 2,
   .composite 3, .composite 2, .witness 3828843167881 2 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3828866648821 7 7, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2]

private theorem checked1956631 : adjacentBlockCheck known1956631 1956631 rows1956631 = true := by decide +kernel
private theorem block1956631 (m : ℕ) (low : 1956631 ≤ m) (high : m < 1956759)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1956631 primes1956631 1956631 rows1956631 checked1956631 m low high prime

private def known1956759 : List ℕ := [3828913611119, 3828921438143, 3828944919337, 3829038844681, 3829109288567, 3829218871909, 3829250181331, 3829297145693, 3829383248153, 3829391075681]
private theorem primes1956759 : known1956759.Forall Nat.Prime :=
  ⟨p3828913611119, p3828921438143, p3828944919337, p3829038844681, p3829109288567, p3829218871909, p3829250181331, p3829297145693, p3829383248153, p3829391075681⟩

private def rows1956759 : List Row :=
  [.composite 3, .composite 2, .witness 3828913611119 4 2, .composite 2, .witness 3828921438143 4 5,
   .composite 2, .composite 3, .composite 2, .composite 199, .composite 2,
   .witness 3828944919337 2 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 97, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .witness 3829038844681 2 7,
   .composite 2, .composite 3, .composite 2, .composite 541, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 173,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 151, .composite 2, .witness 3829109288567 16 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .composite 113, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 193, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 29,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3829218871909 5 4, .composite 2, .composite 317, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3829250181331 10 5, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 3829297145693 8 7, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 67, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .witness 3829383248153 2 4, .composite 2, .witness 3829391075681 2 4,
   .composite 2, .composite 3, .composite 2]

private theorem checked1956759 : adjacentBlockCheck known1956759 1956759 rows1956759 = true := by decide +kernel
private theorem block1956759 (m : ℕ) (low : 1956759 ≤ m) (high : m < 1956887)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1956759 primes1956759 1956759 rows1956759 checked1956759 m low high prime

private def known1956887 : List ℕ := [3829461523361, 3829485006637, 3829665044207, 3829696355497, 3829766806387, 3829813772927, 3829899881999]
private theorem primes1956887 : known1956887.Forall Nat.Prime :=
  ⟨p3829461523361, p3829485006637, p3829665044207, p3829696355497, p3829766806387, p3829813772927, p3829899881999⟩

private def rows1956887 : List Row :=
  [.composite 17, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 37, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 3829461523361 2 8,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3829485006637 5 4, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 1181, .composite 2, .composite 53, .composite 2, .composite 3,
   .composite 2, .composite 107, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 977,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 31, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 293, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .witness 3829665044207 4 2, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 337, .composite 2, .witness 3829696355497 2 5,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 37, .composite 2, .composite 3, .composite 2, .composite 41,
   .composite 2, .composite 43, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .witness 3829766806387 10 2, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .witness 3829813772927 16 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 67, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 131, .composite 2, .composite 3,
   .composite 2, .witness 3829899881999 4 7, .composite 2]

private theorem checked1956887 : adjacentBlockCheck known1956887 1956887 rows1956887 = true := by decide +kernel
private theorem block1956887 (m : ℕ) (low : 1956887 ≤ m) (high : m < 1957015)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1956887 primes1956887 1956887 rows1956887 checked1956887 m low high prime

private def known1957015 : List ℕ := [3829954678489, 3829970331937, 3829993819357, 3830040788017, 3830048616577, 3830119070749, 3830158212197, 3830228667401, 3830236495361, 3830306951677, 3830322608621, 3830353922639]
private theorem primes1957015 : known1957015.Forall Nat.Prime :=
  ⟨p3829954678489, p3829970331937, p3829993819357, p3830040788017, p3830048616577, p3830119070749, p3830158212197, p3830228667401, p3830236495361, p3830306951677, p3830322608621, p3830353922639⟩

private def rows1957015 : List Row :=
  [.composite 5, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3829954678489 13 4, .composite 2, .composite 3,
   .composite 2, .witness 3829970331937 2 10, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .witness 3829993819357 5 4, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3830040788017 14 4,
   .composite 2, .witness 3830048616577 2 5, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 31, .composite 2, .composite 61, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 3830119070749 5 4,
   .composite 2, .composite 3, .composite 2, .composite 167, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3830158212197 8 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .witness 3830228667401 2 4, .composite 2, .witness 3830236495361 2 8,
   .composite 2, .composite 3, .composite 2, .composite 103, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3830306951677 5 4, .composite 2, .composite 3,
   .composite 2, .witness 3830322608621 7 4, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 47, .composite 2, .witness 3830353922639 4 2,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 163, .composite 2]

private theorem checked1957015 : adjacentBlockCheck known1957015 1957015 rows1957015 = true := by decide +kernel
private theorem block1957015 (m : ℕ) (low : 1957015 ≤ m) (high : m < 1957143)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1957015 primes1957015 1957015 rows1957015 checked1957015 m low high prime

private def known1957143 : List ℕ := [3830424379589, 3830463522481, 3830580952949, 3830800160987]
private theorem primes1957143 : known1957143.Forall Nat.Prime :=
  ⟨p3830424379589, p3830463522481, p3830580952949, p3830800160987⟩

private def rows1957143 : List Row :=
  [.composite 3, .composite 2, .composite 5, .composite 2, .witness 3830424379589 7 4,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .witness 3830463522481 2 7,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 97, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 191,
   .composite 2, .composite 3, .composite 2, .composite 29, .composite 2,
   .composite 1249, .composite 2, .composite 3, .composite 2, .witness 3830580952949 7 4,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 89, .composite 2, .composite 1399, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 367, .composite 2,
   .composite 193, .composite 2, .composite 3, .composite 2, .composite 41,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 83, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 421, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 53,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .witness 3830800160987 10 4, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 487, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 139, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2]

private theorem checked1957143 : adjacentBlockCheck known1957143 1957143 rows1957143 = true := by decide +kernel
private theorem block1957143 (m : ℕ) (low : 1957143 ≤ m) (high : m < 1957271)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1957143 primes1957143 1957143 rows1957143 checked1957143 m low high prime

private def known1957271 : List ℕ := [3830956742027, 3830980229137, 3831027204581, 3831035033369, 3831105497039, 3831128984707, 3831246425437, 3831285572161, 3831332549563, 3831379526827]
private theorem primes1957271 : known1957271.Forall Nat.Prime :=
  ⟨p3830956742027, p3830980229137, p3831027204581, p3831035033369, p3831105497039, p3831128984707, p3831246425437, p3831285572161, p3831332549563, p3831379526827⟩

private def rows1957271 : List Row :=
  [.composite 67, .composite 2, .composite 113, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 101, .composite 2,
   .composite 3, .composite 2, .witness 3830956742027 10 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3830980229137 14 4, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 29, .composite 2, .composite 3, .composite 2,
   .witness 3831027204581 7 4, .composite 2, .witness 3831035033369 2 8, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .composite 109, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 3831105497039 4 2, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3831128984707 10 7, .composite 2, .composite 3, .composite 2,
   .composite 457, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 37, .composite 2, .composite 1069, .composite 2,
   .composite 3, .composite 2, .composite 53, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 73, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3831246425437 5 4, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .witness 3831285572161 11 8, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3831332549563 10 5, .composite 2,
   .composite 41, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 839, .composite 2, .composite 3, .composite 2,
   .witness 3831379526827 10 2, .composite 2, .composite 937, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2]

private theorem checked1957271 : adjacentBlockCheck known1957271 1957271 rows1957271 = true := by decide +kernel
private theorem block1957271 (m : ℕ) (low : 1957271 ≤ m) (high : m < 1957399)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1957271 primes1957271 1957271 rows1957271 checked1957271 m low high prime

private def known1957399 : List ℕ := [3831575268461, 3831622247113, 3831684885793, 3831716205517, 3831872805287, 3831880635307, 3831896295527]
private theorem primes1957399 : known1957399.Forall Nat.Prime :=
  ⟨p3831575268461, p3831622247113, p3831684885793, p3831716205517, p3831872805287, p3831880635307, p3831896295527⟩

private def rows1957399 : List Row :=
  [.composite 19, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 47, .composite 2, .composite 37, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 227, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 347, .composite 2,
   .composite 61, .composite 2, .composite 3, .composite 2, .composite 31,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .witness 3831575268461 7 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 211, .composite 2,
   .composite 3, .composite 2, .composite 127, .composite 2, .witness 3831622247113 11 4,
   .composite 2, .composite 3, .composite 2, .composite 601, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 41,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3831684885793 2 7, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3831716205517 5 4, .composite 2,
   .composite 3, .composite 2, .composite 101, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 43, .composite 2, .composite 3, .composite 2, .composite 593,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .composite 283, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .witness 3831872805287 4 2, .composite 2,
   .witness 3831880635307 10 2, .composite 2, .composite 3, .composite 2, .witness 3831896295527 4 2,
   .composite 2, .composite 5, .composite 2]

private theorem checked1957399 : adjacentBlockCheck known1957399 1957399 rows1957399 = true := by decide +kernel
private theorem block1957399 (m : ℕ) (low : 1957399 ≤ m) (high : m < 1957527)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1957399 primes1957399 1957399 rows1957399 checked1957399 m low high prime

private def known1957527 : List ℕ := [3831990257189, 3832092050233, 3832131201827, 3832162523237, 3832279979579, 3832350454099, 3832397433791]
private theorem primes1957527 : known1957527.Forall Nat.Prime :=
  ⟨p3831990257189, p3832092050233, p3832131201827, p3832162523237, p3832279979579, p3832350454099, p3832397433791⟩

private def rows1957527 : List Row :=
  [.composite 3, .composite 2, .composite 7, .composite 2, .composite 109,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 139, .composite 2, .composite 3, .composite 2, .composite 71,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 3831990257189 7 4, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 37, .composite 2, .composite 59,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 3832092050233 11 4, .composite 2, .composite 3, .composite 2,
   .composite 499, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .witness 3832131201827 10 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .witness 3832162523237 8 5,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 47, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 691, .composite 2, .composite 3, .composite 2,
   .composite 397, .composite 2, .composite 887, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 31, .composite 2, .witness 3832279979579 10 4,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 37, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .witness 3832350454099 10 7, .composite 2, .composite 3,
   .composite 2, .composite 241, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 239, .composite 2, .witness 3832397433791 16 10,
   .composite 2, .composite 3, .composite 2]

private theorem checked1957527 : adjacentBlockCheck known1957527 1957527 rows1957527 = true := by decide +kernel
private theorem block1957527 (m : ℕ) (low : 1957527 ≤ m) (high : m < 1957655)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1957527 primes1957527 1957527 rows1957527 checked1957527 m low high prime

private def known1957655 : List ℕ := [3832444421473, 3832460082887, 3832561882069, 3832702837363, 3832820299037, 3832835964157, 3832890781541]
private theorem primes1957655 : known1957655.Forall Nat.Prime :=
  ⟨p3832444421473, p3832460082887, p3832561882069, p3832702837363, p3832820299037, p3832835964157, p3832890781541⟩

private def rows1957655 : List Row :=
  [.composite 5, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 43, .composite 2, .witness 3832444421473 11 4, .composite 2,
   .composite 3, .composite 2, .witness 3832460082887 4 2, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 61, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 59,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 1087, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .witness 3832561882069 7 7, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 79,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 223, .composite 2, .composite 3,
   .composite 2, .composite 83, .composite 2, .composite 179, .composite 2,
   .composite 3, .composite 2, .composite 281, .composite 2, .witness 3832702837363 10 5,
   .composite 2, .composite 3, .composite 2, .composite 89, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 97, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 673, .composite 2, .witness 3832820299037 8 10,
   .composite 2, .composite 3, .composite 2, .witness 3832835964157 5 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3832890781541 8 7, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2]

private theorem checked1957655 : adjacentBlockCheck known1957655 1957655 rows1957655 = true := by decide +kernel
private theorem block1957655 (m : ℕ) (low : 1957655 ≤ m) (high : m < 1957783)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1957655 primes1957655 1957655 rows1957655 checked1957655 m low high prime

private def known1957783 : List ℕ := [3832937768509, 3832976924323, 3832984755581, 3833102224537, 3833164867489, 3833172706777, 3833188369607, 3833211863869, 3833219694937, 3833258852453, 3833384157389, 3833407652279]
private theorem primes1957783 : known1957783.Forall Nat.Prime :=
  ⟨p3832937768509, p3832976924323, p3832984755581, p3833102224537, p3833164867489, p3833172706777, p3833188369607, p3833211863869, p3833219694937, p3833258852453, p3833384157389, p3833407652279⟩

private def rows1957783 : List Row :=
  [.composite 23, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .witness 3832937768509 5 4, .composite 2, .composite 3, .composite 2,
   .composite 163, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3832976924323 10 5, .composite 2, .witness 3832984755581 7 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 67,
   .composite 2, .composite 3, .composite 2, .composite 727, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 29, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .witness 3833102224537 2 5, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 173, .composite 2,
   .composite 733, .composite 2, .composite 3, .composite 2, .witness 3833164867489 2 11,
   .composite 2, .witness 3833172706777 2 5, .composite 2, .composite 3, .composite 2,
   .witness 3833188369607 4 2, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3833211863869 5 4, .composite 2, .witness 3833219694937 14 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 31,
   .composite 2, .composite 3, .composite 2, .witness 3833258852453 8 7, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 29,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 409, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 659, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 619,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .witness 3833384157389 7 4, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 3833407652279 4 2, .composite 2]

private theorem checked1957783 : adjacentBlockCheck known1957783 1957783 rows1957783 = true := by decide +kernel
private theorem block1957783 (m : ℕ) (low : 1957783 ≤ m) (high : m < 1957911)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1957783 primes1957783 1957783 rows1957783 checked1957783 m low high prime

theorem group1953815 (m : ℕ) (low : 1953815 ≤ m) (high : m < 1957911)
    (prime : m.Prime) : AdjacentRepresented m := by
  by_cases h1955863 : m < 1955863
  ·
    by_cases h1954839 : m < 1954839
    ·
      by_cases h1954327 : m < 1954327
      ·
        by_cases h1954071 : m < 1954071
        ·
          by_cases h1953943 : m < 1953943
          ·
            exact block1953815 m low h1953943 prime
          ·
            exact block1953943 m (Nat.le_of_not_gt h1953943) h1954071 prime
        ·
          by_cases h1954199 : m < 1954199
          ·
            exact block1954071 m (Nat.le_of_not_gt h1954071) h1954199 prime
          ·
            exact block1954199 m (Nat.le_of_not_gt h1954199) h1954327 prime
      ·
        by_cases h1954583 : m < 1954583
        ·
          by_cases h1954455 : m < 1954455
          ·
            exact block1954327 m (Nat.le_of_not_gt h1954327) h1954455 prime
          ·
            exact block1954455 m (Nat.le_of_not_gt h1954455) h1954583 prime
        ·
          by_cases h1954711 : m < 1954711
          ·
            exact block1954583 m (Nat.le_of_not_gt h1954583) h1954711 prime
          ·
            exact block1954711 m (Nat.le_of_not_gt h1954711) h1954839 prime
    ·
      by_cases h1955351 : m < 1955351
      ·
        by_cases h1955095 : m < 1955095
        ·
          by_cases h1954967 : m < 1954967
          ·
            exact block1954839 m (Nat.le_of_not_gt h1954839) h1954967 prime
          ·
            exact block1954967 m (Nat.le_of_not_gt h1954967) h1955095 prime
        ·
          by_cases h1955223 : m < 1955223
          ·
            exact block1955095 m (Nat.le_of_not_gt h1955095) h1955223 prime
          ·
            exact block1955223 m (Nat.le_of_not_gt h1955223) h1955351 prime
      ·
        by_cases h1955607 : m < 1955607
        ·
          by_cases h1955479 : m < 1955479
          ·
            exact block1955351 m (Nat.le_of_not_gt h1955351) h1955479 prime
          ·
            exact block1955479 m (Nat.le_of_not_gt h1955479) h1955607 prime
        ·
          by_cases h1955735 : m < 1955735
          ·
            exact block1955607 m (Nat.le_of_not_gt h1955607) h1955735 prime
          ·
            exact block1955735 m (Nat.le_of_not_gt h1955735) h1955863 prime
  ·
    by_cases h1956887 : m < 1956887
    ·
      by_cases h1956375 : m < 1956375
      ·
        by_cases h1956119 : m < 1956119
        ·
          by_cases h1955991 : m < 1955991
          ·
            exact block1955863 m (Nat.le_of_not_gt h1955863) h1955991 prime
          ·
            exact block1955991 m (Nat.le_of_not_gt h1955991) h1956119 prime
        ·
          by_cases h1956247 : m < 1956247
          ·
            exact block1956119 m (Nat.le_of_not_gt h1956119) h1956247 prime
          ·
            exact block1956247 m (Nat.le_of_not_gt h1956247) h1956375 prime
      ·
        by_cases h1956631 : m < 1956631
        ·
          by_cases h1956503 : m < 1956503
          ·
            exact block1956375 m (Nat.le_of_not_gt h1956375) h1956503 prime
          ·
            exact block1956503 m (Nat.le_of_not_gt h1956503) h1956631 prime
        ·
          by_cases h1956759 : m < 1956759
          ·
            exact block1956631 m (Nat.le_of_not_gt h1956631) h1956759 prime
          ·
            exact block1956759 m (Nat.le_of_not_gt h1956759) h1956887 prime
    ·
      by_cases h1957399 : m < 1957399
      ·
        by_cases h1957143 : m < 1957143
        ·
          by_cases h1957015 : m < 1957015
          ·
            exact block1956887 m (Nat.le_of_not_gt h1956887) h1957015 prime
          ·
            exact block1957015 m (Nat.le_of_not_gt h1957015) h1957143 prime
        ·
          by_cases h1957271 : m < 1957271
          ·
            exact block1957143 m (Nat.le_of_not_gt h1957143) h1957271 prime
          ·
            exact block1957271 m (Nat.le_of_not_gt h1957271) h1957399 prime
      ·
        by_cases h1957655 : m < 1957655
        ·
          by_cases h1957527 : m < 1957527
          ·
            exact block1957399 m (Nat.le_of_not_gt h1957399) h1957527 prime
          ·
            exact block1957527 m (Nat.le_of_not_gt h1957527) h1957655 prime
        ·
          by_cases h1957783 : m < 1957783
          ·
            exact block1957655 m (Nat.le_of_not_gt h1957655) h1957783 prime
          ·
            exact block1957783 m (Nat.le_of_not_gt h1957783) high prime


end AdjacentData
end SunA154258.SquareCertificate
