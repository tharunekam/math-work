import AdjacentCertificate
import SquareAdjacentStripPrimesD02S106
import SquareAdjacentStripPrimesD03S118
import SquareAdjacentStripPrimesD04S056
import SquareAdjacentStripPrimesD05S016
import SquareAdjacentStripPrimesD06S003
import SquareAdjacentStripPrimesD07S000
import SquareAdjacentStripPrimesD08S000

namespace SunA154258.SquareCertificate
namespace AdjacentData

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private def known368663 : List ℕ := [135931578659, 135952225921, 135961075421, 135966975161, 135971400041, 135993525467, 136000901087, 136005326519]
private theorem primes368663 : known368663.Forall Nat.Prime :=
  ⟨p135931578659, p135952225921, p135961075421, p135966975161, p135971400041, p135993525467, p136000901087, p136005326519⟩

private def rows368663 : List Row :=
  [.composite 173, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 317, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 29,
   .composite 2, .composite 3, .composite 2, .composite 127, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .witness 135931578659 10 4, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 503, .composite 2, .composite 67, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 307,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .witness 135952225921 2 7,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 73, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 135961075421 7 4, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 135966975161 2 4,
   .composite 2, .composite 3, .composite 2, .composite 491, .composite 2,
   .witness 135971400041 2 4, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 283, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .composite 499, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .witness 135993525467 10 4, .composite 2, .composite 3, .composite 2, .composite 239,
   .composite 2, .composite 37, .composite 2, .composite 3, .composite 2,
   .witness 136000901087 4 2, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 136005326519 4 2, .composite 2]

private theorem checked368663 : adjacentBlockCheck known368663 368663 rows368663 = true := by decide +kernel
private theorem block368663 (m : ℕ) (low : 368663 ≤ m) (high : m < 368791)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known368663 primes368663 368663 rows368663 checked368663 m low high prime

private def known368791 : List ℕ := [136006801603, 136014177599, 136015652783, 136037781827, 136055485921, 136067289907, 136073192083, 136086472199, 136095325867]
private theorem primes368791 : known368791.Forall Nat.Prime :=
  ⟨p136006801603, p136014177599, p136015652783, p136037781827, p136055485921, p136067289907, p136073192083, p136086472199, p136095325867⟩

private def rows368791 : List Row :=
  [.witness 136006801603 10 5, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .witness 136014177599 4 2, .composite 2, .witness 136015652783 4 5, .composite 2, .composite 3,
   .composite 2, .composite 31, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 397, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 191, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 53, .composite 2, .composite 3, .composite 2,
   .composite 271, .composite 2, .witness 136037781827 10 4, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 233, .composite 2,
   .composite 3, .composite 2, .composite 103, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 136055485921 11 8, .composite 2, .composite 3, .composite 2,
   .composite 347, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 61, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .witness 136067289907 10 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 136073192083 10 5, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 293, .composite 2, .composite 3, .composite 2,
   .composite 97, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .witness 136086472199 4 2, .composite 2,
   .composite 3, .composite 2, .composite 47, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 29, .composite 2,
   .witness 136095325867 10 2, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 17, .composite 2]

private theorem checked368791 : adjacentBlockCheck known368791 368791 rows368791 = true := by decide +kernel
private theorem block368791 (m : ℕ) (low : 368791 ≤ m) (high : m < 368919)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known368791 primes368791 368791 rows368791 checked368791 m low high prime

private def known368919 : List ℕ := [136115985697, 136121888807, 136129267829, 136166165987, 136170594149, 136177974509, 136182402833]
private theorem primes368919 : known368919.Forall Nat.Prime :=
  ⟨p136115985697, p136121888807, p136129267829, p136166165987, p136170594149, p136177974509, p136182402833⟩

private def rows368919 : List Row :=
  [.composite 3, .composite 2, .composite 7, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 53,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 136115985697 2 5, .composite 2, .composite 137, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 136121888807 4 2, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .witness 136129267829 7 4, .composite 2,
   .composite 41, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 67, .composite 2, .composite 241, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 197, .composite 2, .composite 43,
   .composite 2, .composite 3, .composite 2, .composite 71, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .composite 31,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 37, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 136166165987 10 4, .composite 2,
   .composite 3, .composite 2, .composite 463, .composite 2, .witness 136170594149 7 4,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 136177974509 7 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 136182402833 2 4, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 41, .composite 2, .composite 107,
   .composite 2, .composite 3, .composite 2]

private theorem checked368919 : adjacentBlockCheck known368919 368919 rows368919 = true := by decide +kernel
private theorem block368919 (m : ℕ) (low : 368919 ≤ m) (high : m < 369047)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known368919 primes368919 368919 rows368919 checked368919 m low high prime

private def known369047 : List ℕ := [136210450487, 136213402597, 136217831927, 136219308221, 136232595397, 136248836153, 136259171663, 136262124767, 136266554429, 136285750483]
private theorem primes369047 : known369047.Forall Nat.Prime :=
  ⟨p136210450487, p136213402597, p136217831927, p136219308221, p136232595397, p136248836153, p136259171663, p136262124767, p136266554429, p136285750483⟩

private def rows369047 : List Row :=
  [.composite 7, .composite 2, .composite 103, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 181, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 136210450487 4 2, .composite 2, .composite 3, .composite 2, .witness 136213402597 5 8,
   .composite 2, .composite 149, .composite 2, .composite 3, .composite 2,
   .witness 136217831927 4 2, .composite 2, .witness 136219308221 7 4, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 47,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 136232595397 5 4, .composite 2, .composite 3, .composite 2, .composite 83,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 157, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 136248836153 2 4, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 136259171663 4 5, .composite 2, .composite 3, .composite 2,
   .witness 136262124767 4 2, .composite 2, .composite 419, .composite 2, .composite 3,
   .composite 2, .witness 136266554429 7 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 311, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 59, .composite 2, .composite 3, .composite 2,
   .composite 79, .composite 2, .witness 136285750483 10 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2]

private theorem checked369047 : adjacentBlockCheck known369047 369047 rows369047 = true := by decide +kernel
private theorem block369047 (m : ℕ) (low : 369047 ≤ m) (high : m < 369175)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known369047 primes369047 369047 rows369047 checked369047 m low high prime

private def known369175 : List ℕ := [136294610581, 136301994427, 136306424789, 136316762501, 136343346193, 136347777931, 136355163157, 136359594359, 136369934081, 136377319753, 136383228431]
private theorem primes369175 : known369175.Forall Nat.Prime :=
  ⟨p136294610581, p136301994427, p136306424789, p136316762501, p136343346193, p136347777931, p136355163157, p136359594359, p136369934081, p136377319753, p136383228431⟩

private def rows369175 : List Row :=
  [.composite 5, .composite 2, .composite 3, .composite 2, .composite 31,
   .composite 2, .witness 136294610581 7 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 136301994427 10 2, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .witness 136306424789 7 4, .composite 2, .composite 29,
   .composite 2, .composite 3, .composite 2, .composite 191, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 193,
   .composite 2, .witness 136316762501 7 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 421, .composite 2, .composite 3,
   .composite 2, .composite 251, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 61, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 31, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 136343346193 14 8, .composite 2, .composite 3,
   .composite 2, .composite 53, .composite 2, .witness 136347777931 10 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .witness 136355163157 5 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 136359594359 4 2,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 179, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .witness 136369934081 2 4, .composite 2,
   .composite 3, .composite 2, .composite 41, .composite 2, .composite 131,
   .composite 2, .composite 3, .composite 2, .witness 136377319753 11 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 136383228431 4 7, .composite 2]

private theorem checked369175 : adjacentBlockCheck known369175 369175 rows369175 = true := by decide +kernel
private theorem block369175 (m : ℕ) (low : 369175 ≤ m) (high : m < 369303)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known369175 primes369175 369175 rows369175 checked369175 m low high prime

private def known369303 : List ℕ := [136396523749, 136405387549, 136421638601, 136427548151, 136461531553, 136463009269, 136470397537]
private theorem primes369303 : known369303.Forall Nat.Prime :=
  ⟨p136396523749, p136405387549, p136421638601, p136427548151, p136461531553, p136463009269, p136470397537⟩

private def rows369303 : List Row :=
  [.composite 3, .composite 2, .composite 5, .composite 2, .composite 73,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .witness 136396523749 5 4, .composite 2, .composite 3, .composite 2,
   .composite 139, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 227, .composite 2, .witness 136405387549 5 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 269,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 433, .composite 2, .composite 3, .composite 2,
   .witness 136421638601 2 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .witness 136427548151 4 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 431,
   .composite 2, .composite 3, .composite 2, .composite 37, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .composite 229,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 521, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 109, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .witness 136461531553 11 4,
   .composite 2, .witness 136463009269 5 4, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 136470397537 2 5, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2]

private theorem checked369303 : adjacentBlockCheck known369303 369303 rows369303 = true := by decide +kernel
private theorem block369303 (m : ℕ) (low : 369303 ≤ m) (high : m < 369431)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known369303 primes369303 369303 rows369303 checked369303 m low high prime

private def known369431 : List ℕ := [136507341953, 136520643143, 136523599061, 136559072519, 136569419639, 136572376069]
private theorem primes369431 : known369431.Forall Nat.Prime :=
  ⟨p136507341953, p136520643143, p136523599061, p136559072519, p136569419639, p136572376069⟩

private def rows369431 : List Row :=
  [.composite 29, .composite 2, .composite 83, .composite 2, .composite 3,
   .composite 2, .composite 571, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 127, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .composite 41, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 53, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 136507341953 2 4, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 136520643143 4 5, .composite 2, .composite 3, .composite 2,
   .witness 136523599061 7 4, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 151, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 541, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 223, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 59, .composite 2, .composite 3, .composite 2,
   .composite 163, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 449, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 41, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 136559072519 4 2, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 29, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 136569419639 4 7, .composite 2, .composite 3,
   .composite 2, .witness 136572376069 7 7, .composite 2]

private theorem checked369431 : adjacentBlockCheck known369431 369431 rows369431 = true := by decide +kernel
private theorem block369431 (m : ℕ) (low : 369431 ≤ m) (high : m < 369559)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known369431 primes369431 369431 rows369431 checked369431 m low high prime

private def known369559 : List ℕ := [136590115499, 136631511749, 136638904513, 136647776269, 136649254909, 136658126909]
private theorem primes369559 : known369559.Forall Nat.Prime :=
  ⟨p136590115499, p136631511749, p136638904513, p136647776269, p136649254909, p136658126909⟩

private def rows369559 : List Row :=
  [.composite 101, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 167, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .witness 136590115499 10 4, .composite 2, .composite 599,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 61, .composite 2, .composite 139, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 31,
   .composite 2, .composite 3, .composite 2, .composite 89, .composite 2,
   .composite 109, .composite 2, .composite 3, .composite 2, .composite 113,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 136631511749 7 4, .composite 2,
   .composite 3, .composite 2, .composite 79, .composite 2, .composite 373,
   .composite 2, .composite 3, .composite 2, .witness 136638904513 11 4, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 313,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 136647776269 5 4, .composite 2, .witness 136649254909 5 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 37, .composite 2,
   .composite 3, .composite 2, .composite 43, .composite 2, .witness 136658126909 7 4,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 5, .composite 2]

private theorem checked369559 : adjacentBlockCheck known369559 369559 rows369559 = true := by decide +kernel
private theorem block369559 (m : ℕ) (low : 369559 ≤ m) (high : m < 369687)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known369559 primes369559 369559 rows369559 checked369559 m low high prime

private def known369687 : List ℕ := [136680308029, 136684744673, 136701012307, 136706928097, 136715801993, 136745383297, 136746862823]
private theorem primes369687 : known369687.Forall Nat.Prime :=
  ⟨p136680308029, p136684744673, p136701012307, p136706928097, p136715801993, p136745383297, p136746862823⟩

private def rows369687 : List Row :=
  [.composite 3, .composite 2, .composite 337, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 41, .composite 2, .composite 3, .composite 2, .composite 173,
   .composite 2, .witness 136680308029 7 7, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .witness 136684744673 2 4, .composite 2, .composite 3,
   .composite 2, .composite 457, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 331, .composite 2, .composite 3, .composite 2, .witness 136701012307 10 2,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 31, .composite 2, .witness 136706928097 2 5, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 47, .composite 2, .witness 136715801993 2 4,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 43, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 137, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 197, .composite 2, .composite 3,
   .composite 2, .composite 67, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 29, .composite 2, .composite 53,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .witness 136745383297 14 4,
   .composite 2, .witness 136746862823 4 5, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 31, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2]

private theorem checked369687 : adjacentBlockCheck known369687 369687 rows369687 = true := by decide +kernel
private theorem block369687 (m : ℕ) (low : 369687 ≤ m) (high : m < 369815)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known369687 primes369687 369687 rows369687 checked369687 m low high prime

private def known369815 : List ℕ := [136767570437, 136772009761, 136773489221, 136776447877, 136782365273, 136789762189, 136808994941, 136820831447, 136835627561, 136838586887]
private theorem primes369815 : known369815.Forall Nat.Prime :=
  ⟨p136767570437, p136772009761, p136773489221, p136776447877, p136782365273, p136789762189, p136808994941, p136820831447, p136835627561, p136838586887⟩

private def rows369815 : List Row :=
  [.composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 136767570437 17 4, .composite 2, .composite 257, .composite 2,
   .composite 3, .composite 2, .witness 136772009761 2 7, .composite 2, .witness 136773489221 7 4,
   .composite 2, .composite 3, .composite 2, .witness 136776447877 5 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 71,
   .composite 2, .witness 136782365273 2 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 163, .composite 2, .composite 3,
   .composite 2, .witness 136789762189 5 4, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 577, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 59, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 136808994941 8 7, .composite 2, .composite 3,
   .composite 2, .composite 283, .composite 2, .composite 211, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .witness 136820831447 4 2, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 107,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 67, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .witness 136835627561 2 4, .composite 2,
   .composite 3, .composite 2, .witness 136838586887 4 2, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 31, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 83, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2]

private theorem checked369815 : adjacentBlockCheck known369815 369815 rows369815 = true := by decide +kernel
private theorem block369815 (m : ℕ) (low : 369815 ≤ m) (high : m < 369943)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known369815 primes369815 369815 rows369815 checked369815 m low high prime

private def known369943 : List ℕ := [136860782801, 136869661679, 136871141497, 136884460429, 136887420277, 136893340057, 136897779983, 136902219989, 136906660061, 136915540439, 136924420649, 136942183247, 136945143701, 136949584469]
private theorem primes369943 : known369943.Forall Nat.Prime :=
  ⟨p136860782801, p136869661679, p136871141497, p136884460429, p136887420277, p136893340057, p136897779983, p136902219989, p136906660061, p136915540439, p136924420649, p136942183247, p136945143701, p136949584469⟩

private def rows369943 : List Row :=
  [.composite 7, .composite 2, .composite 3, .composite 2, .witness 136860782801 2 4,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 29, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 136869661679 4 2, .composite 2, .witness 136871141497 2 5, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 89, .composite 2, .composite 3, .composite 2, .composite 419,
   .composite 2, .witness 136884460429 5 4, .composite 2, .composite 3, .composite 2,
   .witness 136887420277 5 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 59, .composite 2, .witness 136893340057 2 5, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 136897779983 4 5,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .witness 136902219989 7 4, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .witness 136906660061 7 4, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .witness 136915540439 4 2, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 47, .composite 2,
   .witness 136924420649 2 8, .composite 2, .composite 3, .composite 2, .composite 37,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 509, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 157, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 136942183247 4 2,
   .composite 2, .composite 3, .composite 2, .witness 136945143701 7 4, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .witness 136949584469 7 4,
   .composite 2, .composite 7, .composite 2]

private theorem checked369943 : adjacentBlockCheck known369943 369943 rows369943 = true := by decide +kernel
private theorem block369943 (m : ℕ) (low : 369943 ≤ m) (high : m < 370071)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known369943 primes369943 369943 rows369943 checked369943 m low high prime

private def known370071 : List ℕ := [136959946537, 136967348041, 136976230513, 136989554587, 136998437161, 137008801597, 137017685257, 137025088517, 137042857223]
private theorem primes370071 : known370071.Forall Nat.Prime :=
  ⟨p136959946537, p136967348041, p136976230513, p136989554587, p136998437161, p137008801597, p137017685257, p137025088517, p137042857223⟩

private def rows370071 : List Row :=
  [.composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 103, .composite 2,
   .witness 136959946537 2 5, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 61, .composite 2, .composite 3, .composite 2,
   .witness 136967348041 13 4, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 53, .composite 2,
   .composite 3, .composite 2, .witness 136976230513 11 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 31, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .witness 136989554587 10 2, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .composite 359, .composite 2,
   .composite 3, .composite 2, .witness 136998437161 11 8, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 137008801597 5 4, .composite 2, .composite 3, .composite 2,
   .composite 89, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 139, .composite 2, .witness 137017685257 2 5, .composite 2,
   .composite 3, .composite 2, .composite 197, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 137025088517 8 5, .composite 2,
   .composite 31, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 43, .composite 2, .composite 41, .composite 2,
   .composite 3, .composite 2, .witness 137042857223 4 5, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked370071 : adjacentBlockCheck known370071 370071 rows370071 = true := by decide +kernel
private theorem block370071 (m : ℕ) (low : 370071 ≤ m) (high : m < 370199)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known370071 primes370071 370071 rows370071 checked370071 m low high prime

private def known370199 : List ℕ := [137047299523, 137053222841, 137057665201, 137060627087, 137078397901, 137082840989, 137093208097]
private theorem primes370199 : known370199.Forall Nat.Prime :=
  ⟨p137047299523, p137053222841, p137057665201, p137060627087, p137078397901, p137082840989, p137093208097⟩

private def rows370199 : List Row :=
  [.witness 137047299523 10 5, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 137053222841 2 4, .composite 2,
   .composite 3, .composite 2, .composite 239, .composite 2, .witness 137057665201 2 7,
   .composite 2, .composite 3, .composite 2, .witness 137060627087 4 2, .composite 2,
   .composite 47, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 431, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 137078397901 7 7, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .witness 137082840989 7 4, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 37, .composite 2, .witness 137093208097 2 5, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 479, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 43,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 379,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 349, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 353, .composite 2,
   .composite 3, .composite 2, .composite 29, .composite 2, .composite 367,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 67, .composite 2, .composite 3, .composite 2, .composite 47,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 547, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2]

private theorem checked370199 : adjacentBlockCheck known370199 370199 rows370199 = true := by decide +kernel
private theorem block370199 (m : ℕ) (low : 370199 ≤ m) (high : m < 370327)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known370199 primes370199 370199 rows370199 checked370199 m low high prime

private def known370327 : List ℕ := [137176159117, 137186529757, 137195419181, 137204308877, 137211717229, 137213198921, 137216161513, 137225052551, 137226534259, 137233943381]
private theorem primes370327 : known370327.Forall Nat.Prime :=
  ⟨p137176159117, p137186529757, p137195419181, p137204308877, p137211717229, p137213198921, p137216161513, p137225052551, p137226534259, p137233943381⟩

private def rows370327 : List Row :=
  [.composite 107, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 37, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 199, .composite 2, .composite 3,
   .composite 2, .composite 59, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 179,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 383,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .witness 137176159117 5 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 137186529757 5 4, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 173, .composite 2, .composite 3, .composite 2,
   .composite 587, .composite 2, .witness 137195419181 7 4, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .witness 137204308877 8 5,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .witness 137211717229 5 4,
   .composite 2, .witness 137213198921 2 4, .composite 2, .composite 3, .composite 2,
   .witness 137216161513 14 8, .composite 2, .composite 83, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 137225052551 4 7, .composite 2, .witness 137226534259 10 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 137233943381 7 4,
   .composite 2, .composite 61, .composite 2]

private theorem checked370327 : adjacentBlockCheck known370327 370327 rows370327 = true := by decide +kernel
private theorem block370327 (m : ℕ) (low : 370327 ≤ m) (high : m < 370455)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known370327 primes370327 370327 rows370327 checked370327 m low high prime

private def known370455 : List ℕ := [137242834367, 137248761313, 137253207527, 137257653263, 137265062861, 137278401119, 137291739833, 137297668129, 137305078987, 137315454677, 137322865987]
private theorem primes370455 : known370455.Forall Nat.Prime :=
  ⟨p137242834367, p137248761313, p137253207527, p137257653263, p137265062861, p137278401119, p137291739833, p137297668129, p137305078987, p137315454677, p137322865987⟩

private def rows370455 : List Row :=
  [.composite 3, .composite 2, .composite 271, .composite 2, .composite 127,
   .composite 2, .composite 3, .composite 2, .witness 137242834367 4 2, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .witness 137248761313 11 8, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 137253207527 4 2, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .witness 137257653263 4 5, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 137265062861 8 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 163,
   .composite 2, .composite 47, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .witness 137278401119 4 2, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 53, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 137291739833 2 4,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 137297668129 13 4, .composite 2, .composite 3,
   .composite 2, .composite 107, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .witness 137305078987 10 7, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 137315454677 8 5, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 263, .composite 2, .composite 3,
   .composite 2, .witness 137322865987 10 2, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 67, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2]

private theorem checked370455 : adjacentBlockCheck known370455 370455 rows370455 = true := by decide +kernel
private theorem block370455 (m : ℕ) (low : 370455 ≤ m) (high : m < 370583)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known370455 primes370455 370455 rows370455 checked370455 m low high prime

private def known370583 : List ℕ := [137342136397, 137346583601, 137351030819, 137353995707, 137358443153, 137367338107, 137389576913, 137391059381, 137398472833, 137402921017, 137408851949, 137413300247]
private theorem primes370583 : known370583.Forall Nat.Prime :=
  ⟨p137342136397, p137346583601, p137351030819, p137353995707, p137358443153, p137367338107, p137389576913, p137391059381, p137398472833, p137402921017, p137408851949, p137413300247⟩

private def rows370583 : List Row :=
  [.composite 17, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 79, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 137342136397 5 4,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 137346583601 2 4, .composite 2, .composite 3, .composite 2, .composite 487,
   .composite 2, .witness 137351030819 10 4, .composite 2, .composite 3, .composite 2,
   .witness 137353995707 10 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 137358443153 2 4, .composite 2, .composite 73, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 457,
   .composite 2, .composite 3, .composite 2, .witness 137367338107 10 2, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 97,
   .composite 2, .composite 281, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 137389576913 2 4, .composite 2,
   .witness 137391059381 8 7, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .witness 137398472833 11 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 137402921017 2 5, .composite 2, .composite 41, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 137408851949 7 4,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .witness 137413300247 4 2, .composite 2, .composite 3, .composite 2, .composite 59,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 37, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2]

private theorem checked370583 : adjacentBlockCheck known370583 370583 rows370583 = true := by decide +kernel
private theorem block370583 (m : ℕ) (low : 370583 ≤ m) (high : m < 370711)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known370583 primes370583 370583 rows370583 checked370583 m low high prime

private def known370711 : List ℕ := [137435542721, 137462236073, 137487448409, 137493381593, 137502280957, 137520080543]
private theorem primes370711 : known370711.Forall Nat.Prime :=
  ⟨p137435542721, p137462236073, p137487448409, p137493381593, p137502280957, p137520080543⟩

private def rows370711 : List Row :=
  [.composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 389, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .witness 137435542721 2 4, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 173, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 229, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 499, .composite 2, .witness 137462236073 2 4, .composite 2,
   .composite 3, .composite 2, .composite 41, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 101, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 599, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 43, .composite 2,
   .composite 3, .composite 2, .witness 137487448409 2 8, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .witness 137493381593 2 4, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 523, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 137502280957 5 4, .composite 2, .composite 3,
   .composite 2, .composite 601, .composite 2, .composite 61, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .composite 97, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 137520080543 4 5, .composite 2]

private theorem checked370711 : adjacentBlockCheck known370711 370711 rows370711 = true := by decide +kernel
private theorem block370711 (m : ℕ) (low : 370711 ≤ m) (high : m < 370839)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known370711 primes370711 370711 rows370711 checked370711 m low high prime

private def known370839 : List ℕ := [137545298633, 137546782103, 137551232113, 137554199677, 137560133701, 137564584607, 137580904553, 137603160589]
private theorem primes370839 : known370839.Forall Nat.Prime :=
  ⟨p137545298633, p137546782103, p137551232113, p137554199677, p137560133701, p137564584607, p137580904553, p137603160589⟩

private def rows370839 : List Row :=
  [.composite 3, .composite 2, .composite 53, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 359, .composite 2,
   .composite 223, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 137, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 137545298633 2 4, .composite 2, .witness 137546782103 4 5,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .witness 137551232113 11 8, .composite 2, .composite 3, .composite 2, .witness 137554199677 5 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .witness 137560133701 7 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 137564584607 4 2, .composite 2,
   .composite 3, .composite 2, .composite 421, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 167, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 73,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 137580904553 2 4, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 41, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 59,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .composite 347,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 137603160589 5 4, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 43, .composite 2, .composite 409,
   .composite 2, .composite 3, .composite 2]

private theorem checked370839 : adjacentBlockCheck known370839 370839 rows370839 = true := by decide +kernel
private theorem block370839 (m : ℕ) (low : 370839 ≤ m) (high : m < 370967)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known370839 primes370839 370839 rows370839 checked370839 m low high prime

private def known370967 : List ℕ := [137661034633, 137662518839, 137683297027, 137692202749, 137693686987, 137702592877, 137705561557]
private theorem primes370967 : known370967.Forall Nat.Prime :=
  ⟨p137661034633, p137662518839, p137683297027, p137692202749, p137693686987, p137702592877, p137705561557⟩

private def rows370967 : List Row :=
  [.composite 23, .composite 2, .composite 107, .composite 2, .composite 3,
   .composite 2, .composite 101, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 349, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 37, .composite 2, .composite 3,
   .composite 2, .composite 353, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 41, .composite 2, .composite 577,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 563, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 311, .composite 2, .composite 3, .composite 2,
   .witness 137661034633 11 4, .composite 2, .witness 137662518839 4 2, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 31, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 43, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 53, .composite 2, .composite 3, .composite 2,
   .witness 137683297027 10 7, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 137692202749 5 4, .composite 2, .witness 137693686987 10 2,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 433,
   .composite 2, .witness 137702592877 5 4, .composite 2, .composite 3, .composite 2,
   .witness 137705561557 5 4, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2]

private theorem checked370967 : adjacentBlockCheck known370967 370967 rows370967 = true := by decide +kernel
private theorem block370967 (m : ℕ) (low : 370967 ≤ m) (high : m < 371095)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known370967 primes370967 370967 rows370967 checked370967 m low high prime

private def known371095 : List ℕ := [137714467747, 137738219159, 137745641879, 137747126423, 137754549241, 137772365327, 137773850029, 137782758419, 137799091361]
private theorem primes371095 : known371095.Forall Nat.Prime :=
  ⟨p137714467747, p137738219159, p137745641879, p137747126423, p137754549241, p137772365327, p137773850029, p137782758419, p137799091361⟩

private def rows371095 : List Row :=
  [.composite 5, .composite 2, .composite 3, .composite 2, .witness 137714467747 10 2,
   .composite 2, .composite 31, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 29, .composite 2,
   .composite 3, .composite 2, .composite 71, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 131, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .witness 137738219159 4 2, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .witness 137745641879 4 2, .composite 2, .witness 137747126423 4 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 211,
   .composite 2, .composite 3, .composite 2, .witness 137754549241 2 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 47,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 239, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .witness 137772365327 4 2, .composite 2, .witness 137773850029 5 4,
   .composite 2, .composite 3, .composite 2, .composite 107, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 137782758419 10 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 281, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 317, .composite 2, .composite 229,
   .composite 2, .composite 3, .composite 2, .witness 137799091361 2 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 43,
   .composite 2, .composite 37, .composite 2]

private theorem checked371095 : adjacentBlockCheck known371095 371095 rows371095 = true := by decide +kernel
private theorem block371095 (m : ℕ) (low : 371095 ≤ m) (high : m < 371223)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known371095 primes371095 371095 rows371095 checked371095 m low high prime

private def known371223 : List ℕ := [137809485509, 137813940211, 137816910157, 137825819939, 137827304557, 137831759953, 137849580959, 137857006627, 137862947017, 137865917713, 137871858659, 137879285039, 137888196877, 137892652897, 137894138269]
private theorem primes371223 : known371223.Forall Nat.Prime :=
  ⟨p137809485509, p137813940211, p137816910157, p137825819939, p137827304557, p137831759953, p137849580959, p137857006627, p137862947017, p137865917713, p137871858659, p137879285039, p137888196877, p137892652897, p137894138269⟩

private def rows371223 : List Row :=
  [.composite 3, .composite 2, .composite 5, .composite 2, .witness 137809485509 7 4,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 137813940211 10 5, .composite 2, .composite 3, .composite 2, .witness 137816910157 5 4,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 137825819939 10 4, .composite 2, .witness 137827304557 5 8, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 137831759953 11 4,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 139, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .witness 137849580959 4 2, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 137857006627 10 2, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .witness 137862947017 14 4, .composite 2, .composite 3, .composite 2,
   .witness 137865917713 11 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 151, .composite 2, .witness 137871858659 10 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .witness 137879285039 4 2, .composite 2,
   .composite 449, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 137888196877 5 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 137892652897 2 5, .composite 2, .witness 137894138269 5 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 47,
   .composite 2, .composite 3, .composite 2]

private theorem checked371223 : adjacentBlockCheck known371223 371223 rows371223 = true := by decide +kernel
private theorem block371223 (m : ℕ) (low : 371223 ≤ m) (high : m < 371351)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known371223 primes371223 371223 rows371223 checked371223 m low high prime

private def known371351 : List ℕ := [137903050589, 137907506497, 137925332509, 137928303743, 137929788827, 137950587869, 137972873807, 137977331207, 137990703821]
private theorem primes371351 : known371351.Forall Nat.Prime :=
  ⟨p137903050589, p137907506497, p137925332509, p137928303743, p137929788827, p137950587869, p137972873807, p137977331207, p137990703821⟩

private def rows371351 : List Row :=
  [.composite 73, .composite 2, .witness 137903050589 7 4, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 137907506497 14 4, .composite 2,
   .composite 3, .composite 2, .composite 109, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 37, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 101, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .witness 137925332509 7 7, .composite 2, .composite 3,
   .composite 2, .witness 137928303743 4 5, .composite 2, .witness 137929788827 10 8, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 71, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 137, .composite 2, .composite 3, .composite 2,
   .composite 31, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 137950587869 7 4, .composite 2, .composite 41, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 61, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 37, .composite 2, .composite 3,
   .composite 2, .witness 137972873807 4 2, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .witness 137977331207 4 2, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .witness 137990703821 7 4, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 43, .composite 2]

private theorem checked371351 : adjacentBlockCheck known371351 371351 rows371351 = true := by decide +kernel
private theorem block371351 (m : ℕ) (low : 371351 ≤ m) (high : m < 371479)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known371351 primes371351 371351 rows371351 checked371351 m low high prime

private def known371479 : List ℕ := [137996647429, 138005563061, 138018937019, 138021854881, 138048659389, 138057576277, 138066494161, 138076898543]
private theorem primes371479 : known371479.Forall Nat.Prime :=
  ⟨p137996647429, p138005563061, p138018937019, p138021854881, p138048659389, p138057576277, p138066494161, p138076898543⟩

private def rows371479 : List Row :=
  [.witness 137996647429 5 4, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 269, .composite 2, .witness 138005563061 7 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .witness 138018937019 10 4, .composite 2, .composite 3, .composite 2, .witness 138021854881 2 13,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .composite 103, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 313, .composite 2, .composite 199,
   .composite 2, .composite 3, .composite 2, .composite 79, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 71,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 138048659389 5 4, .composite 2, .composite 61, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 569, .composite 2,
   .composite 3, .composite 2, .witness 138057576277 5 8, .composite 2, .composite 43,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .witness 138066494161 2 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 138076898543 4 5, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 181,
   .composite 2, .composite 3, .composite 2, .composite 31, .composite 2,
   .composite 227, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 5, .composite 2]

private theorem checked371479 : adjacentBlockCheck known371479 371479 rows371479 = true := by decide +kernel
private theorem block371479 (m : ℕ) (low : 371479 ≤ m) (high : m < 371607)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known371479 primes371479 371479 rows371479 checked371479 m low high prime

private def known371607 : List ℕ := [138099194687, 138106627121, 138111086681, 138115546243, 138133385567, 138137845553, 138160146149, 138175014949]
private theorem primes371607 : known371607.Forall Nat.Prime :=
  ⟨p138099194687, p138106627121, p138111086681, p138115546243, p138133385567, p138137845553, p138160146149, p138175014949⟩

private def rows371607 : List Row :=
  [.composite 3, .composite 2, .composite 7, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 138099194687 4 2, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 138106627121 2 4, .composite 2, .composite 47, .composite 2, .composite 3,
   .composite 2, .witness 138111086681 2 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 138115546243 10 5, .composite 2, .composite 59,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 131, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 419, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .witness 138133385567 4 2, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 138137845553 2 4, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 443, .composite 2, .composite 3, .composite 2, .composite 137,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 491, .composite 2, .composite 53, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 138160146149 7 8, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 337,
   .composite 2, .composite 331, .composite 2, .composite 3, .composite 2,
   .composite 503, .composite 2, .witness 138175014949 5 4, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 127, .composite 2, .composite 251,
   .composite 2, .composite 3, .composite 2]

private theorem checked371607 : adjacentBlockCheck known371607 371607 rows371607 = true := by decide +kernel
private theorem block371607 (m : ℕ) (low : 371607 ≤ m) (high : m < 371735)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known371607 primes371607 371607 rows371607 checked371607 m low high prime

private def known371735 : List ℕ := [138188397107, 138219624779, 138233009197, 138258292559, 138262754561, 138267162359, 138273166189, 138277628371]
private theorem primes371735 : known371735.Forall Nat.Prime :=
  ⟨p138188397107, p138219624779, p138233009197, p138258292559, p138262754561, p138267162359, p138273166189, p138277628371⟩

private def rows371735 : List Row :=
  [.composite 5, .composite 2, .witness 138188397107 10 4, .composite 2, .composite 3,
   .composite 2, .composite 223, .composite 2, .composite 421, .composite 2,
   .composite 3, .composite 2, .composite 41, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 89, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 59,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 367, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 138219624779 10 4,
   .composite 2, .composite 3, .composite 2, .composite 31, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 138233009197 5 4, .composite 2, .composite 3,
   .composite 2, .composite 97, .composite 2, .composite 163, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 29,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 43, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 71, .composite 2, .composite 3,
   .composite 2, .witness 138258292559 4 2, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 138262754561 2 4, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .witness 138267162359 4 13, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .witness 138273166189 5 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 138277628371 10 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2]

private theorem checked371735 : adjacentBlockCheck known371735 371735 rows371735 = true := by decide +kernel
private theorem block371735 (m : ℕ) (low : 371735 ≤ m) (high : m < 371863)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known371735 primes371735 371735 rows371735 checked371735 m low high prime

private def known371863 : List ℕ := [138286553137, 138289528127, 138307378589, 138329693321, 138331180853, 138338619701, 138340107469, 138347546377, 138352009841, 138362424829, 138369864181]
private theorem primes371863 : known371863.Forall Nat.Prime :=
  ⟨p138286553137, p138289528127, p138307378589, p138329693321, p138331180853, p138338619701, p138340107469, p138347546377, p138352009841, p138362424829, p138369864181⟩

private def rows371863 : List Row :=
  [.composite 241, .composite 2, .composite 3, .composite 2, .composite 29,
   .composite 2, .witness 138286553137 2 5, .composite 2, .composite 3, .composite 2,
   .witness 138289528127 4 2, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 257, .composite 2, .composite 373, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 383, .composite 2, .composite 3, .composite 2, .witness 138307378589 7 4,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 41, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 83, .composite 2, .composite 3, .composite 2, .witness 138329693321 2 4,
   .composite 2, .witness 138331180853 8 7, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 138338619701 7 4, .composite 2, .witness 138340107469 5 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 433,
   .composite 2, .composite 3, .composite 2, .witness 138347546377 2 5, .composite 2,
   .composite 431, .composite 2, .composite 3, .composite 2, .witness 138352009841 2 4,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .witness 138362424829 5 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .witness 138369864181 7 7, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 397, .composite 2]

private theorem checked371863 : adjacentBlockCheck known371863 371863 rows371863 = true := by decide +kernel
private theorem block371863 (m : ℕ) (low : 371863 ≤ m) (high : m < 371991)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known371863 primes371863 371863 rows371863 checked371863 m low high prime

private def known371991 : List ℕ := [138383255939, 138393672149, 138401112467, 138411529349, 138420458357, 138427899469, 138429387281, 138433852477, 138463619387]
private theorem primes371991 : known371991.Forall Nat.Prime :=
  ⟨p138383255939, p138393672149, p138401112467, p138411529349, p138420458357, p138427899469, p138429387281, p138433852477, p138463619387⟩

private def rows371991 : List Row :=
  [.composite 3, .composite 2, .composite 41, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 138383255939 10 4, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 53, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .witness 138393672149 7 4, .composite 2, .composite 3,
   .composite 2, .composite 109, .composite 2, .composite 601, .composite 2,
   .composite 3, .composite 2, .witness 138401112467 10 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 138411529349 7 4, .composite 2, .composite 3, .composite 2,
   .composite 29, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .witness 138420458357 8 5, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 138427899469 5 4, .composite 2,
   .witness 138429387281 2 8, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 138433852477 5 4, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 271, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 83, .composite 2,
   .composite 607, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 233, .composite 2, .composite 139, .composite 2, .composite 3,
   .composite 2, .witness 138463619387 10 4, .composite 2, .composite 37, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked371991 : adjacentBlockCheck known371991 371991 rows371991 = true := by decide +kernel
private theorem block371991 (m : ℕ) (low : 371991 ≤ m) (high : m < 372119)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known371991 primes371991 371991 rows371991 checked371991 m low high prime

private def known372119 : List ℕ := [138474038587, 138481481153, 138485946761, 138494878199, 138508275887, 138512741761, 138517207853, 138549961651, 138563361697]
private theorem primes372119 : known372119.Forall Nat.Prime :=
  ⟨p138474038587, p138481481153, p138485946761, p138494878199, p138508275887, p138512741761, p138517207853, p138549961651, p138563361697⟩

private def rows372119 : List Row :=
  [.composite 11, .composite 2, .witness 138474038587 10 2, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 138481481153 2 4, .composite 2, .composite 197,
   .composite 2, .composite 3, .composite 2, .witness 138485946761 2 4, .composite 2,
   .composite 103, .composite 2, .composite 3, .composite 2, .composite 563,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 138494878199 4 2, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 29, .composite 2,
   .composite 3, .composite 2, .composite 61, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .witness 138508275887 4 2, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 138512741761 2 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 138517207853 8 7, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 223, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 47,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 467, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .composite 449, .composite 2, .witness 138549961651 10 5,
   .composite 2, .composite 3, .composite 2, .composite 73, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 251,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 138563361697 14 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2]

private theorem checked372119 : adjacentBlockCheck known372119 372119 rows372119 = true := by decide +kernel
private theorem block372119 (m : ℕ) (low : 372119 ≤ m) (high : m < 372247)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known372119 primes372119 372119 rows372119 checked372119 m low high prime

private def known372247 : List ℕ := [138579740947, 138584208341, 138585697417, 138590164633, 138599099137, 138602077829, 138606545393, 138615480701, 138616969961, 138646756607, 138657182017, 138660161257]
private theorem primes372247 : known372247.Forall Nat.Prime :=
  ⟨p138579740947, p138584208341, p138585697417, p138590164633, p138599099137, p138602077829, p138606545393, p138615480701, p138616969961, p138646756607, p138657182017, p138660161257⟩

private def rows372247 : List Row :=
  [.composite 157, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 37, .composite 2, .composite 191, .composite 2, .composite 3,
   .composite 2, .witness 138579740947 10 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 138584208341 7 4, .composite 2, .witness 138585697417 2 5,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 138590164633 11 4, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 47, .composite 2, .witness 138599099137 14 4, .composite 2, .composite 3,
   .composite 2, .witness 138602077829 7 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 138606545393 2 4, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .witness 138615480701 7 4,
   .composite 2, .witness 138616969961 2 4, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 67, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 199, .composite 2, .composite 29,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 31,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .composite 59, .composite 2, .composite 3,
   .composite 2, .witness 138646756607 4 2, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 138657182017 13 8, .composite 2, .composite 3, .composite 2, .witness 138660161257 14 4,
   .composite 2, .composite 73, .composite 2]

private theorem checked372247 : adjacentBlockCheck known372247 372247 rows372247 = true := by decide +kernel
private theorem block372247 (m : ℕ) (low : 372247 ≤ m) (high : m < 372375)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known372247 primes372247 372247 rows372247 checked372247 m low high prime

private def known372375 : List ℕ := [138664630067, 138679525157, 138682504757, 138688463279, 138691442557, 138713788247, 138719747399, 138727196501, 138736135721, 138742094867, 138754014989]
private theorem primes372375 : known372375.Forall Nat.Prime :=
  ⟨p138664630067, p138679525157, p138682504757, p138688463279, p138691442557, p138713788247, p138719747399, p138727196501, p138736135721, p138742094867, p138754014989⟩

private def rows372375 : List Row :=
  [.composite 3, .composite 2, .witness 138664630067 10 4, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 29,
   .composite 2, .composite 307, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 138679525157 7 8, .composite 2, .composite 3,
   .composite 2, .witness 138682504757 8 5, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 138688463279 4 2,
   .composite 2, .composite 3, .composite 2, .witness 138691442557 5 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 53, .composite 2, .composite 131, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .witness 138713788247 4 2, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 138719747399 4 2, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .witness 138727196501 7 4, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 59, .composite 2, .composite 173,
   .composite 2, .composite 3, .composite 2, .witness 138736135721 2 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 37,
   .composite 2, .witness 138742094867 10 8, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .witness 138754014989 7 4, .composite 2, .composite 179,
   .composite 2, .composite 3, .composite 2]

private theorem checked372375 : adjacentBlockCheck known372375 372375 rows372375 = true := by decide +kernel
private theorem block372375 (m : ℕ) (low : 372375 ≤ m) (high : m < 372503)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known372375 primes372375 372375 rows372375 checked372375 m low high prime

private def known372503 : List ℕ := [138764445119, 138773385433, 138785306509, 138835976441, 138838957319, 138840447743, 138852371633]
private theorem primes372503 : known372503.Forall Nat.Prime :=
  ⟨p138764445119, p138773385433, p138785306509, p138835976441, p138838957319, p138840447743, p138852371633⟩

private def rows372503 : List Row :=
  [.composite 137, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 43, .composite 2, .witness 138764445119 4 2, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 151,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .witness 138773385433 11 4, .composite 2, .composite 3, .composite 2, .composite 31,
   .composite 2, .composite 401, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 138785306509 5 4, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 103, .composite 2,
   .composite 37, .composite 2, .composite 3, .composite 2, .composite 379,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 29, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 47, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 229, .composite 2, .composite 3, .composite 2, .composite 67,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 409, .composite 2, .composite 239, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 138835976441 2 4,
   .composite 2, .composite 3, .composite 2, .witness 138838957319 4 2, .composite 2,
   .witness 138840447743 4 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 138852371633 2 4, .composite 2]

private theorem checked372503 : adjacentBlockCheck known372503 372503 rows372503 = true := by decide +kernel
private theorem block372503 (m : ℕ) (low : 372503 ≤ m) (high : m < 372631)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known372503 primes372503 372503 rows372503 checked372503 m low high prime

private def known372631 : List ℕ := [138858333767, 138870258407, 138876220867, 138880692877, 138888146317, 138897090533, 138910507823, 138911998669, 138919452953, 138929889067, 138934362113, 138943307957]
private theorem primes372631 : known372631.Forall Nat.Prime :=
  ⟨p138858333767, p138870258407, p138876220867, p138880692877, p138888146317, p138897090533, p138910507823, p138911998669, p138919452953, p138929889067, p138934362113, p138943307957⟩

private def rows372631 : List Row :=
  [.composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 138858333767 4 2, .composite 2, .composite 3, .composite 2,
   .composite 191, .composite 2, .composite 53, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 41, .composite 2,
   .composite 3, .composite 2, .witness 138870258407 4 2, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 138876220867 10 2, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 138880692877 5 4, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 138888146317 5 4, .composite 2, .composite 29, .composite 2,
   .composite 3, .composite 2, .composite 193, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 138897090533 8 7, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 59, .composite 2, .composite 3,
   .composite 2, .witness 138910507823 4 5, .composite 2, .witness 138911998669 5 4, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 138919452953 2 4, .composite 2,
   .composite 67, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 199, .composite 2, .composite 3, .composite 2,
   .composite 41, .composite 2, .witness 138929889067 10 7, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .witness 138934362113 2 4, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .witness 138943307957 8 5, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2]

private theorem checked372631 : adjacentBlockCheck known372631 372631 rows372631 = true := by decide +kernel
private theorem block372631 (m : ℕ) (low : 372631 ≤ m) (high : m < 372759)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known372631 primes372631 372631 rows372631 checked372631 m low high prime

theorem group368663 (m : ℕ) (low : 368663 ≤ m) (high : m < 372759)
    (prime : m.Prime) : AdjacentRepresented m := by
  by_cases h370711 : m < 370711
  ·
    by_cases h369687 : m < 369687
    ·
      by_cases h369175 : m < 369175
      ·
        by_cases h368919 : m < 368919
        ·
          by_cases h368791 : m < 368791
          ·
            exact block368663 m low h368791 prime
          ·
            exact block368791 m (Nat.le_of_not_gt h368791) h368919 prime
        ·
          by_cases h369047 : m < 369047
          ·
            exact block368919 m (Nat.le_of_not_gt h368919) h369047 prime
          ·
            exact block369047 m (Nat.le_of_not_gt h369047) h369175 prime
      ·
        by_cases h369431 : m < 369431
        ·
          by_cases h369303 : m < 369303
          ·
            exact block369175 m (Nat.le_of_not_gt h369175) h369303 prime
          ·
            exact block369303 m (Nat.le_of_not_gt h369303) h369431 prime
        ·
          by_cases h369559 : m < 369559
          ·
            exact block369431 m (Nat.le_of_not_gt h369431) h369559 prime
          ·
            exact block369559 m (Nat.le_of_not_gt h369559) h369687 prime
    ·
      by_cases h370199 : m < 370199
      ·
        by_cases h369943 : m < 369943
        ·
          by_cases h369815 : m < 369815
          ·
            exact block369687 m (Nat.le_of_not_gt h369687) h369815 prime
          ·
            exact block369815 m (Nat.le_of_not_gt h369815) h369943 prime
        ·
          by_cases h370071 : m < 370071
          ·
            exact block369943 m (Nat.le_of_not_gt h369943) h370071 prime
          ·
            exact block370071 m (Nat.le_of_not_gt h370071) h370199 prime
      ·
        by_cases h370455 : m < 370455
        ·
          by_cases h370327 : m < 370327
          ·
            exact block370199 m (Nat.le_of_not_gt h370199) h370327 prime
          ·
            exact block370327 m (Nat.le_of_not_gt h370327) h370455 prime
        ·
          by_cases h370583 : m < 370583
          ·
            exact block370455 m (Nat.le_of_not_gt h370455) h370583 prime
          ·
            exact block370583 m (Nat.le_of_not_gt h370583) h370711 prime
  ·
    by_cases h371735 : m < 371735
    ·
      by_cases h371223 : m < 371223
      ·
        by_cases h370967 : m < 370967
        ·
          by_cases h370839 : m < 370839
          ·
            exact block370711 m (Nat.le_of_not_gt h370711) h370839 prime
          ·
            exact block370839 m (Nat.le_of_not_gt h370839) h370967 prime
        ·
          by_cases h371095 : m < 371095
          ·
            exact block370967 m (Nat.le_of_not_gt h370967) h371095 prime
          ·
            exact block371095 m (Nat.le_of_not_gt h371095) h371223 prime
      ·
        by_cases h371479 : m < 371479
        ·
          by_cases h371351 : m < 371351
          ·
            exact block371223 m (Nat.le_of_not_gt h371223) h371351 prime
          ·
            exact block371351 m (Nat.le_of_not_gt h371351) h371479 prime
        ·
          by_cases h371607 : m < 371607
          ·
            exact block371479 m (Nat.le_of_not_gt h371479) h371607 prime
          ·
            exact block371607 m (Nat.le_of_not_gt h371607) h371735 prime
    ·
      by_cases h372247 : m < 372247
      ·
        by_cases h371991 : m < 371991
        ·
          by_cases h371863 : m < 371863
          ·
            exact block371735 m (Nat.le_of_not_gt h371735) h371863 prime
          ·
            exact block371863 m (Nat.le_of_not_gt h371863) h371991 prime
        ·
          by_cases h372119 : m < 372119
          ·
            exact block371991 m (Nat.le_of_not_gt h371991) h372119 prime
          ·
            exact block372119 m (Nat.le_of_not_gt h372119) h372247 prime
      ·
        by_cases h372503 : m < 372503
        ·
          by_cases h372375 : m < 372375
          ·
            exact block372247 m (Nat.le_of_not_gt h372247) h372375 prime
          ·
            exact block372375 m (Nat.le_of_not_gt h372375) h372503 prime
        ·
          by_cases h372631 : m < 372631
          ·
            exact block372503 m (Nat.le_of_not_gt h372503) h372631 prime
          ·
            exact block372631 m (Nat.le_of_not_gt h372631) high prime


end AdjacentData
end SunA154258.SquareCertificate
