import AdjacentCertificate
import SquareAdjacentStripPrimesD02S126
import SquareAdjacentStripPrimesD03S197
import SquareAdjacentStripPrimesD04S127
import SquareAdjacentStripPrimesD05S046
import SquareAdjacentStripPrimesD06S012
import SquareAdjacentStripPrimesD07S002
import SquareAdjacentStripPrimesD08S000

namespace SunA154258.SquareCertificate
namespace AdjacentData

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private def known1753111 : List ℕ := [3073496353153, 3073538428561, 3073629593303, 3073643618707, 3073811926429]
private theorem primes1753111 : known1753111.Forall Nat.Prime :=
  ⟨p3073496353153, p3073538428561, p3073629593303, p3073643618707, p3073811926429⟩

private def rows1753111 : List Row :=
  [.composite 19, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 601, .composite 2, .composite 3, .composite 2,
   .composite 227, .composite 2, .composite 877, .composite 2, .composite 3,
   .composite 2, .composite 937, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 277, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3073496353153 2 7, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .witness 3073538428561 13 4, .composite 2, .composite 43, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 103, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3073629593303 4 5, .composite 2, .composite 3, .composite 2,
   .witness 3073643618707 10 2, .composite 2, .composite 461, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 67, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 41, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 139, .composite 2, .composite 3, .composite 2,
   .composite 89, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 433, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 389, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3073811926429 5 4, .composite 2,
   .composite 907, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 1091, .composite 2]

private theorem checked1753111 : adjacentBlockCheck known1753111 1753111 rows1753111 = true := by decide +kernel
private theorem block1753111 (m : ℕ) (low : 1753111 ≤ m) (high : m < 1753239)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1753111 primes1753111 1753111 rows1753111 checked1753111 m low high prime

private def known1753239 : List ℕ := [3073861017047, 3073882055473, 3074022317477, 3074029330237, 3074092449457, 3074211675629]
private theorem primes1753239 : known1753239.Forall Nat.Prime :=
  ⟨p3073861017047, p3073882055473, p3074022317477, p3074029330237, p3074092449457, p3074211675629⟩

private def rows1753239 : List Row :=
  [.composite 3, .composite 2, .composite 7, .composite 2, .witness 3073861017047 4 2,
   .composite 2, .composite 3, .composite 2, .composite 79, .composite 2,
   .witness 3073882055473 11 8, .composite 2, .composite 3, .composite 2, .composite 29,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 101, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 599,
   .composite 2, .composite 3, .composite 2, .composite 307, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3074022317477 8 5, .composite 2, .witness 3074029330237 5 8, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 59,
   .composite 2, .composite 3, .composite 2, .composite 331, .composite 2,
   .witness 3074092449457 2 5, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 37, .composite 2, .composite 1277, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 317, .composite 2,
   .composite 3, .composite 2, .composite 1087, .composite 2, .composite 167,
   .composite 2, .composite 3, .composite 2, .composite 1129, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3074211675629 7 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 353, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 709, .composite 2,
   .composite 3, .composite 2, .composite 491, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2]

private theorem checked1753239 : adjacentBlockCheck known1753239 1753239 rows1753239 = true := by decide +kernel
private theorem block1753239 (m : ℕ) (low : 1753239 ≤ m) (high : m < 1753367)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1753239 primes1753239 1753239 rows1753239 checked1753239 m low high prime

private def known1753367 : List ℕ := [3074316877109, 3074337917401, 3074422080397, 3074471175877, 3074548326643, 3074555340029, 3074618464657, 3074660547817, 3074695616977]
private theorem primes1753367 : known1753367.Forall Nat.Prime :=
  ⟨p3074316877109, p3074337917401, p3074422080397, p3074471175877, p3074548326643, p3074555340029, p3074618464657, p3074660547817, p3074695616977⟩

private def rows1753367 : List Row :=
  [.composite 7, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .witness 3074316877109 7 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3074337917401 13 4, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 73, .composite 2, .composite 3, .composite 2, .composite 31,
   .composite 2, .composite 37, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 53, .composite 2, .composite 3,
   .composite 2, .witness 3074422080397 5 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3074471175877 5 4, .composite 2, .composite 3, .composite 2, .composite 59,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 47, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3074548326643 10 5, .composite 2, .witness 3074555340029 7 8,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 41, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 67, .composite 2, .witness 3074618464657 2 5, .composite 2, .composite 3,
   .composite 2, .composite 137, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 97, .composite 2, .witness 3074660547817 2 5,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .witness 3074695616977 14 4,
   .composite 2, .composite 109, .composite 2, .composite 3, .composite 2,
   .composite 71, .composite 2, .composite 127, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2]

private theorem checked1753367 : adjacentBlockCheck known1753367 1753367 rows1753367 = true := by decide +kernel
private theorem block1753367 (m : ℕ) (low : 1753367 ≤ m) (high : m < 1753495)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1753367 primes1753367 1753367 rows1753367 checked1753367 m low high prime

private def known1753495 : List ℕ := [3074807840353, 3074821869263, 3074828883359, 3074892010357, 3074927081207, 3074948123789, 3074969166461, 3074976179117, 3075039309217, 3075102438347, 3075123481607, 3075137510441, 3075158553707]
private theorem primes1753495 : known1753495.Forall Nat.Prime :=
  ⟨p3074807840353, p3074821869263, p3074828883359, p3074892010357, p3074927081207, p3074948123789, p3074969166461, p3074976179117, p3075039309217, p3075102438347, p3075123481607, p3075137510441, p3075158553707⟩

private def rows1753495 : List Row :=
  [.composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 593, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 257, .composite 2, .witness 3074807840353 14 8, .composite 2,
   .composite 3, .composite 2, .witness 3074821869263 4 5, .composite 2, .witness 3074828883359 4 2,
   .composite 2, .composite 3, .composite 2, .composite 47, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3074892010357 5 4, .composite 2, .composite 3,
   .composite 2, .composite 37, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .witness 3074927081207 4 2, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 3074948123789 7 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3074969166461 7 4,
   .composite 2, .witness 3074976179117 17 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 191, .composite 2, .composite 401, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 3075039309217 2 5,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3075102438347 10 4, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .witness 3075123481607 4 2, .composite 2,
   .composite 3, .composite 2, .witness 3075137510441 2 4, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .witness 3075158553707 10 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 211, .composite 2]

private theorem checked1753495 : adjacentBlockCheck known1753495 1753495 rows1753495 = true := by decide +kernel
private theorem block1753495 (m : ℕ) (low : 1753495 ≤ m) (high : m < 1753623)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1753495 primes1753495 1753495 rows1753495 checked1753495 m low high prime

private def known1753623 : List ℕ := [3075242726953, 3075284815181, 3075291829739, 3075368990927, 3075432123469, 3075579435287, 3075628539913]
private theorem primes1753623 : known1753623.Forall Nat.Prime :=
  ⟨p3075242726953, p3075284815181, p3075291829739, p3075368990927, p3075432123469, p3075579435287, p3075628539913⟩

private def rows1753623 : List Row :=
  [.composite 3, .composite 2, .composite 5, .composite 2, .composite 619,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3075242726953 14 8,
   .composite 2, .composite 31, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3075284815181 7 4, .composite 2, .witness 3075291829739 10 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 59,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 97, .composite 2, .composite 3, .composite 2, .composite 167,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .witness 3075368990927 4 2, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 73, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .witness 3075432123469 5 4, .composite 2,
   .composite 41, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 1019, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 181, .composite 2, .composite 47, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 79, .composite 2,
   .composite 997, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 311, .composite 2, .composite 3, .composite 2,
   .witness 3075579435287 4 2, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3075628539913 11 4,
   .composite 2, .composite 3, .composite 2]

private theorem checked1753623 : adjacentBlockCheck known1753623 1753623 rows1753623 = true := by decide +kernel
private theorem block1753623 (m : ℕ) (low : 1753623 ≤ m) (high : m < 1753751)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1753623 primes1753623 1753623 rows1753623 checked1753623 m low high prime

private def known1753751 : List ℕ := [3075649584947, 3075705705353, 3075733765717, 3075775856513, 3075810932339, 3075923176559, 3075986314789, 3076000345601, 3076049453669, 3076084530949]
private theorem primes1753751 : known1753751.Forall Nat.Prime :=
  ⟨p3075649584947, p3075705705353, p3075733765717, p3075775856513, p3075810932339, p3075923176559, p3075986314789, p3076000345601, p3076049453669, p3076084530949⟩

private def rows1753751 : List Row :=
  [.composite 283, .composite 2, .witness 3075649584947 10 4, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3075705705353 2 4, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3075733765717 5 4, .composite 2, .composite 3, .composite 2,
   .composite 103, .composite 2, .composite 1229, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 3075775856513 2 4, .composite 2,
   .composite 3, .composite 2, .composite 613, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3075810932339 10 4, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 61, .composite 2, .composite 823, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .composite 53, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 3075923176559 4 2, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 37, .composite 2, .composite 3, .composite 2,
   .composite 43, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 157, .composite 2, .witness 3075986314789 5 4, .composite 2,
   .composite 3, .composite 2, .witness 3076000345601 2 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 67, .composite 2,
   .composite 1283, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3076049453669 7 4, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .witness 3076084530949 7 7, .composite 2]

private theorem checked1753751 : adjacentBlockCheck known1753751 1753751 rows1753751 = true := by decide +kernel
private theorem block1753751 (m : ℕ) (low : 1753751 ≤ m) (high : m < 1753879)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1753751 primes1753751 1753751 rows1753751 checked1753751 m low high prime

private def known1753879 : List ℕ := [3076105577663, 3076126623937, 3076154686547, 3076168717579, 3076175733313, 3076273952753, 3076316047247, 3076344110221, 3076386205147, 3076400236919, 3076442332429, 3076449348299, 3076484428079]
private theorem primes1753879 : known1753879.Forall Nat.Prime :=
  ⟨p3076105577663, p3076126623937, p3076154686547, p3076168717579, p3076175733313, p3076273952753, p3076316047247, p3076344110221, p3076386205147, p3076400236919, p3076442332429, p3076449348299, p3076484428079⟩

private def rows1753879 : List Row :=
  [.composite 79, .composite 2, .composite 3, .composite 2, .witness 3076105577663 4 5,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3076126623937 14 4, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3076154686547 10 4, .composite 2,
   .composite 3, .composite 2, .witness 3076168717579 10 7, .composite 2, .witness 3076175733313 11 4,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 109, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 3076273952753 2 4, .composite 2, .composite 61,
   .composite 2, .composite 3, .composite 2, .composite 773, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .witness 3076316047247 4 2,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 29, .composite 2, .witness 3076344110221 7 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .witness 3076386205147 10 7,
   .composite 2, .composite 3, .composite 2, .witness 3076400236919 4 7, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3076442332429 5 4, .composite 2, .witness 3076449348299 10 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 103, .composite 2,
   .composite 3, .composite 2, .witness 3076484428079 4 2, .composite 2, .composite 47,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 5, .composite 2]

private theorem checked1753879 : adjacentBlockCheck known1753879 1753879 rows1753879 = true := by decide +kernel
private theorem block1753879 (m : ℕ) (low : 1753879 ≤ m) (high : m < 1754007)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1753879 primes1753879 1753879 rows1753879 checked1753879 m low high prime

private def known1754007 : List ℕ := [3076631764637, 3076737007529, 3076912416761]
private theorem primes1754007 : known1754007.Forall Nat.Prime :=
  ⟨p3076631764637, p3076737007529, p3076912416761⟩

private def rows1754007 : List Row :=
  [.composite 3, .composite 2, .composite 17, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 647, .composite 2, .composite 3, .composite 2, .composite 41,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 227, .composite 2, .composite 3,
   .composite 2, .witness 3076631764637 7 8, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 139,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 173, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 353, .composite 2, .composite 37, .composite 2, .composite 3,
   .composite 2, .witness 3076737007529 2 8, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 733, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 433, .composite 2, .composite 3, .composite 2,
   .composite 47, .composite 2, .composite 769, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 89,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 677, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .witness 3076912416761 2 4, .composite 2, .composite 3, .composite 2,
   .composite 73, .composite 2, .composite 1051, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 617,
   .composite 2, .composite 3, .composite 2]

private theorem checked1754007 : adjacentBlockCheck known1754007 1754007 rows1754007 = true := by decide +kernel
private theorem block1754007 (m : ℕ) (low : 1754007 ≤ m) (high : m < 1754135)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1754007 primes1754007 1754007 rows1754007 checked1754007 m low high prime

private def known1754135 : List ℕ := [3077017663921, 3077031697601, 3077052747407, 3077115897019, 3077122913759, 3077179047713, 3077249215673, 3077326401353, 3077347452167]
private theorem primes1754135 : known1754135.Forall Nat.Prime :=
  ⟨p3077017663921, p3077031697601, p3077052747407, p3077115897019, p3077122913759, p3077179047713, p3077249215673, p3077326401353, p3077347452167⟩

private def rows1754135 : List Row :=
  [.composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .witness 3077017663921 11 8, .composite 2,
   .composite 3, .composite 2, .witness 3077031697601 2 4, .composite 2, .composite 269,
   .composite 2, .composite 3, .composite 2, .witness 3077052747407 4 2, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 157, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 151, .composite 2, .composite 3,
   .composite 2, .witness 3077115897019 10 7, .composite 2, .witness 3077122913759 4 7, .composite 2,
   .composite 3, .composite 2, .composite 61, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 271, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3077179047713 2 4,
   .composite 2, .composite 293, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 31, .composite 2, .composite 3,
   .composite 2, .composite 409, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 3077249215673 2 4,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 373,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 569, .composite 2, .composite 3,
   .composite 2, .witness 3077326401353 2 4, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .witness 3077347452167 4 2, .composite 2, .composite 29,
   .composite 2, .composite 3, .composite 2, .composite 449, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 233, .composite 2, .composite 3,
   .composite 2, .composite 67, .composite 2]

private theorem checked1754135 : adjacentBlockCheck known1754135 1754135 rows1754135 = true := by decide +kernel
private theorem block1754135 (m : ℕ) (low : 1754135 ≤ m) (high : m < 1754263)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1754135 primes1754135 1754135 rows1754135 checked1754135 m low high prime

private def known1754263 : List ℕ := [3077473758451, 3077522878291, 3077543929771, 3077579015807, 3077600067469, 3077649188303, 3077775500873, 3077838658117, 3077852692721, 3077873745761]
private theorem primes1754263 : known1754263.Forall Nat.Prime :=
  ⟨p3077473758451, p3077522878291, p3077543929771, p3077579015807, p3077600067469, p3077649188303, p3077775500873, p3077838658117, p3077852692721, p3077873745761⟩

private def rows1754263 : List Row :=
  [.composite 7, .composite 2, .composite 3, .composite 2, .composite 41,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .witness 3077473758451 10 5, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3077522878291 10 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 3077543929771 10 5, .composite 2, .composite 3, .composite 2, .composite 29,
   .composite 2, .composite 61, .composite 2, .composite 3, .composite 2,
   .witness 3077579015807 4 2, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3077600067469 5 4, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 283,
   .composite 2, .composite 3, .composite 2, .composite 31, .composite 2,
   .witness 3077649188303 4 5, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 1289, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 71, .composite 2, .composite 223, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 311, .composite 2,
   .composite 53, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .witness 3077775500873 2 4, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 47, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3077838658117 5 4,
   .composite 2, .composite 3, .composite 2, .witness 3077852692721 2 8, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .witness 3077873745761 2 4,
   .composite 2, .composite 7, .composite 2]

private theorem checked1754263 : adjacentBlockCheck known1754263 1754263 rows1754263 = true := by decide +kernel
private theorem block1754263 (m : ℕ) (low : 1754263 ≤ m) (high : m < 1754391)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1754263 primes1754263 1754263 rows1754263 checked1754263 m low high prime

private def known1754391 : List ℕ := [3077943921629, 3077957956867, 3077986024517, 3078049186907, 3078084275801, 3078105329183, 3078133400519, 3078238669069, 3078259722997]
private theorem primes1754391 : known1754391.Forall Nat.Prime :=
  ⟨p3077943921629, p3077957956867, p3077986024517, p3078049186907, p3078084275801, p3078105329183, p3078133400519, p3078238669069, p3078259722997⟩

private def rows1754391 : List Row :=
  [.composite 3, .composite 2, .composite 173, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 103, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3077943921629 7 4, .composite 2, .composite 3, .composite 2,
   .witness 3077957956867 10 2, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 3077986024517 8 10, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 37, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3078049186907 10 4, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 43, .composite 2, .composite 3,
   .composite 2, .witness 3078084275801 2 4, .composite 2, .composite 691, .composite 2,
   .composite 3, .composite 2, .witness 3078105329183 4 5, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 3078133400519 4 2, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 29, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 821, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 59, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .witness 3078238669069 5 4, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3078259722997 5 4, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 37, .composite 2, .composite 3,
   .composite 2, .composite 31, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .composite 41, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked1754391 : adjacentBlockCheck known1754391 1754391 rows1754391 = true := by decide +kernel
private theorem block1754391 (m : ℕ) (low : 1754391 ≤ m) (high : m < 1754519)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1754391 primes1754391 1754391 rows1754391 checked1754391 m low high prime

private def known1754519 : List ℕ := [3078364993721, 3078379029959, 3078442193161, 3078484302709, 3078505357481, 3078547467071, 3078554485507, 3078589577093, 3078652742857, 3078680816677, 3078722927563, 3078758013389]
private theorem primes1754519 : known1754519.Forall Nat.Prime :=
  ⟨p3078364993721, p3078379029959, p3078442193161, p3078484302709, p3078505357481, p3078547467071, p3078554485507, p3078589577093, p3078652742857, p3078680816677, p3078722927563, p3078758013389⟩

private def rows1754519 : List Row :=
  [.composite 13, .composite 2, .composite 883, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3078364993721 2 4, .composite 2,
   .composite 3, .composite 2, .witness 3078379029959 4 2, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 83, .composite 2,
   .composite 257, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3078442193161 13 4, .composite 2, .composite 113, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 3078484302709 5 4, .composite 2, .composite 193,
   .composite 2, .composite 3, .composite 2, .witness 3078505357481 2 4, .composite 2,
   .composite 31, .composite 2, .composite 3, .composite 2, .composite 109,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3078547467071 4 7, .composite 2, .witness 3078554485507 10 2, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .witness 3078589577093 8 7, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 701,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3078652742857 2 5, .composite 2, .composite 653, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3078680816677 5 4, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 3078722927563 10 5, .composite 2, .composite 3, .composite 2, .composite 97,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3078758013389 20 7, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2]

private theorem checked1754519 : adjacentBlockCheck known1754519 1754519 rows1754519 = true := by decide +kernel
private theorem block1754519 (m : ℕ) (low : 1754519 ≤ m) (high : m < 1754647)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1754519 primes1754519 1754519 rows1754519 checked1754519 m low high prime

private def known1754647 : List ℕ := [3078807150239, 3078828205787, 3078905411717, 3078968580593, 3079017712343, 3079073863273, 3079122996041, 3079144052561]
private theorem primes1754647 : known1754647.Forall Nat.Prime :=
  ⟨p3078807150239, p3078828205787, p3078905411717, p3078968580593, p3079017712343, p3079073863273, p3079122996041, p3079144052561⟩

private def rows1754647 : List Row :=
  [.composite 23, .composite 2, .composite 3, .composite 2, .composite 37,
   .composite 2, .witness 3078807150239 4 7, .composite 2, .composite 3, .composite 2,
   .composite 577, .composite 2, .witness 3078828205787 10 8, .composite 2, .composite 3,
   .composite 2, .composite 67, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 53,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 41, .composite 2, .composite 3, .composite 2, .witness 3078905411717 8 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3078968580593 2 4, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 3079017712343 4 5, .composite 2, .composite 3, .composite 2,
   .composite 191, .composite 2, .composite 59, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3079073863273 2 7, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 179, .composite 2, .composite 3, .composite 2, .composite 251,
   .composite 2, .witness 3079122996041 2 4, .composite 2, .composite 3, .composite 2,
   .composite 643, .composite 2, .witness 3079144052561 2 8, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 41, .composite 2, .composite 29,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 151,
   .composite 2, .composite 149, .composite 2]

private theorem checked1754647 : adjacentBlockCheck known1754647 1754647 rows1754647 = true := by decide +kernel
private theorem block1754647 (m : ℕ) (low : 1754647 ≤ m) (high : m < 1754775)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1754647 primes1754647 1754647 rows1754647 checked1754647 m low high prime

private def known1754775 : List ℕ := [3079326549073, 3079333568587, 3079473954629, 3079495012631, 3079537129301, 3079558187677, 3079642421701, 3079670500189]
private theorem primes1754775 : known1754775.Forall Nat.Prime :=
  ⟨p3079326549073, p3079333568587, p3079473954629, p3079495012631, p3079537129301, p3079558187677, p3079642421701, p3079670500189⟩

private def rows1754775 : List Row :=
  [.composite 3, .composite 2, .composite 53, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 157,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .witness 3079326549073 11 8, .composite 2, .witness 3079333568587 10 7, .composite 2,
   .composite 3, .composite 2, .composite 1117, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 89, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 79, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 137, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 47,
   .composite 2, .composite 3, .composite 2, .witness 3079473954629 7 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3079495012631 4 7,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .witness 3079537129301 7 4, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .witness 3079558187677 5 4, .composite 2, .composite 83,
   .composite 2, .composite 3, .composite 2, .composite 37, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 929, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 211, .composite 2, .composite 3,
   .composite 2, .witness 3079642421701 7 7, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .witness 3079670500189 5 4,
   .composite 2, .composite 3, .composite 2]

private theorem checked1754775 : adjacentBlockCheck known1754775 1754775 rows1754775 = true := by decide +kernel
private theorem block1754775 (m : ℕ) (low : 1754775 ≤ m) (high : m < 1754903)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1754775 primes1754775 1754775 rows1754775 checked1754775 m low high prime

private def known1754903 : List ℕ := [3079712617843, 3079810893541, 3079860032201, 3079874071847, 3079923210817, 3080105730521]
private theorem primes1754903 : known1754903.Forall Nat.Prime :=
  ⟨p3079712617843, p3079810893541, p3079860032201, p3079874071847, p3079923210817, p3080105730521⟩

private def rows1754903 : List Row :=
  [.composite 1193, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .witness 3079712617843 10 5, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 659,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 47, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3079810893541 7 7, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 37,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .witness 3079860032201 2 4, .composite 2, .composite 3, .composite 2, .witness 3079874071847 4 2,
   .composite 2, .composite 43, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .witness 3079923210817 2 5, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 199, .composite 2,
   .composite 499, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 53, .composite 2, .composite 3, .composite 2,
   .composite 29, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 263, .composite 2, .composite 937, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 131,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 3080105730521 2 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2]

private theorem checked1754903 : adjacentBlockCheck known1754903 1754903 rows1754903 = true := by decide +kernel
private theorem block1754903 (m : ℕ) (low : 1754903 ≤ m) (high : m < 1755031)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1754903 primes1754903 1754903 rows1754903 checked1754903 m low high prime

private def known1755031 : List ℕ := [3080154871349, 3080168911661, 3080175931829, 3080232093313, 3080379520189, 3080421642691, 3080491847681]
private theorem primes1755031 : known1755031.Forall Nat.Prime :=
  ⟨p3080154871349, p3080168911661, p3080175931829, p3080232093313, p3080379520189, p3080421642691, p3080491847681⟩

private def rows1755031 : List Row :=
  [.composite 61, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3080154871349 7 4, .composite 2, .composite 3, .composite 2,
   .witness 3080168911661 7 4, .composite 2, .witness 3080175931829 7 4, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 257, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3080232093313 2 7, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 1033, .composite 2, .composite 3, .composite 2,
   .composite 149, .composite 2, .composite 59, .composite 2, .composite 3,
   .composite 2, .composite 101, .composite 2, .composite 719, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .witness 3080379520189 5 4, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .composite 29, .composite 2,
   .composite 3, .composite 2, .witness 3080421642691 10 5, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 307, .composite 2,
   .composite 47, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 3080491847681 2 4, .composite 2, .composite 3,
   .composite 2, .composite 397, .composite 2, .composite 73, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 359, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 181, .composite 2]

private theorem checked1755031 : adjacentBlockCheck known1755031 1755031 rows1755031 = true := by decide +kernel
private theorem block1755031 (m : ℕ) (low : 1755031 ≤ m) (high : m < 1755159)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1755031 primes1755031 1755031 rows1755031 checked1755031 m low high prime

private def known1755159 : List ℕ := [3080590135901, 3080653322029, 3080660342593, 3080716508801, 3080758633679, 3080870968073, 3080913094001, 3080948199157]
private theorem primes1755159 : known1755159.Forall Nat.Prime :=
  ⟨p3080590135901, p3080653322029, p3080660342593, p3080716508801, p3080758633679, p3080870968073, p3080913094001, p3080948199157⟩

private def rows1755159 : List Row :=
  [.composite 3, .composite 2, .witness 3080590135901 7 4, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 29, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3080653322029 5 4, .composite 2, .witness 3080660342593 2 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 59, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .witness 3080716508801 2 4, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 241,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3080758633679 4 2, .composite 2, .composite 1213, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 43, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 103,
   .composite 2, .composite 3, .composite 2, .composite 109, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .witness 3080870968073 2 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 31, .composite 2, .witness 3080913094001 2 4,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .witness 3080948199157 5 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 131, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 29,
   .composite 2, .composite 3, .composite 2]

private theorem checked1755159 : adjacentBlockCheck known1755159 1755159 rows1755159 = true := by decide +kernel
private theorem block1755159 (m : ℕ) (low : 1755159 ≤ m) (high : m < 1755287)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1755159 primes1755159 1755159 rows1755159 checked1755159 m low high prime

private def known1755287 : List ℕ := [3081032452367, 3081144791749, 3081186919507, 3081229047647, 3081285218659, 3081327347471, 3081432670747]
private theorem primes1755287 : known1755287.Forall Nat.Prime :=
  ⟨p3081032452367, p3081144791749, p3081186919507, p3081229047647, p3081285218659, p3081327347471, p3081432670747⟩

private def rows1755287 : List Row :=
  [.witness 3081032452367 4 2, .composite 2, .composite 383, .composite 2, .composite 3,
   .composite 2, .composite 331, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 53, .composite 2, .composite 3, .composite 2, .composite 647,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 37, .composite 2, .witness 3081144791749 5 4, .composite 2, .composite 3,
   .composite 2, .composite 547, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 1171, .composite 2, .witness 3081186919507 10 2,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 3081229047647 4 2, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 277, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3081285218659 10 7, .composite 2, .composite 367,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 83, .composite 2, .composite 3, .composite 2, .witness 3081327347471 4 7,
   .composite 2, .composite 887, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 199, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 43, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3081432670747 10 2,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 281, .composite 2, .composite 97, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2]

private theorem checked1755287 : adjacentBlockCheck known1755287 1755287 rows1755287 = true := by decide +kernel
private theorem block1755287 (m : ℕ) (low : 1755287 ≤ m) (high : m < 1755415)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1755287 primes1755287 1755287 rows1755287 checked1755287 m low high prime

private def known1755415 : List ℕ := [3081502887187, 3081580126081, 3081608213399, 3081734606989, 3081748650901, 3081755672063, 3081790782989, 3081818871097, 3081839937263, 3081875047709]
private theorem primes1755415 : known1755415.Forall Nat.Prime :=
  ⟨p3081502887187, p3081580126081, p3081608213399, p3081734606989, p3081748650901, p3081755672063, p3081790782989, p3081818871097, p3081839937263, p3081875047709⟩

private def rows1755415 : List Row :=
  [.composite 5, .composite 2, .composite 3, .composite 2, .composite 1091,
   .composite 2, .witness 3081502887187 10 2, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 59, .composite 2, .composite 3,
   .composite 2, .composite 73, .composite 2, .composite 337, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 3081580126081 2 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 283,
   .composite 2, .witness 3081608213399 4 2, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 677, .composite 2, .composite 431, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 353,
   .composite 2, .composite 3, .composite 2, .composite 347, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3081734606989 7 7, .composite 2, .composite 3,
   .composite 2, .witness 3081748650901 7 7, .composite 2, .witness 3081755672063 16 2, .composite 2,
   .composite 3, .composite 2, .composite 41, .composite 2, .composite 31,
   .composite 2, .composite 3, .composite 2, .witness 3081790782989 7 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 3081818871097 2 5, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3081839937263 4 5, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 3081875047709 7 4, .composite 2, .composite 1013,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 509, .composite 2]

private theorem checked1755415 : adjacentBlockCheck known1755415 1755415 rows1755415 = true := by decide +kernel
private theorem block1755415 (m : ℕ) (low : 1755415 ≤ m) (high : m < 1755543)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1755415 primes1755415 1755415 rows1755415 checked1755415 m low high prime

private def known1755543 : List ℕ := [3081966335639, 3082001446967, 3082022513753, 3082029535853, 3082071669881, 3082085714567, 3082127848777, 3082233185621, 3082282340413, 3082317456347]
private theorem primes1755543 : known1755543.Forall Nat.Prime :=
  ⟨p3081966335639, p3082001446967, p3082022513753, p3082029535853, p3082071669881, p3082085714567, p3082127848777, p3082233185621, p3082282340413, p3082317456347⟩

private def rows1755543 : List Row :=
  [.composite 3, .composite 2, .composite 5, .composite 2, .composite 1109,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 3081966335639 4 7, .composite 2, .composite 3, .composite 2, .composite 389,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .witness 3082001446967 4 2, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3082022513753 2 4, .composite 2, .witness 3082029535853 8 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 73,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .witness 3082071669881 2 4, .composite 2, .composite 3, .composite 2, .witness 3082085714567 4 2,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3082127848777 2 5, .composite 2, .composite 67, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .composite 71,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 31, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3082233185621 7 4, .composite 2, .composite 29, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .witness 3082282340413 7 10, .composite 2, .composite 3, .composite 2, .composite 43,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 3082317456347 10 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .composite 41, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 149,
   .composite 2, .composite 3, .composite 2]

private theorem checked1755543 : adjacentBlockCheck known1755543 1755543 rows1755543 = true := by decide +kernel
private theorem block1755543 (m : ℕ) (low : 1755543 ≤ m) (high : m < 1755671)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1755543 primes1755543 1755543 rows1755543 checked1755543 m low high prime

private def known1755671 : List ℕ := [3082471955137, 3082486001389, 3082507069679, 3082528138181, 3082577298527, 3082619436101, 3082654550981, 3082682642881, 3082724781307, 3082738819607]
private theorem primes1755671 : known1755671.Forall Nat.Prime :=
  ⟨p3082471955137, p3082486001389, p3082507069679, p3082528138181, p3082577298527, p3082619436101, p3082654550981, p3082682642881, p3082724781307, p3082738819607⟩

private def rows1755671 : List Row :=
  [.composite 167, .composite 2, .composite 163, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 223, .composite 2,
   .composite 3, .composite 2, .composite 101, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3082471955137 13 8, .composite 2, .composite 3, .composite 2,
   .witness 3082486001389 5 4, .composite 2, .composite 89, .composite 2, .composite 3,
   .composite 2, .witness 3082507069679 4 7, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .witness 3082528138181 8 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3082577298527 4 2, .composite 2, .composite 3, .composite 2,
   .composite 53, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 1019, .composite 2, .witness 3082619436101 7 4, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3082654550981 7 4, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3082682642881 2 7, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 61, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .witness 3082724781307 10 2, .composite 2,
   .composite 3, .composite 2, .witness 3082738819607 4 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 47, .composite 2,
   .composite 59, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 797, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2]

private theorem checked1755671 : adjacentBlockCheck known1755671 1755671 rows1755671 = true := by decide +kernel
private theorem block1755671 (m : ℕ) (low : 1755671 ≤ m) (high : m < 1755799)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1755671 primes1755671 1755671 rows1755671 checked1755671 m low high prime

private def known1755799 : List ℕ := [3082830128347, 3082907384033, 3082914407317, 3082928453867, 3082935477239, 3082970593877, 3083012734031, 3083104038941, 3083125109611, 3083160227353, 3083223439913]
private theorem primes1755799 : known1755799.Forall Nat.Prime :=
  ⟨p3082830128347, p3082907384033, p3082914407317, p3082928453867, p3082935477239, p3082970593877, p3083012734031, p3083104038941, p3083125109611, p3083160227353, p3083223439913⟩

private def rows1755799 : List Row :=
  [.witness 3082830128347 10 2, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 3082907384033 2 4, .composite 2, .witness 3082914407317 5 4,
   .composite 2, .composite 3, .composite 2, .witness 3082928453867 10 4, .composite 2,
   .witness 3082935477239 4 2, .composite 2, .composite 3, .composite 2, .composite 881,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3082970593877 8 5, .composite 2, .composite 103, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .witness 3083012734031 4 7, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 673, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 29,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 67, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3083104038941 8 7, .composite 2,
   .composite 3, .composite 2, .composite 89, .composite 2, .witness 3083125109611 10 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .witness 3083160227353 11 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 59, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 41, .composite 2,
   .composite 3, .composite 2, .witness 3083223439913 2 4, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 653, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 5, .composite 2]

private theorem checked1755799 : adjacentBlockCheck known1755799 1755799 rows1755799 = true := by decide +kernel
private theorem block1755799 (m : ℕ) (low : 1755799 ≤ m) (high : m < 1755927)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1755799 primes1755799 1755799 rows1755799 checked1755799 m low high prime

private def known1755927 : List ℕ := [3083314747517, 3083370937393, 3083392009669, 3083567607893, 3083609752253]
private theorem primes1755927 : known1755927.Forall Nat.Prime :=
  ⟨p3083314747517, p3083370937393, p3083392009669, p3083567607893, p3083609752253⟩

private def rows1755927 : List Row :=
  [.composite 3, .composite 2, .composite 7, .composite 2, .composite 397,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3083314747517 7 8, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .witness 3083370937393 14 8, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3083392009669 5 4, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 47, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 503, .composite 2, .composite 3, .composite 2,
   .composite 107, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .composite 37, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 41, .composite 2, .composite 43,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 563, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 67, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .witness 3083567607893 8 7, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 1153, .composite 2, .witness 3083609752253 8 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 83,
   .composite 2, .composite 643, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 449, .composite 2, .composite 3,
   .composite 2, .composite 71, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2]

private theorem checked1755927 : adjacentBlockCheck known1755927 1755927 rows1755927 = true := by decide +kernel
private theorem block1755927 (m : ℕ) (low : 1755927 ≤ m) (high : m < 1756055)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1755927 primes1755927 1755927 rows1755927 checked1755927 m low high prime

private def known1756055 : List ℕ := [3083757259967, 3083862621613, 3083918819857, 3083982040121, 3084031211837, 3084136581233, 3084157655303]
private theorem primes1756055 : known1756055.Forall Nat.Prime :=
  ⟨p3083757259967, p3083862621613, p3083918819857, p3083982040121, p3084031211837, p3084136581233, p3084157655303⟩

private def rows1756055 : List Row :=
  [.composite 5, .composite 2, .composite 31, .composite 2, .composite 3,
   .composite 2, .composite 47, .composite 2, .witness 3083757259967 4 2, .composite 2,
   .composite 3, .composite 2, .composite 1279, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 257, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 101, .composite 2, .composite 3,
   .composite 2, .composite 79, .composite 2, .witness 3083862621613 7 10, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 109,
   .composite 2, .composite 3, .composite 2, .composite 619, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3083918819857 2 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 233, .composite 2, .composite 173, .composite 2,
   .composite 3, .composite 2, .witness 3083982040121 2 4, .composite 2, .composite 61,
   .composite 2, .composite 3, .composite 2, .composite 113, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 3084031211837 8 5, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 1181, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 463,
   .composite 2, .composite 3, .composite 2, .composite 43, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 179,
   .composite 2, .witness 3084136581233 2 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3084157655303 4 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2]

private theorem checked1756055 : adjacentBlockCheck known1756055 1756055 rows1756055 = true := by decide +kernel
private theorem block1756055 (m : ℕ) (low : 1756055 ≤ m) (high : m < 1756183)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1756055 primes1756055 1756055 rows1756055 checked1756055 m low high prime

private def known1756183 : List ℕ := [3084192778967, 3084234927523, 3084263026681, 3084284101189, 3084340300429, 3084347325359, 3084445674913, 3084473775269, 3084494850341, 3084621303457]
private theorem primes1756183 : known1756183.Forall Nat.Prime :=
  ⟨p3084192778967, p3084234927523, p3084263026681, p3084284101189, p3084340300429, p3084347325359, p3084445674913, p3084473775269, p3084494850341, p3084621303457⟩

private def rows1756183 : List Row :=
  [.composite 11, .composite 2, .composite 3, .composite 2, .witness 3084192778967 4 2,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 709, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3084234927523 10 5, .composite 2, .composite 229, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3084263026681 2 7,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .witness 3084284101189 7 7, .composite 2, .composite 3, .composite 2, .composite 311,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3084340300429 5 4, .composite 2, .witness 3084347325359 4 2, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 1229, .composite 2,
   .composite 31, .composite 2, .composite 3, .composite 2, .composite 251,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3084445674913 2 7, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3084473775269 7 4,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .witness 3084494850341 8 7, .composite 2, .composite 3, .composite 2, .composite 661,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 127, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 101, .composite 2, .composite 521, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 1097,
   .composite 2, .composite 3, .composite 2, .composite 269, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 3084621303457 2 5, .composite 2]

private theorem checked1756183 : adjacentBlockCheck known1756183 1756183 rows1756183 = true := by decide +kernel
private theorem block1756183 (m : ℕ) (low : 1756183 ≤ m) (high : m < 1756311)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1756183 primes1756183 1756183 rows1756183 checked1756183 m low high prime

private def known1756311 : List ℕ := [3084656429741, 3084698581117, 3084705606877, 3084789911447, 3084803962313, 3084832064117, 3084916370441, 3084930420623, 3084972575273]
private theorem primes1756311 : known1756311.Forall Nat.Prime :=
  ⟨p3084656429741, p3084698581117, p3084705606877, p3084789911447, p3084803962313, p3084832064117, p3084916370441, p3084930420623, p3084972575273⟩

private def rows1756311 : List Row :=
  [.composite 3, .composite 2, .composite 13, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3084656429741 7 4, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 29, .composite 2, .composite 3, .composite 2,
   .witness 3084698581117 5 8, .composite 2, .witness 3084705606877 5 4, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 47, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 271, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3084789911447 4 2, .composite 2, .composite 3, .composite 2,
   .witness 3084803962313 2 4, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 31, .composite 2, .witness 3084832064117 8 5, .composite 2,
   .composite 3, .composite 2, .composite 61, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 467, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 3084916370441 2 4, .composite 2, .composite 3,
   .composite 2, .witness 3084930420623 16 2, .composite 2, .composite 41, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3084972575273 2 4, .composite 2,
   .composite 239, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 43, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 37, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked1756311 : adjacentBlockCheck known1756311 1756311 rows1756311 = true := by decide +kernel
private theorem block1756311 (m : ℕ) (low : 1756311 ≤ m) (high : m < 1756439)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1756311 primes1756311 1756311 rows1756311 checked1756311 m low high prime

private def known1756439 : List ℕ := [3085162270189, 3085190373817, 3085232529277, 3085288736993, 3085330893077, 3085358997353, 3085373049349, 3085436284501, 3085464389179]
private theorem primes1756439 : known1756439.Forall Nat.Prime :=
  ⟨p3085162270189, p3085190373817, p3085232529277, p3085288736993, p3085330893077, p3085358997353, p3085373049349, p3085436284501, p3085464389179⟩

private def rows1756439 : List Row :=
  [.composite 439, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 1093, .composite 2, .composite 73,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 103, .composite 2, .composite 3, .composite 2, .witness 3085162270189 7 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .witness 3085190373817 2 5, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 137, .composite 2,
   .composite 3, .composite 2, .composite 41, .composite 2, .witness 3085232529277 5 4,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3085288736993 2 4, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 43, .composite 2,
   .composite 3, .composite 2, .witness 3085330893077 8 5, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 3085358997353 2 4, .composite 2, .composite 3, .composite 2, .witness 3085373049349 7 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 83, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 127, .composite 2,
   .composite 3, .composite 2, .witness 3085436284501 7 7, .composite 2, .composite 139,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .witness 3085464389179 10 7, .composite 2, .composite 3, .composite 2, .composite 31,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 149, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2]

private theorem checked1756439 : adjacentBlockCheck known1756439 1756439 rows1756439 = true := by decide +kernel
private theorem block1756439 (m : ℕ) (low : 1756439 ≤ m) (high : m < 1756567)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1756439 primes1756439 1756439 rows1756439 checked1756439 m low high prime

private def known1756567 : List ℕ := [3085527624503, 3085611941273, 3085633020187, 3085689231767, 3085759496593, 3085780576297, 3085864895557, 3085949215781, 3085963269479]
private theorem primes1756567 : known1756567.Forall Nat.Prime :=
  ⟨p3085527624503, p3085611941273, p3085633020187, p3085689231767, p3085759496593, p3085780576297, p3085864895557, p3085949215781, p3085963269479⟩

private def rows1756567 : List Row :=
  [.witness 3085527624503 16 2, .composite 2, .composite 3, .composite 2, .composite 223,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 263, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 151, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 751, .composite 2, .witness 3085611941273 2 4,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3085633020187 10 7, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 739, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 487, .composite 2, .composite 3,
   .composite 2, .witness 3085689231767 4 2, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 107, .composite 2, .composite 983,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 877,
   .composite 2, .witness 3085759496593 11 4, .composite 2, .composite 3, .composite 2,
   .composite 1231, .composite 2, .witness 3085780576297 2 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 37, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .witness 3085864895557 5 4, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 1009, .composite 2, .composite 3,
   .composite 2, .composite 67, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 43, .composite 2, .composite 433,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3085949215781 8 7, .composite 2, .composite 3, .composite 2, .witness 3085963269479 4 2,
   .composite 2, .composite 101, .composite 2]

private theorem checked1756567 : adjacentBlockCheck known1756567 1756567 rows1756567 = true := by decide +kernel
private theorem block1756567 (m : ℕ) (low : 1756567 ≤ m) (high : m < 1756695)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1756567 primes1756567 1756567 rows1756567 checked1756567 m low high prime

private def known1756695 : List ℕ := [3085984349801, 3086026510657, 3086160021913, 3086300563273, 3086307590497, 3086321644837, 3086405971309, 3086412998749]
private theorem primes1756695 : known1756695.Forall Nat.Prime :=
  ⟨p3085984349801, p3086026510657, p3086160021913, p3086300563273, p3086307590497, p3086321644837, p3086405971309, p3086412998749⟩

private def rows1756695 : List Row :=
  [.composite 3, .composite 2, .witness 3085984349801 2 4, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3086026510657 2 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 37, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 31,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3086160021913 11 4, .composite 2, .composite 3,
   .composite 2, .composite 137, .composite 2, .composite 71, .composite 2,
   .composite 3, .composite 2, .composite 523, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 89, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 3086300563273 11 4, .composite 2, .witness 3086307590497 2 5,
   .composite 2, .composite 3, .composite 2, .witness 3086321644837 5 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 31, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 47, .composite 2,
   .composite 3, .composite 2, .witness 3086405971309 7 7, .composite 2, .witness 3086412998749 5 4,
   .composite 2, .composite 3, .composite 2]

private theorem checked1756695 : adjacentBlockCheck known1756695 1756695 rows1756695 = true := by decide +kernel
private theorem block1756695 (m : ℕ) (low : 1756695 ≤ m) (high : m < 1756823)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1756695 primes1756695 1756695 rows1756695 checked1756695 m low high prime

private def known1756823 : List ℕ := [3086427053107, 3086476244381, 3086616792601, 3086637875663, 3086708151239, 3086743284949, 3086764369483, 3086771400197, 3086792483321, 3086834649551, 3086848705247]
private theorem primes1756823 : known1756823.Forall Nat.Prime :=
  ⟨p3086427053107, p3086476244381, p3086616792601, p3086637875663, p3086708151239, p3086743284949, p3086764369483, p3086771400197, p3086792483321, p3086834649551, p3086848705247⟩

private def rows1756823 : List Row :=
  [.witness 3086427053107 10 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 367, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3086476244381 8 7,
   .composite 2, .composite 3, .composite 2, .composite 131, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 941,
   .composite 2, .composite 29, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 61, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 37, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .witness 3086616792601 11 8,
   .composite 2, .composite 193, .composite 2, .composite 3, .composite 2,
   .witness 3086637875663 4 5, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 239, .composite 2, .composite 41, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 53,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .witness 3086708151239 4 7, .composite 2, .composite 3, .composite 2, .composite 29,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 3086743284949 17 10, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3086764369483 10 10, .composite 2, .witness 3086771400197 8 5, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3086792483321 2 4,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 3086834649551 4 7, .composite 2, .composite 3, .composite 2,
   .witness 3086848705247 4 2, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2]

private theorem checked1756823 : adjacentBlockCheck known1756823 1756823 rows1756823 = true := by decide +kernel
private theorem block1756823 (m : ℕ) (low : 1756823 ≤ m) (high : m < 1756951)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1756823 primes1756823 1756823 rows1756823 checked1756823 m low high prime

private def known1756951 : List ℕ := [3086897899837, 3086940066949, 3087017373901, 3087045485833, 3087164962649, 3087249300797, 3087298498997]
private theorem primes1756951 : known1756951.Forall Nat.Prime :=
  ⟨p3086897899837, p3086940066949, p3087017373901, p3087045485833, p3087164962649, p3087249300797, p3087298498997⟩

private def rows1756951 : List Row :=
  [.composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3086897899837 5 4, .composite 2, .composite 3, .composite 2,
   .composite 59, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .witness 3086940066949 5 4, .composite 2,
   .composite 3, .composite 2, .composite 41, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 641, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .witness 3087017373901 7 7, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .witness 3087045485833 2 7, .composite 2,
   .composite 3, .composite 2, .composite 53, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 191, .composite 2,
   .composite 277, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 223, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .composite 83, .composite 2, .composite 773, .composite 2,
   .composite 3, .composite 2, .witness 3087164962649 2 8, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 107, .composite 2, .composite 3, .composite 2,
   .composite 1291, .composite 2, .composite 233, .composite 2, .composite 3,
   .composite 2, .witness 3087249300797 7 8, .composite 2, .composite 593, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .witness 3087298498997 8 5, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2]

private theorem checked1756951 : adjacentBlockCheck known1756951 1756951 rows1756951 = true := by decide +kernel
private theorem block1756951 (m : ℕ) (low : 1756951 ≤ m) (high : m < 1757079)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1756951 primes1756951 1756951 rows1756951 checked1756951 m low high prime

private def known1757079 : List ℕ := [3087340668719, 3087354725557, 3087361753867, 3087551522437, 3087586665347, 3087720209953, 3087755354381]
private theorem primes1757079 : known1757079.Forall Nat.Prime :=
  ⟨p3087340668719, p3087354725557, p3087361753867, p3087551522437, p3087586665347, p3087720209953, p3087755354381⟩

private def rows1757079 : List Row :=
  [.composite 3, .composite 2, .composite 29, .composite 2, .witness 3087340668719 4 7,
   .composite 2, .composite 3, .composite 2, .witness 3087354725557 5 4, .composite 2,
   .witness 3087361753867 10 2, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 139, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 31, .composite 2, .composite 389,
   .composite 2, .composite 3, .composite 2, .composite 229, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 563,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 1021, .composite 2, .witness 3087551522437 5 4,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 761, .composite 2, .composite 3, .composite 2, .witness 3087586665347 10 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 727, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 37, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 71, .composite 2, .composite 3, .composite 2, .composite 73,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 3087720209953 11 8, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .witness 3087755354381 7 4, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2]

private theorem checked1757079 : adjacentBlockCheck known1757079 1757079 rows1757079 = true := by decide +kernel
private theorem block1757079 (m : ℕ) (low : 1757079 ≤ m) (high : m < 1757207)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1757079 primes1757079 1757079 rows1757079 checked1757079 m low high prime

theorem group1753111 (m : ℕ) (low : 1753111 ≤ m) (high : m < 1757207)
    (prime : m.Prime) : AdjacentRepresented m := by
  by_cases h1755159 : m < 1755159
  ·
    by_cases h1754135 : m < 1754135
    ·
      by_cases h1753623 : m < 1753623
      ·
        by_cases h1753367 : m < 1753367
        ·
          by_cases h1753239 : m < 1753239
          ·
            exact block1753111 m low h1753239 prime
          ·
            exact block1753239 m (Nat.le_of_not_gt h1753239) h1753367 prime
        ·
          by_cases h1753495 : m < 1753495
          ·
            exact block1753367 m (Nat.le_of_not_gt h1753367) h1753495 prime
          ·
            exact block1753495 m (Nat.le_of_not_gt h1753495) h1753623 prime
      ·
        by_cases h1753879 : m < 1753879
        ·
          by_cases h1753751 : m < 1753751
          ·
            exact block1753623 m (Nat.le_of_not_gt h1753623) h1753751 prime
          ·
            exact block1753751 m (Nat.le_of_not_gt h1753751) h1753879 prime
        ·
          by_cases h1754007 : m < 1754007
          ·
            exact block1753879 m (Nat.le_of_not_gt h1753879) h1754007 prime
          ·
            exact block1754007 m (Nat.le_of_not_gt h1754007) h1754135 prime
    ·
      by_cases h1754647 : m < 1754647
      ·
        by_cases h1754391 : m < 1754391
        ·
          by_cases h1754263 : m < 1754263
          ·
            exact block1754135 m (Nat.le_of_not_gt h1754135) h1754263 prime
          ·
            exact block1754263 m (Nat.le_of_not_gt h1754263) h1754391 prime
        ·
          by_cases h1754519 : m < 1754519
          ·
            exact block1754391 m (Nat.le_of_not_gt h1754391) h1754519 prime
          ·
            exact block1754519 m (Nat.le_of_not_gt h1754519) h1754647 prime
      ·
        by_cases h1754903 : m < 1754903
        ·
          by_cases h1754775 : m < 1754775
          ·
            exact block1754647 m (Nat.le_of_not_gt h1754647) h1754775 prime
          ·
            exact block1754775 m (Nat.le_of_not_gt h1754775) h1754903 prime
        ·
          by_cases h1755031 : m < 1755031
          ·
            exact block1754903 m (Nat.le_of_not_gt h1754903) h1755031 prime
          ·
            exact block1755031 m (Nat.le_of_not_gt h1755031) h1755159 prime
  ·
    by_cases h1756183 : m < 1756183
    ·
      by_cases h1755671 : m < 1755671
      ·
        by_cases h1755415 : m < 1755415
        ·
          by_cases h1755287 : m < 1755287
          ·
            exact block1755159 m (Nat.le_of_not_gt h1755159) h1755287 prime
          ·
            exact block1755287 m (Nat.le_of_not_gt h1755287) h1755415 prime
        ·
          by_cases h1755543 : m < 1755543
          ·
            exact block1755415 m (Nat.le_of_not_gt h1755415) h1755543 prime
          ·
            exact block1755543 m (Nat.le_of_not_gt h1755543) h1755671 prime
      ·
        by_cases h1755927 : m < 1755927
        ·
          by_cases h1755799 : m < 1755799
          ·
            exact block1755671 m (Nat.le_of_not_gt h1755671) h1755799 prime
          ·
            exact block1755799 m (Nat.le_of_not_gt h1755799) h1755927 prime
        ·
          by_cases h1756055 : m < 1756055
          ·
            exact block1755927 m (Nat.le_of_not_gt h1755927) h1756055 prime
          ·
            exact block1756055 m (Nat.le_of_not_gt h1756055) h1756183 prime
    ·
      by_cases h1756695 : m < 1756695
      ·
        by_cases h1756439 : m < 1756439
        ·
          by_cases h1756311 : m < 1756311
          ·
            exact block1756183 m (Nat.le_of_not_gt h1756183) h1756311 prime
          ·
            exact block1756311 m (Nat.le_of_not_gt h1756311) h1756439 prime
        ·
          by_cases h1756567 : m < 1756567
          ·
            exact block1756439 m (Nat.le_of_not_gt h1756439) h1756567 prime
          ·
            exact block1756567 m (Nat.le_of_not_gt h1756567) h1756695 prime
      ·
        by_cases h1756951 : m < 1756951
        ·
          by_cases h1756823 : m < 1756823
          ·
            exact block1756695 m (Nat.le_of_not_gt h1756695) h1756823 prime
          ·
            exact block1756823 m (Nat.le_of_not_gt h1756823) h1756951 prime
        ·
          by_cases h1757079 : m < 1757079
          ·
            exact block1756951 m (Nat.le_of_not_gt h1756951) h1757079 prime
          ·
            exact block1757079 m (Nat.le_of_not_gt h1757079) high prime


end AdjacentData
end SunA154258.SquareCertificate
