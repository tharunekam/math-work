import AdjacentCertificate
import SquareAdjacentStripPrimesD02S122
import SquareAdjacentStripPrimesD03S178
import SquareAdjacentStripPrimesD04S109
import SquareAdjacentStripPrimesD05S038
import SquareAdjacentStripPrimesD06S009
import SquareAdjacentStripPrimesD07S002

namespace SunA154258.SquareCertificate
namespace AdjacentData

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private def known1372183 : List ℕ := [1882886185393, 1882897162891, 1882952050033, 1882963028477, 1883050850809, 1883078295997, 1883127697433, 1883215523807, 1883226502237]
private theorem primes1372183 : known1372183.Forall Nat.Prime :=
  ⟨p1882886185393, p1882897162891, p1882952050033, p1882963028477, p1883050850809, p1883078295997, p1883127697433, p1883215523807, p1883226502237⟩

private def rows1372183 : List Row :=
  [.witness 1882886185393 11 4, .composite 2, .composite 3, .composite 2, .witness 1882897162891 10 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 29, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 109, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 1882952050033 14 8,
   .composite 2, .composite 3, .composite 2, .witness 1882963028477 8 5, .composite 2,
   .composite 367, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 37, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 41, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .witness 1883050850809 13 4, .composite 2, .composite 3, .composite 2, .composite 673,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .witness 1883078295997 5 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .witness 1883127697433 2 4, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 31,
   .composite 2, .composite 677, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 383, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 163,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 1883215523807 4 2, .composite 2, .composite 3, .composite 2, .witness 1883226502237 5 4,
   .composite 2, .composite 29, .composite 2]

private theorem checked1372183 : adjacentBlockCheck known1372183 1372183 rows1372183 = true := by decide +kernel
private theorem block1372183 (m : ℕ) (low : 1372183 ≤ m) (high : m < 1372311)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1372183 primes1372183 1372183 rows1372183 checked1372183 m low high prime

private def known1372311 : List ℕ := [1883292373549, 1883380203743, 1883396672153, 1883407650959, 1883424119113, 1883457056209, 1883489994401, 1883511952919, 1883528421869, 1883539401197]
private theorem primes1372311 : known1372311.Forall Nat.Prime :=
  ⟨p1883292373549, p1883380203743, p1883396672153, p1883407650959, p1883424119113, p1883457056209, p1883489994401, p1883511952919, p1883528421869, p1883539401197⟩

private def rows1372311 : List Row :=
  [.composite 3, .composite 2, .composite 19, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 743, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .witness 1883292373549 5 4, .composite 2, .composite 1063, .composite 2, .composite 3,
   .composite 2, .composite 157, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 67, .composite 2, .witness 1883380203743 4 5, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .witness 1883396672153 2 4, .composite 2,
   .composite 3, .composite 2, .witness 1883407650959 4 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 1883424119113 11 8, .composite 2,
   .composite 641, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .witness 1883457056209 13 8, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 1883489994401 2 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 173, .composite 2,
   .witness 1883511952919 4 2, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1883528421869 7 4, .composite 2, .composite 3, .composite 2,
   .witness 1883539401197 8 5, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 397, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked1372311 : adjacentBlockCheck known1372311 1372311 rows1372311 = true := by decide +kernel
private theorem block1372311 (m : ℕ) (low : 1372311 ≤ m) (high : m < 1372439)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1372311 primes1372311 1372311 rows1372311 checked1372311 m low high prime

private def known1372439 : List ℕ := [1883621747323, 1883676645833, 1883736913633, 1883841345917, 1883857816343, 1883874286771, 1883890757179, 1883918208457]
private theorem primes1372439 : known1372439.Forall Nat.Prime :=
  ⟨p1883621747323, p1883676645833, p1883736913633, p1883841345917, p1883857816343, p1883874286771, p1883890757179, p1883918208457⟩

private def rows1372439 : List Row :=
  [.composite 61, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 47, .composite 2,
   .composite 3, .composite 2, .witness 1883621747323 10 5, .composite 2, .composite 97,
   .composite 2, .composite 3, .composite 2, .composite 359, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 31,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 1883676645833 2 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 853, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 131, .composite 2,
   .composite 101, .composite 2, .composite 3, .composite 2, .witness 1883736913633 26 5,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 197, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 613, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 467,
   .composite 2, .composite 3, .composite 2, .composite 43, .composite 2,
   .composite 1039, .composite 2, .composite 3, .composite 2, .composite 181,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .witness 1883841345917 8 5, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 1883857816343 4 5, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .witness 1883874286771 10 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .witness 1883890757179 10 7, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 1883918208457 2 5, .composite 2, .composite 61, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2]

private theorem checked1372439 : adjacentBlockCheck known1372439 1372439 rows1372439 = true := by decide +kernel
private theorem block1372439 (m : ℕ) (low : 1372439 ≤ m) (high : m < 1372567)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1372439 primes1372439 1372439 rows1372439 checked1372439 m low high prime

private def known1372567 : List ℕ := [1883984091881, 1884049976371, 1884088409597, 1884104881103, 1884121352669, 1884198220913, 1884214692709, 1884231164489]
private theorem primes1372567 : known1372567.Forall Nat.Prime :=
  ⟨p1883984091881, p1884049976371, p1884088409597, p1884104881103, p1884121352669, p1884198220913, p1884214692709, p1884231164489⟩

private def rows1372567 : List Row :=
  [.composite 7, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 167, .composite 2, .composite 3, .composite 2,
   .composite 239, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .witness 1883984091881 2 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 37, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 337,
   .composite 2, .composite 43, .composite 2, .composite 3, .composite 2,
   .witness 1884049976371 10 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 73, .composite 2, .witness 1884088409597 8 5,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 1884104881103 4 5, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .witness 1884121352669 7 4, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 41, .composite 2, .composite 3,
   .composite 2, .composite 71, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 31, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .witness 1884198220913 2 4,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .witness 1884214692709 7 7, .composite 2, .composite 227, .composite 2, .composite 3,
   .composite 2, .witness 1884231164489 2 8, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 103,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 503, .composite 2, .composite 3, .composite 2, .composite 101,
   .composite 2, .composite 7, .composite 2]

private theorem checked1372567 : adjacentBlockCheck known1372567 1372567 rows1372567 = true := by decide +kernel
private theorem block1372567 (m : ℕ) (low : 1372567 ≤ m) (high : m < 1372695)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1372567 primes1372567 1372567 rows1372567 checked1372567 m low high prime

private def known1372695 : List ℕ := [1884379416509, 1884412362113, 1884434326007, 1884461781029, 1884467271913, 1884500218201, 1884577094399]
private theorem primes1372695 : known1372695.Forall Nat.Prime :=
  ⟨p1884379416509, p1884412362113, p1884434326007, p1884461781029, p1884467271913, p1884500218201, p1884577094399⟩

private def rows1372695 : List Row :=
  [.composite 3, .composite 2, .composite 659, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 107, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 31, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 191, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .witness 1884379416509 7 4, .composite 2, .composite 47,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 1884412362113 2 4,
   .composite 2, .composite 151, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 1884434326007 4 2, .composite 2, .composite 3,
   .composite 2, .composite 179, .composite 2, .composite 53, .composite 2,
   .composite 3, .composite 2, .witness 1884461781029 7 4, .composite 2, .witness 1884467271913 2 7,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .witness 1884500218201 13 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 389, .composite 2, .composite 79, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 1117, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 1884577094399 4 2,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 353, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2]

private theorem checked1372695 : adjacentBlockCheck known1372695 1372695 rows1372695 = true := by decide +kernel
private theorem block1372695 (m : ℕ) (low : 1372695 ≤ m) (high : m < 1372823)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1372695 primes1372695 1372695 rows1372695 checked1372695 m low high prime

private def known1372823 : List ℕ := [1884659462747, 1884697902629, 1884714370013, 1884763799521, 1884796748633, 1884890105473, 1884945022427]
private theorem primes1372823 : known1372823.Forall Nat.Prime :=
  ⟨p1884659462747, p1884697902629, p1884714370013, p1884763799521, p1884796748633, p1884890105473, p1884945022427⟩

private def rows1372823 : List Row :=
  [.composite 47, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 1884659462747 10 8, .composite 2, .composite 29, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 113,
   .composite 2, .composite 3, .composite 2, .composite 97, .composite 2,
   .witness 1884697902629 7 4, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 1884714370013 20 5, .composite 2, .composite 3, .composite 2,
   .composite 487, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 53, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 1884763799521 2 7,
   .composite 2, .composite 3, .composite 2, .composite 59, .composite 2,
   .composite 809, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .witness 1884796748633 2 4, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 31,
   .composite 2, .composite 3, .composite 2, .composite 199, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 167,
   .composite 2, .composite 733, .composite 2, .composite 3, .composite 2,
   .witness 1884890105473 11 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 941, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 61,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 1884945022427 10 4, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 163, .composite 2]

private theorem checked1372823 : adjacentBlockCheck known1372823 1372823 rows1372823 = true := by decide +kernel
private theorem block1372823 (m : ℕ) (low : 1372823 ≤ m) (high : m < 1372951)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1372823 primes1372823 1372823 rows1372823 checked1372823 m low high prime

private def known1372951 : List ℕ := [1884994448357, 1885010923841, 1885021907459, 1885027399349, 1885071334439, 1885076826337, 1885104286073, 1885126253993, 1885203142717, 1885241587513, 1885269048581, 1885291017473]
private theorem primes1372951 : known1372951.Forall Nat.Prime :=
  ⟨p1884994448357, p1885010923841, p1885021907459, p1885027399349, p1885071334439, p1885076826337, p1885104286073, p1885126253993, p1885203142717, p1885241587513, p1885269048581, p1885291017473⟩

private def rows1372951 : List Row :=
  [.witness 1884994448357 8 5, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1885010923841 2 4, .composite 2, .composite 3, .composite 2,
   .witness 1885021907459 10 4, .composite 2, .witness 1885027399349 7 4, .composite 2, .composite 3,
   .composite 2, .composite 41, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 1885071334439 4 2, .composite 2,
   .witness 1885076826337 2 5, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 1885104286073 2 4, .composite 2, .composite 587, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .witness 1885126253993 2 4, .composite 2,
   .composite 3, .composite 2, .composite 89, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 47, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 691, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 811, .composite 2, .composite 3,
   .composite 2, .witness 1885203142717 5 4, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 37, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .witness 1885241587513 2 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .witness 1885269048581 7 4, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 1885291017473 2 4, .composite 2,
   .composite 3, .composite 2, .composite 29, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 71, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 23, .composite 2]

private theorem checked1372951 : adjacentBlockCheck known1372951 1372951 rows1372951 = true := by decide +kernel
private theorem block1372951 (m : ℕ) (low : 1372951 ≤ m) (high : m < 1373079)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1372951 primes1372951 1372951 rows1372951 checked1372951 m low high prime

private def known1373079 : List ℕ := [1885351432537, 1885367909401, 1885483250419, 1885505220707, 1885532683439, 1885549160881, 1885565631349, 1885571131753, 1885587609881, 1885604087921, 1885648029697, 1885653522301, 1885680985961]
private theorem primes1373079 : known1373079.Forall Nat.Prime :=
  ⟨p1885351432537, p1885367909401, p1885483250419, p1885505220707, p1885532683439, p1885549160881, p1885565631349, p1885571131753, p1885587609881, p1885604087921, p1885648029697, p1885653522301, p1885680985961⟩

private def rows1373079 : List Row :=
  [.composite 3, .composite 2, .witness 1885351432537 2 5, .composite 2, .composite 31,
   .composite 2, .composite 3, .composite 2, .witness 1885367909401 2 7, .composite 2,
   .composite 277, .composite 2, .composite 3, .composite 2, .composite 103,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 173, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 379, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 1885483250419 10 7, .composite 2, .composite 41, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 1885505220707 10 4, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 1151,
   .composite 2, .composite 3, .composite 2, .witness 1885532683439 4 7, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .witness 1885549160881 11 8,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 1885565631349 7 11, .composite 2, .witness 1885571131753 2 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 1885587609881 2 4, .composite 2,
   .composite 3, .composite 2, .composite 61, .composite 2, .witness 1885604087921 2 4,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 1885648029697 2 5, .composite 2, .witness 1885653522301 7 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 1885680985961 2 8, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2]

private theorem checked1373079 : adjacentBlockCheck known1373079 1373079 rows1373079 = true := by decide +kernel
private theorem block1373079 (m : ℕ) (low : 1373079 ≤ m) (high : m < 1373207)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1373079 primes1373079 1373079 rows1373079 checked1373079 m low high prime

private def known1373207 : List ℕ := [1885730421517, 1885752393089, 1885768872277, 1886010569033]
private theorem primes1373207 : known1373207.Forall Nat.Prime :=
  ⟨p1885730421517, p1885752393089, p1885768872277, p1886010569033⟩

private def rows1373207 : List Row :=
  [.composite 11, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 41, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 1885730421517 5 8, .composite 2, .composite 251,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 1885752393089 2 8, .composite 2, .composite 3, .composite 2, .composite 797,
   .composite 2, .witness 1885768872277 5 4, .composite 2, .composite 3, .composite 2,
   .composite 29, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 1009, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 79, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 31, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 157, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 197, .composite 2, .composite 3, .composite 2, .composite 43,
   .composite 2, .composite 47, .composite 2, .composite 3, .composite 2,
   .composite 101, .composite 2, .composite 67, .composite 2, .composite 3,
   .composite 2, .composite 727, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .witness 1886010569033 2 4,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 491, .composite 2, .composite 37, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2]

private theorem checked1373207 : adjacentBlockCheck known1373207 1373207 rows1373207 = true := by decide +kernel
private theorem block1373207 (m : ℕ) (low : 1373207 ≤ m) (high : m < 1373335)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1373207 primes1373207 1373207 rows1373207 checked1373207 m low high prime

private def known1373335 : List ℕ := [1886065502219, 1886081982347, 1886109449437, 1886125929691, 1886142410149, 1886147903621, 1886175371153, 1886274255721, 1886279749553, 1886312711741, 1886340180311]
private theorem primes1373335 : known1373335.Forall Nat.Prime :=
  ⟨p1886065502219, p1886081982347, p1886109449437, p1886125929691, p1886142410149, p1886147903621, p1886175371153, p1886274255721, p1886279749553, p1886312711741, p1886340180311⟩

private def rows1373335 : List Row :=
  [.composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .witness 1886065502219 10 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 1886081982347 10 4, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .witness 1886109449437 5 4, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .witness 1886125929691 10 5, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 1886142410149 5 4,
   .composite 2, .witness 1886147903621 7 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .witness 1886175371153 2 4, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 47, .composite 2, .composite 53,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 83, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .witness 1886274255721 2 7, .composite 2, .witness 1886279749553 2 4,
   .composite 2, .composite 3, .composite 2, .composite 97, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 1123,
   .composite 2, .witness 1886312711741 7 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .witness 1886340180311 4 7, .composite 2, .composite 839, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 41,
   .composite 2, .composite 59, .composite 2]

private theorem checked1373335 : adjacentBlockCheck known1373335 1373335 rows1373335 = true := by decide +kernel
private theorem block1373335 (m : ℕ) (low : 1373335 ≤ m) (high : m < 1373463)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1373335 primes1373335 1373335 rows1373335 checked1373335 m low high prime

private def known1373463 : List ℕ := [1886428081717, 1886455551193, 1886494009007, 1886504996813, 1886559937421, 1886587407917, 1886609330231, 1886620372841, 1886658832081, 1886675314957]
private theorem primes1373463 : known1373463.Forall Nat.Prime :=
  ⟨p1886428081717, p1886455551193, p1886494009007, p1886504996813, p1886559937421, p1886587407917, p1886609330231, p1886620372841, p1886658832081, p1886675314957⟩

private def rows1373463 : List Row :=
  [.composite 3, .composite 2, .composite 5, .composite 2, .composite 179,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .witness 1886428081717 5 4, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 881, .composite 2, .composite 3, .composite 2,
   .witness 1886455551193 11 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 1886494009007 4 2,
   .composite 2, .composite 3, .composite 2, .witness 1886504996813 8 7, .composite 2,
   .composite 1163, .composite 2, .composite 3, .composite 2, .composite 599,
   .composite 2, .composite 109, .composite 2, .composite 3, .composite 2,
   .composite 683, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 1886559937421 7 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 29,
   .composite 2, .composite 3, .composite 2, .witness 1886587407917 8 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .witness 1886609330231 4 13, .composite 2, .composite 3, .composite 2,
   .witness 1886620372841 2 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 37, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 1886658832081 2 7,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 1886675314957 5 4, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 1091, .composite 2, .composite 3, .composite 2,
   .composite 79, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 31, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 823,
   .composite 2, .composite 3, .composite 2]

private theorem checked1373463 : adjacentBlockCheck known1373463 1373463 rows1373463 = true := by decide +kernel
private theorem block1373463 (m : ℕ) (low : 1373463 ≤ m) (high : m < 1373591)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1373463 primes1373463 1373463 rows1373463 checked1373463 m low high prime

private def known1373591 : List ℕ := [1886752235279, 1886807179267, 1886851135109, 1886884102319, 1886988499801, 1887004984463, 1887021468667, 1887098396063]
private theorem primes1373591 : known1373591.Forall Nat.Prime :=
  ⟨p1886752235279, p1886807179267, p1886851135109, p1886884102319, p1886988499801, p1887004984463, p1887021468667, p1887098396063⟩

private def rows1373591 : List Row :=
  [.witness 1886752235279 4 2, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 431, .composite 2, .composite 541, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 181, .composite 2,
   .witness 1886807179267 10 2, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 773, .composite 2, .composite 41, .composite 2, .composite 3,
   .composite 2, .witness 1886851135109 7 4, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .composite 677, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 1886884102319 4 2, .composite 2,
   .composite 31, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 829, .composite 2, .composite 3,
   .composite 2, .composite 1051, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 641, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1886988499801 11 8, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .witness 1887004984463 4 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 1887021468667 10 2, .composite 2,
   .composite 3, .composite 2, .composite 503, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 37, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 53, .composite 2, .composite 3, .composite 2,
   .composite 103, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .witness 1887098396063 4 5, .composite 2]

private theorem checked1373591 : adjacentBlockCheck known1373591 1373591 rows1373591 = true := by decide +kernel
private theorem block1373591 (m : ℕ) (low : 1373591 ≤ m) (high : m < 1373719)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1373591 primes1373591 1373591 rows1373591 checked1373591 m low high prime

private def known1373719 : List ℕ := [1887219285109, 1887263245717, 1887296216501, 1887334682789, 1887378644737, 1887433597897, 1887444588479]
private theorem primes1373719 : known1373719.Forall Nat.Prime :=
  ⟨p1887219285109, p1887263245717, p1887296216501, p1887334682789, p1887378644737, p1887433597897, p1887444588479⟩

private def rows1373719 : List Row :=
  [.composite 17, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 79, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 139, .composite 2,
   .composite 3, .composite 2, .composite 113, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 499, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 29, .composite 2, .witness 1887219285109 5 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 37,
   .composite 2, .composite 3, .composite 2, .witness 1887263245717 5 4, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 269,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 1887296216501 7 4, .composite 2, .composite 509, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 131, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .witness 1887334682789 7 4,
   .composite 2, .composite 3, .composite 2, .composite 43, .composite 2,
   .composite 281, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 1887378644737 2 5, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 409, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 577, .composite 2,
   .witness 1887433597897 2 5, .composite 2, .composite 3, .composite 2, .witness 1887444588479 4 7,
   .composite 2, .composite 5, .composite 2]

private theorem checked1373719 : adjacentBlockCheck known1373719 1373719 rows1373719 = true := by decide +kernel
private theorem block1373719 (m : ℕ) (low : 1373719 ≤ m) (high : m < 1373847)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1373719 primes1373719 1373719 rows1373719 checked1373719 m low high prime

private def known1373847 : List ℕ := [1887461074789, 1887466570013, 1887494047301, 1887527020109, 1887549002153, 1887565488707, 1887576475261, 1887763333513]
private theorem primes1373847 : known1373847.Forall Nat.Prime :=
  ⟨p1887461074789, p1887466570013, p1887494047301, p1887527020109, p1887549002153, p1887565488707, p1887576475261, p1887763333513⟩

private def rows1373847 : List Row :=
  [.composite 3, .composite 2, .witness 1887461074789 5 4, .composite 2, .witness 1887466570013 8 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 47, .composite 2, .composite 3, .composite 2, .witness 1887494047301 7 4,
   .composite 2, .composite 191, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 1887527020109 7 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .witness 1887549002153 2 4,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 1887565488707 10 4, .composite 2, .composite 3, .composite 2, .witness 1887576475261 17 10,
   .composite 2, .composite 43, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 83, .composite 2, .composite 3,
   .composite 2, .composite 61, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 103, .composite 2, .composite 3, .composite 2, .composite 37,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 163, .composite 2, .composite 149, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 241,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .witness 1887763333513 2 7, .composite 2, .composite 3,
   .composite 2, .composite 887, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 67, .composite 2, .composite 181,
   .composite 2, .composite 3, .composite 2]

private theorem checked1373847 : adjacentBlockCheck known1373847 1373847 rows1373847 = true := by decide +kernel
private theorem block1373847 (m : ℕ) (low : 1373847 ≤ m) (high : m < 1373975)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1373847 primes1373847 1373847 rows1373847 checked1373847 m low high prime

private def known1373975 : List ℕ := [1887845772119, 1887895235987, 1887928212349, 1887955692797, 1887988669657, 1888021646789, 1888060118869, 1888076609149, 1888087601921, 1888104090863, 1888153558199]
private theorem primes1373975 : known1373975.Forall Nat.Prime :=
  ⟨p1887845772119, p1887895235987, p1887928212349, p1887955692797, p1887988669657, p1888021646789, p1888060118869, p1888076609149, p1888087601921, p1888104090863, p1888153558199⟩

private def rows1373975 : List Row :=
  [.composite 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 107, .composite 2, .witness 1887845772119 4 2,
   .composite 2, .composite 3, .composite 2, .composite 1129, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 233, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 1887895235987 10 4, .composite 2, .composite 3,
   .composite 2, .composite 239, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .composite 397, .composite 2, .witness 1887928212349 5 4,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 1887955692797 8 5,
   .composite 2, .composite 227, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 1887988669657 2 5, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 79, .composite 2, .composite 29,
   .composite 2, .composite 3, .composite 2, .witness 1888021646789 7 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 1888060118869 17 5, .composite 2, .composite 3,
   .composite 2, .composite 89, .composite 2, .witness 1888076609149 7 7, .composite 2,
   .composite 3, .composite 2, .witness 1888087601921 2 4, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 1888104090863 4 5, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 643, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 947, .composite 2, .composite 3,
   .composite 2, .witness 1888153558199 4 2, .composite 2]

private theorem checked1373975 : adjacentBlockCheck known1373975 1373975 rows1373975 = true := by decide +kernel
private theorem block1373975 (m : ℕ) (low : 1373975 ≤ m) (high : m < 1374103)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1373975 primes1373975 1373975 rows1373975 checked1373975 m low high prime

private def known1374103 : List ℕ := [1888241501681, 1888307460587, 1888351433851, 1888389910943, 1888450375661, 1888455872509]
private theorem primes1374103 : known1374103.Forall Nat.Prime :=
  ⟨p1888241501681, p1888307460587, p1888351433851, p1888389910943, p1888450375661, p1888455872509⟩

private def rows1374103 : List Row :=
  [.composite 67, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 557, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .witness 1888241501681 2 4, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 37, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 43, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 1888307460587 10 4,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 587,
   .composite 2, .composite 59, .composite 2, .composite 3, .composite 2,
   .witness 1888351433851 10 5, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 257, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 1888389910943 4 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 113, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 31, .composite 2, .composite 3, .composite 2,
   .composite 769, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 1888450375661 7 4, .composite 2, .witness 1888455872509 5 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 157, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 17, .composite 2]

private theorem checked1374103 : adjacentBlockCheck known1374103 1374103 rows1374103 = true := by decide +kernel
private theorem block1374103 (m : ℕ) (low : 1374103 ≤ m) (high : m < 1374231)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1374103 primes1374103 1374103 rows1374103 checked1374103 m low high prime

private def known1374231 : List ℕ := [1888532829067, 1888582301377, 1888620781429, 1888637272633, 1888697740247, 1888703238589, 1888730724659, 1888736221943, 1888813184101]
private theorem primes1374231 : known1374231.Forall Nat.Prime :=
  ⟨p1888532829067, p1888582301377, p1888620781429, p1888637272633, p1888697740247, p1888703238589, p1888730724659, p1888736221943, p1888813184101⟩

private def rows1374231 : List Row :=
  [.composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 1888532829067 10 2, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 163, .composite 2, .composite 3,
   .composite 2, .witness 1888582301377 13 8, .composite 2, .composite 877, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .witness 1888620781429 5 4, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1888637272633 11 4, .composite 2, .composite 3, .composite 2,
   .composite 29, .composite 2, .composite 563, .composite 2, .composite 3,
   .composite 2, .composite 59, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 139, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 1888697740247 16 7, .composite 2,
   .witness 1888703238589 5 4, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .witness 1888730724659 10 4, .composite 2, .witness 1888736221943 4 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .composite 31, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 389, .composite 2, .composite 3, .composite 2,
   .witness 1888813184101 7 7, .composite 2, .composite 53, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 223, .composite 2,
   .composite 3, .composite 2, .composite 193, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked1374231 : adjacentBlockCheck known1374231 1374231 rows1374231 = true := by decide +kernel
private theorem block1374231 (m : ℕ) (low : 1374231 ≤ m) (high : m < 1374359)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1374231 primes1374231 1374231 rows1374231 checked1374231 m low high prime

private def known1374359 : List ℕ := [1888884650663, 1888912138103, 1888917635471, 1888994601623, 1889011094567, 1889060573749, 1889077066967, 1889176027709, 1889198019307]
private theorem primes1374359 : known1374359.Forall Nat.Prime :=
  ⟨p1888884650663, p1888912138103, p1888917635471, p1888994601623, p1889011094567, p1889060573749, p1889077066967, p1889176027709, p1889198019307⟩

private def rows1374359 : List Row :=
  [.composite 7, .composite 2, .composite 41, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 1888884650663 4 5, .composite 2,
   .composite 3, .composite 2, .composite 67, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 1888912138103 4 5, .composite 2,
   .witness 1888917635471 4 7, .composite 2, .composite 3, .composite 2, .composite 313,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 449, .composite 2, .composite 61, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 29, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .witness 1888994601623 4 5, .composite 2,
   .composite 43, .composite 2, .composite 3, .composite 2, .witness 1889011094567 4 2,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 113, .composite 2, .composite 47, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 89, .composite 2,
   .composite 3, .composite 2, .witness 1889060573749 5 4, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .witness 1889077066967 4 2, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 53, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 293,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 197, .composite 2, .composite 3, .composite 2, .witness 1889176027709 7 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .witness 1889198019307 10 2, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2]

private theorem checked1374359 : adjacentBlockCheck known1374359 1374359 rows1374359 = true := by decide +kernel
private theorem block1374359 (m : ℕ) (low : 1374359 ≤ m) (high : m < 1374487)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1374359 primes1374359 1374359 rows1374359 checked1374359 m low high prime

private def known1374487 : List ℕ := [1889242003001, 1889280489119, 1889340968087, 1889357462353, 1889379454223, 1889390451589, 1889406946187, 1889412444457, 1889494918393, 1889527909189, 1889560899547]
private theorem primes1374487 : known1374487.Forall Nat.Prime :=
  ⟨p1889242003001, p1889280489119, p1889340968087, p1889357462353, p1889379454223, p1889390451589, p1889406946187, p1889412444457, p1889494918393, p1889527909189, p1889560899547⟩

private def rows1374487 : List Row :=
  [.composite 601, .composite 2, .composite 3, .composite 2, .composite 809,
   .composite 2, .composite 199, .composite 2, .composite 3, .composite 2,
   .witness 1889242003001 2 4, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 31, .composite 2, .witness 1889280489119 4 2,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 79,
   .composite 2, .composite 59, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .witness 1889340968087 4 2, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 1889357462353 2 7, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 1889379454223 16 2, .composite 2, .composite 3, .composite 2, .witness 1889390451589 5 4,
   .composite 2, .composite 151, .composite 2, .composite 3, .composite 2,
   .witness 1889406946187 10 4, .composite 2, .witness 1889412444457 2 5, .composite 2, .composite 3,
   .composite 2, .composite 83, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 167, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 37, .composite 2, .witness 1889494918393 11 8, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 109, .composite 2, .witness 1889527909189 5 4,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 1889560899547 10 7, .composite 2]

private theorem checked1374487 : adjacentBlockCheck known1374487 1374487 rows1374487 = true := by decide +kernel
private theorem block1374487 (m : ℕ) (low : 1374487 ≤ m) (high : m < 1374615)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1374487 primes1374487 1374487 rows1374487 checked1374487 m low high prime

private def known1374615 : List ℕ := [1889571896669, 1889577394981, 1889725856867, 1889736854149, 1889753350393, 1889775345473, 1889791841369, 1889835832361, 1889852328937, 1889857827829, 1889885321977]
private theorem primes1374615 : known1374615.Forall Nat.Prime :=
  ⟨p1889571896669, p1889577394981, p1889725856867, p1889736854149, p1889753350393, p1889775345473, p1889791841369, p1889835832361, p1889852328937, p1889857827829, p1889885321977⟩

private def rows1374615 : List Row :=
  [.composite 3, .composite 2, .witness 1889571896669 7 4, .composite 2, .witness 1889577394981 7 7,
   .composite 2, .composite 3, .composite 2, .composite 337, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 29,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .composite 331, .composite 2,
   .composite 3, .composite 2, .composite 463, .composite 2, .composite 409,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 37, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .witness 1889725856867 10 4, .composite 2,
   .composite 3, .composite 2, .witness 1889736854149 7 7, .composite 2, .composite 79,
   .composite 2, .composite 3, .composite 2, .witness 1889753350393 11 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 41,
   .composite 2, .witness 1889775345473 2 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 1889791841369 2 8, .composite 2, .composite 3,
   .composite 2, .composite 263, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 1889835832361 2 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 1889852328937 2 5,
   .composite 2, .witness 1889857827829 5 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 251, .composite 2, .composite 3,
   .composite 2, .witness 1889885321977 14 4, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2]

private theorem checked1374615 : adjacentBlockCheck known1374615 1374615 rows1374615 = true := by decide +kernel
private theorem block1374615 (m : ℕ) (low : 1374615 ≤ m) (high : m < 1374743)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1374615 primes1374615 1374615 rows1374615 checked1374615 m low high prime

private def known1374743 : List ℕ := [1889918315827, 1889934812923, 1889967807067, 1890039295367, 1890149279917, 1890165777869, 1890204273313, 1890215272157, 1890264767107]
private theorem primes1374743 : known1374743.Forall Nat.Prime :=
  ⟨p1889918315827, p1889934812923, p1889967807067, p1890039295367, p1890149279917, p1890165777869, p1890204273313, p1890215272157, p1890264767107⟩

private def rows1374743 : List Row :=
  [.witness 1889918315827 10 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 1889934812923 10 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 31,
   .composite 2, .composite 3, .composite 2, .witness 1889967807067 10 2, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 53,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 97, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 1890039295367 4 2,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 47,
   .composite 2, .composite 619, .composite 2, .composite 3, .composite 2,
   .composite 29, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 37, .composite 2, .composite 397, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 109,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 149, .composite 2, .composite 3, .composite 2, .witness 1890149279917 5 4,
   .composite 2, .composite 317, .composite 2, .composite 3, .composite 2,
   .witness 1890165777869 7 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 43, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 1890204273313 11 4,
   .composite 2, .composite 3, .composite 2, .witness 1890215272157 8 5, .composite 2,
   .composite 41, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 1890264767107 10 2, .composite 2]

private theorem checked1374743 : adjacentBlockCheck known1374743 1374743 rows1374743 = true := by decide +kernel
private theorem block1374743 (m : ℕ) (low : 1374743 ≤ m) (high : m < 1374871)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1374743 primes1374743 1374743 rows1374743 checked1374743 m low high prime

private def known1374871 : List ℕ := [1890314262691, 1890429755017, 1890451749349, 1890462753479, 1890495752207, 1890578250101]
private theorem primes1374871 : known1374871.Forall Nat.Prime :=
  ⟨p1890314262691, p1890429755017, p1890451749349, p1890462753479, p1890495752207, p1890578250101⟩

private def rows1374871 : List Row :=
  [.composite 23, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 31, .composite 2, .composite 37, .composite 2, .composite 3,
   .composite 2, .witness 1890314262691 10 5, .composite 2, .composite 787, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 179, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 67, .composite 2, .composite 3, .composite 2,
   .composite 167, .composite 2, .composite 101, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 1890429755017 2 5, .composite 2,
   .composite 311, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1890451749349 17 10, .composite 2, .composite 3, .composite 2,
   .witness 1890462753479 4 2, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 631, .composite 2,
   .composite 3, .composite 2, .witness 1890495752207 4 2, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 613, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 53, .composite 2,
   .composite 3, .composite 2, .witness 1890578250101 8 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 577, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 13, .composite 2]

private theorem checked1374871 : adjacentBlockCheck known1374871 1374871 rows1374871 = true := by decide +kernel
private theorem block1374871 (m : ℕ) (low : 1374871 ≤ m) (high : m < 1374999)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1374871 primes1374871 1374871 rows1374871 checked1374871 m low high prime

private def known1374999 : List ℕ := [1890644249987, 1890660749353, 1890677250299, 1890682750421, 1890726751273, 1890732251501, 1890743251841, 1890765252433, 1890798253801, 1890875258203, 1890908260607, 1890924758857, 1890930261937, 1890946763681]
private theorem primes1374999 : known1374999.Forall Nat.Prime :=
  ⟨p1890644249987, p1890660749353, p1890677250299, p1890682750421, p1890726751273, p1890732251501, p1890743251841, p1890765252433, p1890798253801, p1890875258203, p1890908260607, p1890924758857, p1890930261937, p1890946763681⟩

private def rows1374999 : List Row :=
  [.composite 3, .composite 2, .composite 61, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 1890644249987 10 4, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .witness 1890660749353 14 8,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 1890677250299 10 4, .composite 2, .witness 1890682750421 7 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 1117, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .witness 1890726751273 11 4, .composite 2,
   .witness 1890732251501 7 4, .composite 2, .composite 3, .composite 2, .witness 1890743251841 2 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .witness 1890765252433 2 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 71, .composite 2,
   .composite 3, .composite 2, .composite 83, .composite 2, .witness 1890798253801 2 7,
   .composite 2, .composite 3, .composite 2, .composite 31, .composite 2,
   .composite 137, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 751, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 1890875258203 10 5, .composite 2, .composite 29,
   .composite 2, .composite 3, .composite 2, .composite 43, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .witness 1890908260607 4 2,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 1890924758857 2 10, .composite 2, .witness 1890930261937 14 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 1890946763681 2 4, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 61,
   .composite 2, .composite 3, .composite 2]

private theorem checked1374999 : adjacentBlockCheck known1374999 1374999 rows1374999 = true := by decide +kernel
private theorem block1374999 (m : ℕ) (low : 1374999 ≤ m) (high : m < 1375127)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1374999 primes1374999 1374999 rows1374999 checked1374999 m low high prime

private def known1375127 : List ℕ := [1890990767669, 1891012769869, 1891062275269, 1891144785667, 1891205294351, 1891227297959, 1891238299541, 1891276806157, 1891293308609]
private theorem primes1375127 : known1375127.Forall Nat.Prime :=
  ⟨p1890990767669, p1891012769869, p1891062275269, p1891144785667, p1891205294351, p1891227297959, p1891238299541, p1891276806157, p1891293308609⟩

private def rows1375127 : List Row :=
  [.composite 13, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 1890990767669 7 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 89, .composite 2, .witness 1891012769869 5 4,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 29,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 1891062275269 5 4, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 97, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 173, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 43, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .witness 1891144785667 10 2, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 257, .composite 2, .composite 3, .composite 2, .witness 1891205294351 4 7,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 983, .composite 2, .witness 1891227297959 4 2, .composite 2, .composite 3,
   .composite 2, .witness 1891238299541 8 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 251, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 1891276806157 5 4, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 1891293308609 2 8, .composite 2, .composite 3, .composite 2,
   .composite 73, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2]

private theorem checked1375127 : adjacentBlockCheck known1375127 1375127 rows1375127 = true := by decide +kernel
private theorem block1375127 (m : ℕ) (low : 1375127 ≤ m) (high : m < 1375255)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1375127 primes1375127 1375127 rows1375127 checked1375127 m low high prime

private def known1375255 : List ℕ := [1891342818059, 1891458341797, 1891469344027, 1891485847961, 1891551861949, 1891606877429, 1891650889103, 1891667393563]
private theorem primes1375255 : known1375255.Forall Nat.Prime :=
  ⟨p1891342818059, p1891458341797, p1891469344027, p1891485847961, p1891551861949, p1891606877429, p1891650889103, p1891667393563⟩

private def rows1375255 : List Row :=
  [.composite 5, .composite 2, .composite 3, .composite 2, .composite 859,
   .composite 2, .witness 1891342818059 10 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .composite 107, .composite 2, .composite 569, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 739,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 199,
   .composite 2, .composite 491, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 827, .composite 2, .witness 1891458341797 5 4, .composite 2,
   .composite 3, .composite 2, .witness 1891469344027 10 7, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .witness 1891485847961 2 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 431, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 37, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .composite 659, .composite 2,
   .composite 3, .composite 2, .witness 1891551861949 17 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 137, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 59,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 1891606877429 7 4, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 131,
   .composite 2, .composite 3, .composite 2, .witness 1891650889103 4 5, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 1891667393563 10 5,
   .composite 2, .composite 7, .composite 2]

private theorem checked1375255 : adjacentBlockCheck known1375255 1375255 rows1375255 = true := by decide +kernel
private theorem block1375255 (m : ℕ) (low : 1375255 ≤ m) (high : m < 1375383)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1375255 primes1375255 1375255 rows1375255 checked1375255 m low high prime

private def known1375383 : List ℕ := [1891755418913, 1891771923709, 1891782927197, 1891815937411, 1891881958823, 1891947981353]
private theorem primes1375383 : known1375383.Forall Nat.Prime :=
  ⟨p1891755418913, p1891771923709, p1891782927197, p1891815937411, p1891881958823, p1891947981353⟩

private def rows1375383 : List Row :=
  [.composite 3, .composite 2, .composite 5, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 73, .composite 2, .composite 3, .composite 2, .composite 269,
   .composite 2, .composite 233, .composite 2, .composite 3, .composite 2,
   .composite 53, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 1891755418913 2 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 1891771923709 7 7,
   .composite 2, .composite 3, .composite 2, .witness 1891782927197 8 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 41,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .witness 1891815937411 10 5, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 29, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 719,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .witness 1891881958823 4 5,
   .composite 2, .composite 151, .composite 2, .composite 3, .composite 2,
   .composite 317, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .composite 109, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 157,
   .composite 2, .composite 3, .composite 2, .witness 1891947981353 2 4, .composite 2,
   .composite 71, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 61, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2]

private theorem checked1375383 : adjacentBlockCheck known1375383 1375383 rows1375383 = true := by decide +kernel
private theorem block1375383 (m : ℕ) (low : 1375383 ≤ m) (high : m < 1375511)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1375383 primes1375383 1375383 rows1375383 checked1375383 m low high prime

private def known1375511 : List ℕ := [1892036012947, 1892085531907, 1892129548681, 1892184571477, 1892195568119, 1892267106187, 1892278111189, 1892300120869, 1892377155589]
private theorem primes1375511 : known1375511.Forall Nat.Prime :=
  ⟨p1892036012947, p1892085531907, p1892129548681, p1892184571477, p1892195568119, p1892267106187, p1892278111189, p1892300120869, p1892377155589⟩

private def rows1375511 : List Row :=
  [.composite 193, .composite 2, .witness 1892036012947 10 7, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 101, .composite 2,
   .composite 3, .composite 2, .composite 173, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 1153, .composite 2,
   .witness 1892085531907 10 2, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 127, .composite 2, .composite 3, .composite 2,
   .composite 661, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .witness 1892129548681 11 8, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 311, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 83, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1892184571477 5 4, .composite 2, .composite 3, .composite 2,
   .witness 1892195568119 4 11, .composite 2, .composite 463, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 167, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1892267106187 10 7, .composite 2, .composite 3, .composite 2,
   .witness 1892278111189 5 4, .composite 2, .composite 229, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .witness 1892300120869 5 4, .composite 2,
   .composite 3, .composite 2, .composite 43, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 131, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 1892377155589 7 7, .composite 2]

private theorem checked1375511 : adjacentBlockCheck known1375511 1375511 rows1375511 = true := by decide +kernel
private theorem block1375511 (m : ℕ) (low : 1375511 ≤ m) (high : m < 1375639)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1375511 primes1375511 1375511 rows1375511 checked1375511 m low high prime

private def known1375639 : List ℕ := [1892382658259, 1892465197549, 1892492710987, 1892498213699, 1892575252511, 1892613772717, 1892624777713, 1892630281439, 1892657796119, 1892679808007, 1892707322879]
private theorem primes1375639 : known1375639.Forall Nat.Prime :=
  ⟨p1892382658259, p1892465197549, p1892492710987, p1892498213699, p1892575252511, p1892613772717, p1892624777713, p1892630281439, p1892657796119, p1892679808007, p1892707322879⟩

private def rows1375639 : List Row :=
  [.witness 1892382658259 10 4, .composite 2, .composite 3, .composite 2, .composite 47,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 197, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 283,
   .composite 2, .composite 3, .composite 2, .composite 307, .composite 2,
   .witness 1892465197549 5 4, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 1892492710987 10 2, .composite 2, .witness 1892498213699 10 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 37, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 1892575252511 4 7, .composite 2, .composite 67, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 53, .composite 2, .witness 1892613772717 5 4,
   .composite 2, .composite 3, .composite 2, .witness 1892624777713 14 8, .composite 2,
   .witness 1892630281439 4 2, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 1892657796119 4 2, .composite 2, .composite 769, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 1892679808007 4 2, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 263,
   .composite 2, .composite 3, .composite 2, .witness 1892707322879 4 7, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 541,
   .composite 2, .composite 5, .composite 2]

private theorem checked1375639 : adjacentBlockCheck known1375639 1375639 rows1375639 = true := by decide +kernel
private theorem block1375639 (m : ℕ) (low : 1375639 ≤ m) (high : m < 1375767)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1375639 primes1375639 1375639 rows1375639 checked1375639 m low high prime

private def known1375767 : List ℕ := [1892740341299, 1892778863077, 1892822888213, 1892844900797, 1892861410789, 1892872417427, 1892877920753, 1892888927327, 1892971477547, 1893037518143, 1893043022639]
private theorem primes1375767 : known1375767.Forall Nat.Prime :=
  ⟨p1892740341299, p1892778863077, p1892822888213, p1892844900797, p1892861410789, p1892872417427, p1892877920753, p1892888927327, p1892971477547, p1893037518143, p1893043022639⟩

private def rows1375767 : List Row :=
  [.composite 3, .composite 2, .witness 1892740341299 10 4, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .witness 1892778863077 5 4, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 1892822888213 8 7, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 1892844900797 7 8, .composite 2, .composite 3, .composite 2, .composite 31,
   .composite 2, .witness 1892861410789 7 7, .composite 2, .composite 3, .composite 2,
   .witness 1892872417427 10 4, .composite 2, .witness 1892877920753 2 4, .composite 2, .composite 3,
   .composite 2, .witness 1892888927327 4 2, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 47,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .composite 733,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 929, .composite 2, .composite 3,
   .composite 2, .witness 1892971477547 10 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 277, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 271, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 31, .composite 2, .composite 3, .composite 2,
   .witness 1893037518143 16 2, .composite 2, .witness 1893043022639 4 2, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 853, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2]

private theorem checked1375767 : adjacentBlockCheck known1375767 1375767 rows1375767 = true := by decide +kernel
private theorem block1375767 (m : ℕ) (low : 1375767 ≤ m) (high : m < 1375895)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1375767 primes1375767 1375767 rows1375767 checked1375767 m low high prime

private def known1375895 : List ℕ := [1893103561781, 1893158598197, 1893202627957, 1893235650433, 1893241154347, 1893323712359, 1893340224157, 1893384255947, 1893400767913, 1893422784119]
private theorem primes1375895 : known1375895.Forall Nat.Prime :=
  ⟨p1893103561781, p1893158598197, p1893202627957, p1893235650433, p1893241154347, p1893323712359, p1893340224157, p1893384255947, p1893400767913, p1893422784119⟩

private def rows1375895 : List Row :=
  [.composite 5, .composite 2, .composite 193, .composite 2, .composite 3,
   .composite 2, .witness 1893103561781 7 4, .composite 2, .composite 599, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 71,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 37,
   .composite 2, .witness 1893158598197 8 5, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 211, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .witness 1893202627957 5 4, .composite 2, .composite 59,
   .composite 2, .composite 3, .composite 2, .composite 79, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 1893235650433 2 7,
   .composite 2, .witness 1893241154347 10 2, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 331, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 179, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .witness 1893323712359 4 2, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 1893340224157 5 4, .composite 2, .composite 3,
   .composite 2, .composite 947, .composite 2, .composite 37, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .witness 1893384255947 10 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 1893400767913 2 7,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 1893422784119 4 7, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2]

private theorem checked1375895 : adjacentBlockCheck known1375895 1375895 rows1375895 = true := by decide +kernel
private theorem block1375895 (m : ℕ) (low : 1375895 ≤ m) (high : m < 1376023)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1375895 primes1375895 1375895 rows1375895 checked1375895 m low high prime

private def known1376023 : List ℕ := [1893466816919, 1893571396589, 1893587909909, 1893631944637, 1893736529107, 1893780565601]
private theorem primes1376023 : known1376023.Forall Nat.Prime :=
  ⟨p1893466816919, p1893571396589, p1893587909909, p1893631944637, p1893736529107, p1893780565601⟩

private def rows1376023 : List Row :=
  [.composite 11, .composite 2, .composite 3, .composite 2, .composite 457,
   .composite 2, .composite 89, .composite 2, .composite 3, .composite 2,
   .witness 1893466816919 4 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 967, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 359,
   .composite 2, .composite 3, .composite 2, .composite 71, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 59,
   .composite 2, .composite 31, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 607, .composite 2, .witness 1893571396589 7 8, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 1893587909909 7 4,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 41, .composite 2, .composite 3, .composite 2, .composite 1093,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .witness 1893631944637 5 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 79, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 349,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 1061,
   .composite 2, .composite 383, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 43, .composite 2, .witness 1893736529107 10 2, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 181, .composite 2, .composite 3, .composite 2, .witness 1893780565601 2 4,
   .composite 2, .composite 379, .composite 2]

private theorem checked1376023 : adjacentBlockCheck known1376023 1376023 rows1376023 = true := by decide +kernel
private theorem block1376023 (m : ℕ) (low : 1376023 ≤ m) (high : m < 1376151)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1376023 primes1376023 1376023 rows1376023 checked1376023 m low high prime

private def known1376151 : List ℕ := [1893797079331, 1893819097901, 1893846621061, 1893852125707, 1893901668311, 1893918182641, 1893934697183, 1893962221367, 1894011764977, 1894028280143, 1894083330047]
private theorem primes1376151 : known1376151.Forall Nat.Prime :=
  ⟨p1893797079331, p1893819097901, p1893846621061, p1893852125707, p1893901668311, p1893918182641, p1893934697183, p1893962221367, p1894011764977, p1894028280143, p1894083330047⟩

private def rows1376151 : List Row :=
  [.composite 3, .composite 2, .witness 1893797079331 10 5, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .witness 1893819097901 7 4, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .witness 1893846621061 7 7, .composite 2, .witness 1893852125707 10 7, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 31, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .witness 1893901668311 4 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1893918182641 2 7, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .witness 1893934697183 4 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 163, .composite 2,
   .composite 3, .composite 2, .witness 1893962221367 4 2, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .witness 1894011764977 14 4, .composite 2, .composite 251, .composite 2, .composite 3,
   .composite 2, .witness 1894028280143 4 5, .composite 2, .composite 139, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1894083330047 4 2, .composite 2, .composite 3, .composite 2,
   .composite 313, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 811, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 491, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked1376151 : adjacentBlockCheck known1376151 1376151 rows1376151 = true := by decide +kernel
private theorem block1376151 (m : ℕ) (low : 1376151 ≤ m) (high : m < 1376279)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1376151 primes1376151 1376151 rows1376151 checked1376151 m low high prime

theorem group1372183 (m : ℕ) (low : 1372183 ≤ m) (high : m < 1376279)
    (prime : m.Prime) : AdjacentRepresented m := by
  by_cases h1374231 : m < 1374231
  ·
    by_cases h1373207 : m < 1373207
    ·
      by_cases h1372695 : m < 1372695
      ·
        by_cases h1372439 : m < 1372439
        ·
          by_cases h1372311 : m < 1372311
          ·
            exact block1372183 m low h1372311 prime
          ·
            exact block1372311 m (Nat.le_of_not_gt h1372311) h1372439 prime
        ·
          by_cases h1372567 : m < 1372567
          ·
            exact block1372439 m (Nat.le_of_not_gt h1372439) h1372567 prime
          ·
            exact block1372567 m (Nat.le_of_not_gt h1372567) h1372695 prime
      ·
        by_cases h1372951 : m < 1372951
        ·
          by_cases h1372823 : m < 1372823
          ·
            exact block1372695 m (Nat.le_of_not_gt h1372695) h1372823 prime
          ·
            exact block1372823 m (Nat.le_of_not_gt h1372823) h1372951 prime
        ·
          by_cases h1373079 : m < 1373079
          ·
            exact block1372951 m (Nat.le_of_not_gt h1372951) h1373079 prime
          ·
            exact block1373079 m (Nat.le_of_not_gt h1373079) h1373207 prime
    ·
      by_cases h1373719 : m < 1373719
      ·
        by_cases h1373463 : m < 1373463
        ·
          by_cases h1373335 : m < 1373335
          ·
            exact block1373207 m (Nat.le_of_not_gt h1373207) h1373335 prime
          ·
            exact block1373335 m (Nat.le_of_not_gt h1373335) h1373463 prime
        ·
          by_cases h1373591 : m < 1373591
          ·
            exact block1373463 m (Nat.le_of_not_gt h1373463) h1373591 prime
          ·
            exact block1373591 m (Nat.le_of_not_gt h1373591) h1373719 prime
      ·
        by_cases h1373975 : m < 1373975
        ·
          by_cases h1373847 : m < 1373847
          ·
            exact block1373719 m (Nat.le_of_not_gt h1373719) h1373847 prime
          ·
            exact block1373847 m (Nat.le_of_not_gt h1373847) h1373975 prime
        ·
          by_cases h1374103 : m < 1374103
          ·
            exact block1373975 m (Nat.le_of_not_gt h1373975) h1374103 prime
          ·
            exact block1374103 m (Nat.le_of_not_gt h1374103) h1374231 prime
  ·
    by_cases h1375255 : m < 1375255
    ·
      by_cases h1374743 : m < 1374743
      ·
        by_cases h1374487 : m < 1374487
        ·
          by_cases h1374359 : m < 1374359
          ·
            exact block1374231 m (Nat.le_of_not_gt h1374231) h1374359 prime
          ·
            exact block1374359 m (Nat.le_of_not_gt h1374359) h1374487 prime
        ·
          by_cases h1374615 : m < 1374615
          ·
            exact block1374487 m (Nat.le_of_not_gt h1374487) h1374615 prime
          ·
            exact block1374615 m (Nat.le_of_not_gt h1374615) h1374743 prime
      ·
        by_cases h1374999 : m < 1374999
        ·
          by_cases h1374871 : m < 1374871
          ·
            exact block1374743 m (Nat.le_of_not_gt h1374743) h1374871 prime
          ·
            exact block1374871 m (Nat.le_of_not_gt h1374871) h1374999 prime
        ·
          by_cases h1375127 : m < 1375127
          ·
            exact block1374999 m (Nat.le_of_not_gt h1374999) h1375127 prime
          ·
            exact block1375127 m (Nat.le_of_not_gt h1375127) h1375255 prime
    ·
      by_cases h1375767 : m < 1375767
      ·
        by_cases h1375511 : m < 1375511
        ·
          by_cases h1375383 : m < 1375383
          ·
            exact block1375255 m (Nat.le_of_not_gt h1375255) h1375383 prime
          ·
            exact block1375383 m (Nat.le_of_not_gt h1375383) h1375511 prime
        ·
          by_cases h1375639 : m < 1375639
          ·
            exact block1375511 m (Nat.le_of_not_gt h1375511) h1375639 prime
          ·
            exact block1375639 m (Nat.le_of_not_gt h1375639) h1375767 prime
      ·
        by_cases h1376023 : m < 1376023
        ·
          by_cases h1375895 : m < 1375895
          ·
            exact block1375767 m (Nat.le_of_not_gt h1375767) h1375895 prime
          ·
            exact block1375895 m (Nat.le_of_not_gt h1375895) h1376023 prime
        ·
          by_cases h1376151 : m < 1376151
          ·
            exact block1376023 m (Nat.le_of_not_gt h1376023) h1376151 prime
          ·
            exact block1376151 m (Nat.le_of_not_gt h1376151) high prime


end AdjacentData
end SunA154258.SquareCertificate
