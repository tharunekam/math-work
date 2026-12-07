import SquareStripPrimesD02S021
import SquareStripPrimesD02S022
import SquareStripPrimesD03S025
import SquareStripPrimesD03S026
import SquareStripPrimesD03S027
import SquareStripPrimesD03S029
import SquareStripPrimesD04S014
import SquareStripPrimesD04S015
import SquareStripPrimesD04S016
import SquareStripPrimesD04S018
import SquareStripPrimesD04S019
import SquareStripPrimesD05S005
import SquareStripPrimesD05S006
import SquareStripPrimesD05S007
import SquareStripPrimesD06S001
import SquareStripPrimesD06S002

namespace SunA154258.SquareCertificate
namespace LucasData

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private def known1998291 : List ℕ := [2180766666187, 1387544212081, 2180177163149, 1488595029433, 1387632138601, 1488643963249, 2041374642997, 2180880853141, 1488787845241, 1387855955929, 2181214298209]
private theorem primes1998291 : known1998291.Forall Nat.Prime :=
  ⟨p2180766666187, p1387544212081, p2180177163149, p1488595029433, p1387632138601, p1488643963249, p2041374642997, p2180880853141, p1488787845241, p1387855955929, p2181214298209⟩

private def rows1998291 : List Row :=
  [.composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .witness 2180766666187 10 31, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 1381, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 1117, .composite 2, .composite 3,
   .composite 2, .composite 89, .composite 2, .witness 1387544212081 61 28, .composite 2,
   .composite 3, .composite 2, .composite 173, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 2180177163149 44 31, .composite 2,
   .witness 1488595029433 61 16, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .witness 1387632138601 61 28, .composite 2, .witness 1488643963249 61 8, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .witness 2041374642997 55 31, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 2180880853141 41 31, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 631, .composite 2, .witness 1488787845241 61 8, .composite 2,
   .composite 3, .composite 2, .composite 523, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 59, .composite 2,
   .composite 83, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 1387855955929 61 28, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 37, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 2181214298209 2 31, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked1998291 : blockCheck known1998291 1998291 rows1998291 = true := by decide +kernel
private theorem block1998291 (m : ℕ) (low : 1998291 ≤ m) (high : m < 1998419)
    (prime : m.Prime) : Represented m :=
  block_sound known1998291 primes1998291 1998291 rows1998291 checked1998291 m low high prime

private def known1998419 : List ℕ := [2178299038897, 2041702378957, 1489042668121, 1489021858417, 1489098624721, 1489163549329, 1489258502881, 1489339416889, 1489379387329, 1489403369689, 1590439178443]
private theorem primes1998419 : known1998419.Forall Nat.Prime :=
  ⟨p2178299038897, p2041702378957, p1489042668121, p1489021858417, p1489098624721, p1489163549329, p1489258502881, p1489339416889, p1489379387329, p1489403369689, p1590439178443⟩

private def rows1998419 : List Row :=
  [.composite 29, .composite 2, .composite 61, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 2178299038897 47 31, .composite 2,
   .composite 3, .composite 2, .witness 2041702378957 55 31, .composite 2, .composite 191,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .witness 1489042668121 61 16,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 1489021858417 61 20, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 1489098624721 61 16, .composite 2,
   .composite 3, .composite 2, .composite 457, .composite 2, .composite 41,
   .composite 2, .composite 3, .composite 2, .composite 379, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .witness 1489163549329 61 8,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 37, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 47, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 1489258502881 61 16, .composite 2,
   .composite 449, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 103, .composite 2, .composite 43, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 1489339416889 61 8, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 727,
   .composite 2, .composite 3, .composite 2, .witness 1489379387329 61 8, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .witness 1489403369689 61 8,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .witness 1590439178443 58 31, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2]

private theorem checked1998419 : blockCheck known1998419 1998419 rows1998419 = true := by decide +kernel
private theorem block1998419 (m : ℕ) (low : 1998419 ≤ m) (high : m < 1998547)
    (prime : m.Prime) : Represented m :=
  block_sound known1998419 primes1998419 1998419 rows1998419 checked1998419 m low high prime

private def known1998547 : List ℕ := [1489506320353, 2181837820637, 2181908429941, 2169331501537, 1489714173193, 1489738156561, 1489819075369, 1388831233201, 2179162406017]
private theorem primes1998547 : known1998547.Forall Nat.Prime :=
  ⟨p1489506320353, p2181837820637, p2181908429941, p2169331501537, p1489714173193, p1489738156561, p1489819075369, p1388831233201, p2179162406017⟩

private def rows1998547 : List Row :=
  [.composite 431, .composite 2, .composite 3, .composite 2, .composite 701,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .witness 1489506320353 61 16, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 2181837820637 20 31, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 647, .composite 2, .composite 3, .composite 2,
   .witness 2181908429941 31 31, .composite 2, .witness 2169331501537 50 31, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 127, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .witness 1489714173193 61 16,
   .composite 2, .composite 241, .composite 2, .composite 3, .composite 2,
   .witness 1489738156561 61 16, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 1489819075369 61 8, .composite 2, .composite 3, .composite 2, .witness 1388831233201 61 28,
   .composite 2, .witness 2179162406017 47 31, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 1013, .composite 2, .composite 3,
   .composite 2, .composite 107, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 709,
   .composite 2, .composite 17, .composite 2]

private theorem checked1998547 : blockCheck known1998547 1998547 rows1998547 = true := by decide +kernel
private theorem block1998547 (m : ℕ) (low : 1998547 ≤ m) (high : m < 1998675)
    (prime : m.Prime) : Represented m :=
  block_sound known1998547 primes1998547 1998547 rows1998547 checked1998547 m low high prime

private def known1998675 : List ℕ := [1590990794803, 1490034931513, 1490058915409, 1490074905433, 2182463697283, 1490181042937, 1389310921441, 2179762021417]
private theorem primes1998675 : known1998675.Forall Nat.Prime :=
  ⟨p1590990794803, p1490034931513, p1490058915409, p1490074905433, p2182463697283, p1490181042937, p1389310921441, p2179762021417⟩

private def rows1998675 : List Row :=
  [.composite 3, .composite 2, .composite 23, .composite 2, .witness 1590990794803 58 31,
   .composite 2, .composite 3, .composite 2, .composite 43, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 1490034931513 61 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 1490058915409 61 8, .composite 2, .composite 3,
   .composite 2, .witness 1490074905433 61 4, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 29,
   .composite 2, .composite 3, .composite 2, .composite 251, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 829,
   .composite 2, .composite 71, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 2182463697283 34 31, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .witness 1490181042937 61 20,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 223,
   .composite 2, .composite 619, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 239, .composite 2, .composite 3,
   .composite 2, .witness 1389310921441 61 28, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 29, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 79,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 41, .composite 2, .witness 2179762021417 47 31, .composite 2,
   .composite 3, .composite 2, .composite 311, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2]

private theorem checked1998675 : blockCheck known1998675 1998675 rows1998675 = true := by decide +kernel
private theorem block1998675 (m : ℕ) (low : 1998675 ≤ m) (high : m < 1998803)
    (prime : m.Prime) : Represented m :=
  block_sound known1998675 primes1998675 1998675 rows1998675 checked1998675 m low high prime

private def known1998803 : List ℕ := [2182828861319, 2179897940497, 2182751547421, 2180113816729, 1490938390489, 2183247236683]
private theorem primes1998803 : known1998803.Forall Nat.Prime :=
  ⟨p2182828861319, p2179897940497, p2182751547421, p2180113816729, p1490938390489, p2183247236683⟩

private def rows1998803 : List Row :=
  [.composite 211, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 67, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 2182828861319 28 31,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 167, .composite 2, .composite 3, .composite 2, .witness 2179897940497 47 31,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 653, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 2182751547421 41 31, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 991,
   .composite 2, .composite 3, .composite 2, .composite 37, .composite 2,
   .composite 127, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 827, .composite 2, .composite 3, .composite 2,
   .composite 47, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 163, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .witness 2180113816729 47 31, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 83, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 193, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 1490938390489 61 8,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .witness 2183247236683 34 31, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 131, .composite 2]

private theorem checked1998803 : blockCheck known1998803 1998803 rows1998803 = true := by decide +kernel
private theorem block1998803 (m : ℕ) (low : 1998803 ≤ m) (high : m < 1998931)
    (prime : m.Prime) : Represented m :=
  block_sound known1998803 primes1998803 1998803 rows1998803 checked1998803 m low high prime

private def known1998931 : List ℕ := [1390038503569, 1390054495129, 1491066322633, 1491113323393, 1491177290401, 1491233261953, 1592302035811, 1491354176041, 2183527134589, 2183031286757]
private theorem primes1998931 : known1998931.Forall Nat.Prime :=
  ⟨p1390038503569, p1390054495129, p1491066322633, p1491113323393, p1491177290401, p1491233261953, p1592302035811, p1491354176041, p2183527134589, p2183031286757⟩

private def rows1998931 : List Row :=
  [.composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 79, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 1390038503569 61 28, .composite 2, .composite 3,
   .composite 2, .witness 1390054495129 61 28, .composite 2, .witness 1491066322633 61 4, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 73, .composite 2,
   .witness 1491113323393 61 16, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 137, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 31, .composite 2, .composite 3,
   .composite 2, .witness 1491177290401 61 16, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 881, .composite 2,
   .witness 1491233261953 61 16, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 53, .composite 2, .composite 593, .composite 2, .composite 3,
   .composite 2, .witness 1592302035811 58 31, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .witness 1491354176041 61 8, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 43, .composite 2, .composite 3, .composite 2,
   .composite 61, .composite 2, .witness 2183527134589 41 31, .composite 2, .composite 3,
   .composite 2, .composite 41, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 2183031286757 44 31, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 47, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 29, .composite 2]

private theorem checked1998931 : blockCheck known1998931 1998931 rows1998931 = true := by decide +kernel
private theorem block1998931 (m : ℕ) (low : 1998931 ≤ m) (high : m < 1999059)
    (prime : m.Prime) : Represented m :=
  block_sound known1998931 primes1998931 1998931 rows1998931 checked1998931 m low high prime

private def known1999059 : List ℕ := [1491514099753, 1491546084361, 2183956591441, 1592685854371, 1390710176641, 1491753990241, 1491920944441, 1491977895361]
private theorem primes1999059 : known1999059.Forall Nat.Prime :=
  ⟨p1491514099753, p1491546084361, p2183956591441, p1592685854371, p1390710176641, p1491753990241, p1491920944441, p1491977895361⟩

private def rows1999059 : List Row :=
  [.composite 3, .composite 2, .witness 1491514099753 61 4, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 1491546084361 61 8, .composite 2, .composite 3, .composite 2, .composite 37,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 67, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 643, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .composite 101,
   .composite 2, .composite 3, .composite 2, .composite 31, .composite 2,
   .witness 2183956591441 2 31, .composite 2, .composite 3, .composite 2, .witness 1592685854371 58 31,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 1390710176641 61 28, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 947, .composite 2,
   .composite 3, .composite 2, .witness 1491753990241 61 8, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 149,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 293, .composite 2, .composite 683, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 37, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 167, .composite 2,
   .composite 31, .composite 2, .composite 3, .composite 2, .witness 1491920944441 61 16,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 109, .composite 2, .composite 1399, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 1491977895361 61 4, .composite 2,
   .composite 3, .composite 2, .composite 677, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2]

private theorem checked1999059 : blockCheck known1999059 1999059 rows1999059 = true := by decide +kernel
private theorem block1999059 (m : ℕ) (low : 1999059 ≤ m) (high : m < 1999187)
    (prime : m.Prime) : Represented m :=
  block_sound known1999059 primes1999059 1999059 rows1999059 checked1999059 m low high prime

private def known1999187 : List ℕ := [2184302737723, 1492112866393, 1391141996281, 2181481168297, 1492240816921, 1492257785041, 2184486728029, 1391453880529, 1593477538363, 1492480729681, 1492497698281]
private theorem primes1999187 : known1999187.Forall Nat.Prime :=
  ⟨p2184302737723, p1492112866393, p1391141996281, p2181481168297, p1492240816921, p1492257785041, p2184486728029, p1391453880529, p1593477538363, p1492480729681, p1492497698281⟩

private def rows1999187 : List Row :=
  [.witness 2184302737723 34 31, .composite 2, .composite 227, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 41,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 1492112866393 61 16,
   .composite 2, .composite 53, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .witness 1391141996281 61 28, .composite 2, .composite 3,
   .composite 2, .witness 2181481168297 47 31, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 137,
   .composite 2, .witness 1492240816921 61 16, .composite 2, .composite 3, .composite 2,
   .witness 1492257785041 61 4, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 79, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 443, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 97, .composite 2, .composite 3, .composite 2, .composite 359,
   .composite 2, .witness 2184486728029 41 31, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 641, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 29, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 1391453880529 61 28, .composite 2, .composite 3, .composite 2, .witness 1593477538363 58 31,
   .composite 2, .witness 1492480729681 61 16, .composite 2, .composite 3, .composite 2,
   .witness 1492497698281 61 4, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2]

private theorem checked1999187 : blockCheck known1999187 1999187 rows1999187 = true := by decide +kernel
private theorem block1999187 (m : ℕ) (low : 1999187 ≤ m) (high : m < 1999315)
    (prime : m.Prime) : Represented m :=
  block_sound known1999187 primes1999187 1999187 rows1999187 checked1999187 m low high prime

private def known1999315 : List ℕ := [2184182818469, 1492625654521, 1959080777573, 2184846605269, 1492784629513, 1492961550529, 2045740229677]
private theorem primes1999315 : known1999315.Forall Nat.Prime :=
  ⟨p2184182818469, p1492625654521, p1959080777573, p2184846605269, p1492784629513, p1492961550529, p2045740229677⟩

private def rows1999315 : List Row :=
  [.composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .witness 2184182818469 44 31, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 839, .composite 2, .witness 1492625654521 61 8,
   .composite 2, .composite 3, .composite 2, .witness 1959080777573 56 31, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 461, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 2184846605269 41 31, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .composite 37,
   .composite 2, .composite 3, .composite 2, .composite 233, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 1492784629513 61 16,
   .composite 2, .composite 857, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 151, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 61, .composite 2, .composite 229,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 431,
   .composite 2, .composite 79, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .witness 1492961550529 61 8, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 523,
   .composite 2, .composite 3, .composite 2, .composite 1181, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .witness 2045740229677 55 31, .composite 2]

private theorem checked1999315 : blockCheck known1999315 1999315 rows1999315 = true := by decide +kernel
private theorem block1999315 (m : ℕ) (low : 1999315 ≤ m) (high : m < 1999443)
    (prime : m.Prime) : Represented m :=
  block_sound known1999315 primes1999315 1999315 rows1999315 checked1999315 m low high prime

private def known1999443 : List ℕ := [1493152523713, 1493264494873, 2185603943737, 2177833274761, 2185542413869, 1392461589721, 2185795656311, 2046220109917, 2185662386989]
private theorem primes1999443 : known1999443.Forall Nat.Prime :=
  ⟨p1493152523713, p1493264494873, p2185603943737, p2177833274761, p2185542413869, p1392461589721, p2185795656311, p2046220109917, p2185662386989⟩

private def rows1999443 : List Row :=
  [.composite 3, .composite 2, .composite 5, .composite 2, .composite 41,
   .composite 2, .composite 3, .composite 2, .composite 59, .composite 2,
   .composite 131, .composite 2, .composite 3, .composite 2, .composite 43,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 29, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 31, .composite 2, .witness 1493152523713 61 16, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 269,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 673, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 499, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 1493264494873 61 16, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 181,
   .composite 2, .composite 3, .composite 2, .witness 2185603943737 25 31, .composite 2,
   .witness 2177833274761 49 31, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 61, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 2185542413869 41 31,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .witness 1392461589721 61 28, .composite 2, .composite 3, .composite 2,
   .composite 83, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 2185795656311 28 31, .composite 2, .witness 2046220109917 55 31, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 2185662386989 41 31,
   .composite 2, .composite 3, .composite 2]

private theorem checked1999443 : blockCheck known1999443 1999443 rows1999443 = true := by decide +kernel
private theorem block1999443 (m : ℕ) (low : 1999443 ≤ m) (high : m < 1999571)
    (prime : m.Prime) : Represented m :=
  block_sound known1999443 primes1999443 1999443 rows1999443 checked1999443 m low high prime

private def known1999571 : List ℕ := [2185806357109, 2185982231203, 1493699597977, 2046500053357, 3726321928201, 1493872365673, 1493867567737, 1493937328921, 2178505139353, 1595037145243]
private theorem primes1999571 : known1999571.Forall Nat.Prime :=
  ⟨p2185806357109, p2185982231203, p1493699597977, p2046500053357, p3726321928201, p1493872365673, p1493867567737, p1493937328921, p2178505139353, p1595037145243⟩

private def rows1999571 : List Row :=
  [.composite 7, .composite 2, .composite 71, .composite 2, .composite 3,
   .composite 2, .composite 241, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 1229, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 263, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .composite 409, .composite 2, .witness 2185806357109 41 31, .composite 2, .composite 3,
   .composite 2, .witness 2185982231203 34 31, .composite 2, .composite 179, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 1493699597977 61 20, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 2046500053357 55 31, .composite 2, .witness 3726321928201 49 29, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .composite 631, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 1249, .composite 2,
   .witness 1493872365673 61 16, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .witness 1493867567737 61 20, .composite 2, .composite 277, .composite 2, .composite 3,
   .composite 2, .witness 1493937328921 61 4, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .witness 2178505139353 49 31, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 59, .composite 2, .composite 3, .composite 2,
   .witness 1595037145243 58 31, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2]

private theorem checked1999571 : blockCheck known1999571 1999571 rows1999571 = true := by decide +kernel
private theorem block1999571 (m : ℕ) (low : 1999571 ≤ m) (high : m < 1999699)
    (prime : m.Prime) : Represented m :=
  block_sound known1999571 primes1999571 1999571 rows1999571 checked1999571 m low high prime

private def known1999699 : List ℕ := [2183400652777, 1494152321713, 1595205121051, 1494352296313, 1494464284273, 1494536277361, 2174249543377]
private theorem primes1999699 : known1999699.Forall Nat.Prime :=
  ⟨p2183400652777, p1494152321713, p1595205121051, p1494352296313, p1494464284273, p1494536277361, p2174249543377⟩

private def rows1999699 : List Row :=
  [.composite 13, .composite 2, .composite 3, .composite 2, .witness 2183400652777 47 31,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 47, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .witness 1494152321713 61 16, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 149, .composite 2, .composite 3, .composite 2, .witness 1595205121051 58 31,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 89, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 197, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 313, .composite 2,
   .composite 1291, .composite 2, .composite 3, .composite 2, .composite 61,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .witness 1494352296313 61 16, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 367,
   .composite 2, .composite 3, .composite 2, .composite 401, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 139,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 1494464284273 61 16, .composite 2, .composite 43, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 37,
   .composite 2, .composite 3, .composite 2, .witness 1494536277361 61 16, .composite 2,
   .witness 2174249543377 50 31, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2]

private theorem checked1999699 : blockCheck known1999699 1999699 rows1999699 = true := by decide +kernel
private theorem block1999699 (m : ℕ) (low : 1999699 ≤ m) (high : m < 1999827)
    (prime : m.Prime) : Represented m :=
  block_sound known1999699 primes1999699 1999699 rows1999699 checked1999699 m low high prime

private def known1999827 : List ℕ := [1494681239209, 1494705237481, 2154076517231, 1393749402961, 1494824256193, 1494832255753]
private theorem primes1999827 : known1999827.Forall Nat.Prime :=
  ⟨p1494681239209, p1494705237481, p2154076517231, p1393749402961, p1494824256193, p1494832255753⟩

private def rows1999827 : List Row :=
  [.composite 3, .composite 2, .composite 13, .composite 2, .composite 1097,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 31,
   .composite 2, .composite 491, .composite 2, .composite 3, .composite 2,
   .composite 163, .composite 2, .composite 53, .composite 2, .composite 3,
   .composite 2, .witness 1494681239209 61 8, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 1494705237481 61 8, .composite 2, .composite 509,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 2154076517231 52 31, .composite 2, .composite 3, .composite 2, .witness 1393749402961 61 28,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 1494824256193 61 16, .composite 2, .witness 1494832255753 61 16,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 101,
   .composite 2, .composite 31, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 587, .composite 2, .composite 3,
   .composite 2, .composite 751, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 107, .composite 2, .composite 41, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 103,
   .composite 2, .composite 3, .composite 2]

private theorem checked1999827 : blockCheck known1999827 1999827 rows1999827 = true := by decide +kernel
private theorem block1999827 (m : ℕ) (low : 1999827 ≤ m) (high : m < 1999955)
    (prime : m.Prime) : Represented m :=
  block_sound known1999827 primes1999827 1999827 rows1999827 checked1999827 m low high prime

private def known1999955 : List ℕ := [2184416566417, 2184464565529, 1394181386761, 2186830370957]
private theorem primes1999955 : known1999955.Forall Nat.Prime :=
  ⟨p2184416566417, p2184464565529, p1394181386761, p2186830370957⟩

private def rows1999955 : List Row :=
  [.composite 5, .composite 2, .witness 2184416566417 47 31, .composite 2, .composite 3,
   .composite 2, .composite 37, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 179, .composite 2, .witness 2184464565529 47 31,
   .composite 2, .composite 3, .composite 2, .composite 43, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 1394181386761 61 28,
   .composite 2, .composite 73, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 2186830370957 44 31, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 17,
   .composite 2]

private theorem checked1999955 : blockCheck known1999955 1999955 rows1999955 = true := by decide +kernel
private theorem block1999955 (m : ℕ) (low : 1999955 ≤ m) (high : m < 2000001)
    (prime : m.Prime) : Represented m :=
  block_sound known1999955 primes1999955 1999955 rows1999955 checked1999955 m low high prime

theorem group1998291 (m : ℕ) (low : 1998291 ≤ m) (high : m < 2000001)
    (prime : m.Prime) : Represented m := by
  by_cases h1999187 : m < 1999187
  ·
    by_cases h1998675 : m < 1998675
    ·
      by_cases h1998419 : m < 1998419
      ·
        exact block1998291 m low h1998419 prime
      ·
        by_cases h1998547 : m < 1998547
        ·
          exact block1998419 m (Nat.le_of_not_gt h1998419) h1998547 prime
        ·
          exact block1998547 m (Nat.le_of_not_gt h1998547) h1998675 prime
    ·
      by_cases h1998931 : m < 1998931
      ·
        by_cases h1998803 : m < 1998803
        ·
          exact block1998675 m (Nat.le_of_not_gt h1998675) h1998803 prime
        ·
          exact block1998803 m (Nat.le_of_not_gt h1998803) h1998931 prime
      ·
        by_cases h1999059 : m < 1999059
        ·
          exact block1998931 m (Nat.le_of_not_gt h1998931) h1999059 prime
        ·
          exact block1999059 m (Nat.le_of_not_gt h1999059) h1999187 prime
  ·
    by_cases h1999571 : m < 1999571
    ·
      by_cases h1999315 : m < 1999315
      ·
        exact block1999187 m (Nat.le_of_not_gt h1999187) h1999315 prime
      ·
        by_cases h1999443 : m < 1999443
        ·
          exact block1999315 m (Nat.le_of_not_gt h1999315) h1999443 prime
        ·
          exact block1999443 m (Nat.le_of_not_gt h1999443) h1999571 prime
    ·
      by_cases h1999827 : m < 1999827
      ·
        by_cases h1999699 : m < 1999699
        ·
          exact block1999571 m (Nat.le_of_not_gt h1999571) h1999699 prime
        ·
          exact block1999699 m (Nat.le_of_not_gt h1999699) h1999827 prime
      ·
        by_cases h1999955 : m < 1999955
        ·
          exact block1999827 m (Nat.le_of_not_gt h1999827) h1999955 prime
        ·
          exact block1999955 m (Nat.le_of_not_gt h1999955) high prime


end LucasData
end SunA154258.SquareCertificate
