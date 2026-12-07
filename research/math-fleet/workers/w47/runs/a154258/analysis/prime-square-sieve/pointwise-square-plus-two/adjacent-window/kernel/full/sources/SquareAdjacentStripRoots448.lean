import AdjacentCertificate
import SquareAdjacentStripPrimesD02S127
import SquareAdjacentStripPrimesD03S201
import SquareAdjacentStripPrimesD04S131
import SquareAdjacentStripPrimesD05S048
import SquareAdjacentStripPrimesD06S012
import SquareAdjacentStripPrimesD07S002

namespace SunA154258.SquareCertificate
namespace AdjacentData

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private def known1835031 : List ℕ := [3367412172599, 3367522276553, 3367529616721, 3367544297567, 3367654403669, 3367698446587, 3367705786777]
private theorem primes1835031 : known1835031.Forall Nat.Prime :=
  ⟨p3367412172599, p3367522276553, p3367529616721, p3367544297567, p3367654403669, p3367698446587, p3367705786777⟩

private def rows1835031 : List Row :=
  [.composite 3, .composite 2, .composite 29, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 83, .composite 2, .composite 3, .composite 2,
   .witness 3367412172599 4 2, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 293, .composite 2,
   .composite 3, .composite 2, .composite 61, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 101, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .witness 3367522276553 2 4, .composite 2, .witness 3367529616721 2 7, .composite 2, .composite 3,
   .composite 2, .witness 3367544297567 4 2, .composite 2, .composite 37, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 31, .composite 2, .composite 3, .composite 2,
   .composite 43, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 3367654403669 7 4, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 881, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3367698446587 10 2, .composite 2,
   .witness 3367705786777 14 4, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 71, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 97, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .composite 29, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked1835031 : adjacentBlockCheck known1835031 1835031 rows1835031 = true := by decide +kernel
private theorem block1835031 (m : ℕ) (low : 1835031 ≤ m) (high : m < 1835159)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1835031 primes1835031 1835031 rows1835031 checked1835031 m low high prime

private def known1835159 : List ℕ := [3367815895753, 3367874619709, 3367918665677, 3368058141359, 3368168256023, 3368190279161]
private theorem primes1835159 : known1835159.Forall Nat.Prime :=
  ⟨p3367815895753, p3367874619709, p3367918665677, p3368058141359, p3368168256023, p3368190279161⟩

private def rows1835159 : List Row :=
  [.composite 181, .composite 2, .witness 3367815895753 2 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 157,
   .composite 2, .composite 3, .composite 2, .witness 3367874619709 17 5, .composite 2,
   .composite 131, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3367918665677 8 5, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 887,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 47, .composite 2, .composite 3, .composite 2, .composite 83,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 1019, .composite 2, .composite 683, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3368058141359 4 7, .composite 2,
   .composite 3, .composite 2, .composite 31, .composite 2, .composite 109,
   .composite 2, .composite 3, .composite 2, .composite 37, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 919,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3368168256023 4 5, .composite 2,
   .composite 3, .composite 2, .composite 983, .composite 2, .witness 3368190279161 2 4,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 71, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2]

private theorem checked1835159 : adjacentBlockCheck known1835159 1835159 rows1835159 = true := by decide +kernel
private theorem block1835159 (m : ℕ) (low : 1835159 ≤ m) (high : m < 1835287)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1835159 primes1835159 1835159 rows1835159 checked1835159 m low high prime

private def known1835287 : List ℕ := [3368293054619, 3368315077769, 3368322419393, 3368403173029, 3368432538019, 3368447220877, 3368542658837, 3368557341599, 3368689489189, 3368696830799, 3368733538733, 3368740880507]
private theorem primes1835287 : known1835287.Forall Nat.Prime :=
  ⟨p3368293054619, p3368315077769, p3368322419393, p3368403173029, p3368432538019, p3368447220877, p3368542658837, p3368557341599, p3368689489189, p3368696830799, p3368733538733, p3368740880507⟩

private def rows1835287 : List Row :=
  [.composite 179, .composite 2, .composite 3, .composite 2, .witness 3368293054619 10 4,
   .composite 2, .composite 31, .composite 2, .composite 3, .composite 2,
   .witness 3368315077769 2 8, .composite 2, .witness 3368322419393 2 4, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 37,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .witness 3368403173029 5 4,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .witness 3368432538019 10 7, .composite 2, .composite 3,
   .composite 2, .witness 3368447220877 5 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 233,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 677, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 103, .composite 2, .witness 3368542658837 8 5, .composite 2, .composite 3,
   .composite 2, .witness 3368557341599 4 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 43, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 269, .composite 2, .composite 137, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3368689489189 5 4, .composite 2, .witness 3368696830799 4 2,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3368733538733 8 7,
   .composite 2, .witness 3368740880507 10 4, .composite 2]

private theorem checked1835287 : adjacentBlockCheck known1835287 1835287 rows1835287 = true := by decide +kernel
private theorem block1835287 (m : ℕ) (low : 1835287 ≤ m) (high : m < 1835415)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1835287 primes1835287 1835287 rows1835287 checked1835287 m low high prime

private def known1835415 : List ℕ := [3368887715021, 3368917082497, 3368939108063, 3369063920947, 3369159367709]
private theorem primes1835415 : known1835415.Forall Nat.Prime :=
  ⟨p3368887715021, p3368917082497, p3368939108063, p3369063920947, p3369159367709⟩

private def rows1835415 : List Row :=
  [.composite 3, .composite 2, .composite 31, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 61,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 577, .composite 2, .composite 3,
   .composite 2, .composite 131, .composite 2, .composite 53, .composite 2,
   .composite 3, .composite 2, .composite 41, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 3368887715021 8 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 37,
   .composite 2, .witness 3368917082497 2 5, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3368939108063 4 5, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 31,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 211,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .witness 3369063920947 10 2, .composite 2, .composite 487, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 223, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 181, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3369159367709 7 4, .composite 2, .composite 3,
   .composite 2, .composite 97, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 647,
   .composite 2, .composite 3, .composite 2]

private theorem checked1835415 : adjacentBlockCheck known1835415 1835415 rows1835415 = true := by decide +kernel
private theorem block1835415 (m : ℕ) (low : 1835415 ≤ m) (high : m < 1835543)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1835415 primes1835415 1835415 rows1835415 checked1835415 m low high prime

private def known1835543 : List ℕ := [3369269499577, 3369313553741, 3369328238321, 3369394319279, 3369401661553, 3369548510017, 3369614593273, 3369636621553]
private theorem primes1835543 : known1835543.Forall Nat.Prime :=
  ⟨p3369269499577, p3369313553741, p3369328238321, p3369394319279, p3369401661553, p3369548510017, p3369614593273, p3369636621553⟩

private def rows1835543 : List Row :=
  [.composite 163, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 53, .composite 2, .composite 61, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3369269499577 13 8,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 71, .composite 2, .composite 3, .composite 2, .composite 359,
   .composite 2, .witness 3369313553741 7 4, .composite 2, .composite 3, .composite 2,
   .witness 3369328238321 2 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 631, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .witness 3369394319279 4 2, .composite 2,
   .witness 3369401661553 11 4, .composite 2, .composite 3, .composite 2, .composite 661,
   .composite 2, .composite 67, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 41, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 809, .composite 2,
   .composite 193, .composite 2, .composite 3, .composite 2, .composite 43,
   .composite 2, .composite 431, .composite 2, .composite 3, .composite 2,
   .witness 3369548510017 13 8, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 1033, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .witness 3369614593273 11 8, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .witness 3369636621553 11 4,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 137, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2]

private theorem checked1835543 : adjacentBlockCheck known1835543 1835543 rows1835543 = true := by decide +kernel
private theorem block1835543 (m : ℕ) (low : 1835543 ≤ m) (high : m < 1835671)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1835543 primes1835543 1835543 rows1835543 checked1835543 m low high prime

private def known1835671 : List ℕ := [3369754104701, 3369930332981, 3369945019079, 3369989076821, 3370040478193, 3370150625201]
private theorem primes1835671 : known1835671.Forall Nat.Prime :=
  ⟨p3369754104701, p3369930332981, p3369945019079, p3369989076821, p3370040478193, p3370150625201⟩

private def rows1835671 : List Row :=
  [.composite 29, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 37, .composite 2, .composite 859, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 3369754104701 7 4, .composite 2,
   .composite 3, .composite 2, .composite 41, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 151, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 383, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 73, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3369930332981 8 7, .composite 2, .composite 3, .composite 2,
   .witness 3369945019079 4 2, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 317, .composite 2, .composite 227, .composite 2,
   .composite 3, .composite 2, .witness 3369989076821 8 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 239, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3370040478193 11 4, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 47, .composite 2, .composite 3,
   .composite 2, .composite 467, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 977, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 31, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3370150625201 2 4, .composite 2]

private theorem checked1835671 : adjacentBlockCheck known1835671 1835671 rows1835671 = true := by decide +kernel
private theorem block1835671 (m : ℕ) (low : 1835671 ≤ m) (high : m < 1835799)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1835671 primes1835671 1835671 rows1835671 checked1835671 m low high prime

private def known1835799 : List ℕ := [3370194683809, 3370231400749, 3370304833867, 3370385611319, 3370392954757, 3370451702621, 3370561856269, 3370605918233, 3370613257741]
private theorem primes1835799 : known1835799.Forall Nat.Prime :=
  ⟨p3370194683809, p3370231400749, p3370304833867, p3370385611319, p3370392954757, p3370451702621, p3370561856269, p3370605918233, p3370613257741⟩

private def rows1835799 : List Row :=
  [.composite 3, .composite 2, .composite 11, .composite 2, .composite 89,
   .composite 2, .composite 3, .composite 2, .composite 233, .composite 2,
   .witness 3370194683809 13 8, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3370231400749 5 4, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 167, .composite 2, .composite 311,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .witness 3370304833867 10 2, .composite 2, .composite 3, .composite 2, .composite 197,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 491, .composite 2, .composite 31, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 41, .composite 2,
   .composite 3, .composite 2, .witness 3370385611319 4 2, .composite 2, .witness 3370392954757 5 4,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3370451702621 7 4, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 109, .composite 2,
   .composite 3, .composite 2, .composite 941, .composite 2, .composite 229,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 29,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3370561856269 5 4, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 61, .composite 2,
   .composite 3, .composite 2, .witness 3370605918233 2 4, .composite 2, .witness 3370613257741 19 4,
   .composite 2, .composite 3, .composite 2]

private theorem checked1835799 : adjacentBlockCheck known1835799 1835799 rows1835799 = true := by decide +kernel
private theorem block1835799 (m : ℕ) (low : 1835799 ≤ m) (high : m < 1835927)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1835799 primes1835799 1835799 rows1835799 checked1835799 m low high prime

private def known1835927 : List ℕ := [3370679355403, 3370701386629, 3370738105681, 3370782168937, 3370870296037, 3370936392059, 3371009832937, 3371046553627, 3371068586183, 3371090618783]
private theorem primes1835927 : known1835927.Forall Nat.Prime :=
  ⟨p3370679355403, p3370701386629, p3370738105681, p3370782168937, p3370870296037, p3370936392059, p3371009832937, p3371046553627, p3371068586183, p3371090618783⟩

private def rows1835927 : List Row :=
  [.composite 1303, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 3370679355403 10 5,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3370701386629 7 7, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 3370738105681 2 7, .composite 2, .composite 223, .composite 2, .composite 3,
   .composite 2, .composite 509, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3370782168937 2 5, .composite 2, .composite 43,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 691, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .witness 3370870296037 5 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 67,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 479, .composite 2, .composite 3, .composite 2, .witness 3370936392059 10 4,
   .composite 2, .composite 107, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .witness 3371009832937 2 5,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3371046553627 10 2,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .witness 3371068586183 4 5, .composite 2, .composite 173, .composite 2, .composite 3,
   .composite 2, .witness 3371090618783 4 5, .composite 2]

private theorem checked1835927 : adjacentBlockCheck known1835927 1835927 rows1835927 = true := by decide +kernel
private theorem block1835927 (m : ℕ) (low : 1835927 ≤ m) (high : m < 1836055)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1835927 primes1835927 1835927 rows1835927 checked1835927 m low high prime

private def known1836055 : List ℕ := [3371112651479, 3371119995713, 3371164061327, 3371230160273, 3371450494799, 3371472528623]
private theorem primes1836055 : known1836055.Forall Nat.Prime :=
  ⟨p3371112651479, p3371119995713, p3371164061327, p3371230160273, p3371450494799, p3371472528623⟩

private def rows1836055 : List Row :=
  [.composite 5, .composite 2, .composite 3, .composite 2, .witness 3371112651479 4 2,
   .composite 2, .witness 3371119995713 2 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 787, .composite 2, .witness 3371164061327 4 2, .composite 2,
   .composite 3, .composite 2, .composite 29, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 191, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 349,
   .composite 2, .witness 3371230160273 2 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 1051, .composite 2, .composite 3,
   .composite 2, .composite 367, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 149, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 113, .composite 2, .composite 59,
   .composite 2, .composite 3, .composite 2, .composite 43, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 3371450494799 4 2, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3371472528623 4 5, .composite 2, .composite 3,
   .composite 2, .composite 31, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 307, .composite 2, .composite 73,
   .composite 2, .composite 3, .composite 2, .composite 199, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 103, .composite 2]

private theorem checked1836055 : adjacentBlockCheck known1836055 1836055 rows1836055 = true := by decide +kernel
private theorem block1836055 (m : ℕ) (low : 1836055 ≤ m) (high : m < 1836183)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1836055 primes1836055 1836055 rows1836055 checked1836055 m low high prime

private def known1836183 : List ℕ := [3371773665109, 3371847115003, 3371891185433, 3371913220667, 3371949946201, 3371994017393, 3372001360997]
private theorem primes1836183 : known1836183.Forall Nat.Prime :=
  ⟨p3371773665109, p3371847115003, p3371891185433, p3371913220667, p3371949946201, p3371994017393, p3372001360997⟩

private def rows1836183 : List Row :=
  [.composite 3, .composite 2, .composite 5, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 37, .composite 2, .composite 3, .composite 2,
   .composite 227, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 83, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 31, .composite 2, .composite 3, .composite 2, .composite 107,
   .composite 2, .composite 43, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3371773665109 5 4, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .composite 523, .composite 2, .composite 3, .composite 2, .composite 59,
   .composite 2, .witness 3371847115003 10 5, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 67, .composite 2, .witness 3371891185433 2 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3371913220667 10 4,
   .composite 2, .composite 3, .composite 2, .composite 101, .composite 2,
   .composite 61, .composite 2, .composite 3, .composite 2, .witness 3371949946201 2 7,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3371994017393 2 4, .composite 2, .witness 3372001360997 17 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2]

private theorem checked1836183 : adjacentBlockCheck known1836183 1836183 rows1836183 = true := by decide +kernel
private theorem block1836183 (m : ℕ) (low : 1836183 ≤ m) (high : m < 1836311)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1836183 primes1836183 1836183 rows1836183 checked1836183 m low high prime

private def known1836311 : List ℕ := [3372067469753, 3372287831597, 3372302522663, 3372412706567, 3372464126321, 3372486163469, 3372500854967]
private theorem primes1836311 : known1836311.Forall Nat.Prime :=
  ⟨p3372067469753, p3372287831597, p3372302522663, p3372412706567, p3372464126321, p3372486163469, p3372500854967⟩

private def rows1836311 : List Row :=
  [.composite 151, .composite 2, .composite 337, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 3372067469753 2 4, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 47, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 31, .composite 2, .composite 41, .composite 2,
   .composite 3, .composite 2, .composite 433, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 179, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 313, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 1163, .composite 2, .witness 3372287831597 8 5, .composite 2,
   .composite 3, .composite 2, .witness 3372302522663 4 5, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 53, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 67, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .witness 3372412706567 4 2, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 37, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3372464126321 2 4, .composite 2, .composite 3, .composite 2,
   .composite 41, .composite 2, .witness 3372486163469 7 4, .composite 2, .composite 3,
   .composite 2, .witness 3372500854967 4 2, .composite 2]

private theorem checked1836311 : adjacentBlockCheck known1836311 1836311 rows1836311 = true := by decide +kernel
private theorem block1836311 (m : ℕ) (low : 1836311 ≤ m) (high : m < 1836439)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1836311 primes1836311 1836311 rows1836311 checked1836311 m low high prime

private def known1836439 : List ℕ := [3372544929599, 3372552275357, 3372611042081, 3372633079549, 3372655117397, 3372772653119, 3372794691263, 3372875498519, 3372926921801, 3372963652943]
private theorem primes1836439 : known1836439.Forall Nat.Prime :=
  ⟨p3372544929599, p3372552275357, p3372611042081, p3372633079549, p3372655117397, p3372772653119, p3372794691263, p3372875498519, p3372926921801, p3372963652943⟩

private def rows1836439 : List Row :=
  [.composite 11, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3372544929599 4 2, .composite 2, .witness 3372552275357 8 5, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 269,
   .composite 2, .composite 3, .composite 2, .witness 3372611042081 2 4, .composite 2,
   .composite 389, .composite 2, .composite 3, .composite 2, .witness 3372633079549 7 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3372655117397 8 5, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 43, .composite 2,
   .composite 3, .composite 2, .composite 431, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 53,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 853, .composite 2, .witness 3372772653119 4 2, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3372794691263 4 5, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 263, .composite 2, .composite 3, .composite 2, .composite 31,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3372875498519 4 2, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 127, .composite 2,
   .composite 3, .composite 2, .composite 857, .composite 2, .witness 3372926921801 2 4,
   .composite 2, .composite 3, .composite 2, .composite 71, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .witness 3372963652943 4 5,
   .composite 2, .composite 5, .composite 2]

private theorem checked1836439 : adjacentBlockCheck known1836439 1836439 rows1836439 = true := by decide +kernel
private theorem block1836439 (m : ℕ) (low : 1836439 ≤ m) (high : m < 1836567)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1836439 primes1836439 1836439 rows1836439 checked1836439 m low high prime

private def known1836567 : List ℕ := [3373029769559, 3373184043949, 3373250162441, 3373272202589, 3373426482719, 3373433814797]
private theorem primes1836567 : known1836567.Forall Nat.Prime :=
  ⟨p3373029769559, p3373184043949, p3373250162441, p3373272202589, p3373426482719, p3373433814797⟩

private def rows1836567 : List Row :=
  [.composite 3, .composite 2, .composite 7, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 821, .composite 2, .composite 3, .composite 2, .witness 3373029769559 4 2,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 683, .composite 2, .composite 113, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 29, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 73, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 151, .composite 2, .composite 3, .composite 2,
   .composite 673, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .witness 3373184043949 7 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 197,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .witness 3373250162441 2 8,
   .composite 2, .composite 37, .composite 2, .composite 3, .composite 2,
   .witness 3373272202589 7 4, .composite 2, .composite 61, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 241,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 67,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 41, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 457, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3373426482719 4 2, .composite 2, .witness 3373433814797 20 11,
   .composite 2, .composite 3, .composite 2]

private theorem checked1836567 : adjacentBlockCheck known1836567 1836567 rows1836567 = true := by decide +kernel
private theorem block1836567 (m : ℕ) (low : 1836567 ≤ m) (high : m < 1836695)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1836567 primes1836567 1836567 rows1836567 checked1836567 m low high prime

private def known1836695 : List ℕ := [3373566072509, 3373588113263, 3373690971097, 3373698318143, 3373823219183, 3373874649697]
private theorem primes1836695 : known1836695.Forall Nat.Prime :=
  ⟨p3373566072509, p3373588113263, p3373690971097, p3373698318143, p3373823219183, p3373874649697⟩

private def rows1836695 : List Row :=
  [.composite 5, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 677, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 83, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 47, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 31,
   .composite 2, .composite 463, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3373566072509 7 4, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .witness 3373588113263 4 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 233,
   .composite 2, .composite 3, .composite 2, .composite 157, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .witness 3373690971097 2 5, .composite 2, .witness 3373698318143 4 5, .composite 2,
   .composite 3, .composite 2, .composite 827, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 29, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 31, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 3373823219183 4 5, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .witness 3373874649697 2 5, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 293, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2]

private theorem checked1836695 : adjacentBlockCheck known1836695 1836695 rows1836695 = true := by decide +kernel
private theorem block1836695 (m : ℕ) (low : 1836695 ≤ m) (high : m < 1836823)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1836695 primes1836695 1836695 rows1836695 checked1836695 m low high prime

private def known1836823 : List ℕ := [3373933427903, 3373977511901, 3374028943429, 3374242021751, 3374308150987, 3374315498699, 3374337541961, 3374359585229, 3374381628593]
private theorem primes1836823 : known1836823.Forall Nat.Prime :=
  ⟨p3373933427903, p3373977511901, p3374028943429, p3374242021751, p3374308150987, p3374315498699, p3374337541961, p3374359585229, p3374381628593⟩

private def rows1836823 : List Row :=
  [.composite 421, .composite 2, .composite 3, .composite 2, .witness 3373933427903 4 5,
   .composite 2, .composite 79, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3373977511901 7 4, .composite 2, .composite 41, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 59,
   .composite 2, .composite 3, .composite 2, .composite 223, .composite 2,
   .witness 3374028943429 7 7, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 449, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 107, .composite 2, .composite 89, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 1259, .composite 2,
   .composite 1129, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 29, .composite 2, .composite 3, .composite 2,
   .composite 61, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 73, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 571,
   .composite 2, .composite 3, .composite 2, .witness 3374242021751 4 7, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 43,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3374308150987 10 2, .composite 2, .witness 3374315498699 10 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3374337541961 2 4,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .witness 3374359585229 7 4, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 3374381628593 2 4, .composite 2]

private theorem checked1836823 : adjacentBlockCheck known1836823 1836823 rows1836823 = true := by decide +kernel
private theorem block1836823 (m : ℕ) (low : 1836823 ≤ m) (high : m < 1836951)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1836823 primes1836823 1836823 rows1836823 checked1836823 m low high prime

private def known1836951 : List ℕ := [3374418367603, 3374462454661, 3374469802721, 3374491845947, 3374594717953, 3374602066027, 3374668198703, 3374793117713, 3374815162463]
private theorem primes1836951 : known1836951.Forall Nat.Prime :=
  ⟨p3374418367603, p3374462454661, p3374469802721, p3374491845947, p3374594717953, p3374602066027, p3374668198703, p3374793117713, p3374815162463⟩

private def rows1836951 : List Row :=
  [.composite 3, .composite 2, .composite 283, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3374418367603 10 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .witness 3374462454661 7 7, .composite 2, .witness 3374469802721 2 4, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .witness 3374491845947 10 8, .composite 2,
   .composite 3, .composite 2, .composite 71, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 313, .composite 2, .composite 3, .composite 2,
   .composite 269, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 3374594717953 11 4, .composite 2, .witness 3374602066027 10 2, .composite 2,
   .composite 3, .composite 2, .composite 37, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 709, .composite 2,
   .composite 149, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3374668198703 4 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 83, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 89, .composite 2,
   .composite 643, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 157, .composite 2, .composite 3, .composite 2,
   .witness 3374793117713 2 4, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .witness 3374815162463 4 5, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked1836951 : adjacentBlockCheck known1836951 1836951 rows1836951 = true := by decide +kernel
private theorem block1836951 (m : ℕ) (low : 1836951 ≤ m) (high : m < 1837079)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1836951 primes1836951 1836951 rows1836951 checked1836951 m low high prime

private def known1837079 : List ℕ := [3374925387401, 3374947432421, 3374998871669, 3375020916889, 3375035614051, 3375123796799, 3375153191257, 3375234026741, 3375263421713]
private theorem primes1837079 : known1837079.Forall Nat.Prime :=
  ⟨p3374925387401, p3374947432421, p3374998871669, p3375020916889, p3375035614051, p3375123796799, p3375153191257, p3375234026741, p3375263421713⟩

private def rows1837079 : List Row :=
  [.composite 23, .composite 2, .composite 919, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 1291,
   .composite 2, .composite 3, .composite 2, .witness 3374925387401 2 4, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .witness 3374947432421 8 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 271, .composite 2, .composite 227, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3374998871669 7 4, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .witness 3375020916889 13 4,
   .composite 2, .composite 3, .composite 2, .witness 3375035614051 10 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 599,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 769, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .witness 3375123796799 4 2, .composite 2, .composite 31,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 3375153191257 2 5, .composite 2, .composite 3, .composite 2, .composite 139,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 41, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 211, .composite 2,
   .composite 3, .composite 2, .witness 3375234026741 7 4, .composite 2, .composite 47,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .witness 3375263421713 2 4, .composite 2, .composite 3, .composite 2, .composite 239,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 59, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2]

private theorem checked1837079 : adjacentBlockCheck known1837079 1837079 rows1837079 = true := by decide +kernel
private theorem block1837079 (m : ℕ) (low : 1837079 ≤ m) (high : m < 1837207)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1837079 primes1837079 1837079 rows1837079 checked1837079 m low high prime

private def known1837207 : List ℕ := [3375388351667, 3375483887977, 3375564727439, 3375572076307, 3375630869459, 3375719059949]
private theorem primes1837207 : known1837207.Forall Nat.Prime :=
  ⟨p3375388351667, p3375483887977, p3375564727439, p3375572076307, p3375630869459, p3375719059949⟩

private def rows1837207 : List Row :=
  [.composite 17, .composite 2, .composite 3, .composite 2, .composite 103,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .composite 433, .composite 2, .composite 3,
   .composite 2, .witness 3375388351667 10 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 191, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 389, .composite 2, .witness 3375483887977 2 5, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 61, .composite 2, .composite 43,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 71, .composite 2, .composite 3, .composite 2, .witness 3375564727439 4 2,
   .composite 2, .witness 3375572076307 10 7, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 1249, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3375630869459 10 4, .composite 2, .composite 101,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 569,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 137, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .witness 3375719059949 7 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 701,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 863, .composite 2, .composite 3, .composite 2, .composite 181,
   .composite 2, .composite 41, .composite 2]

private theorem checked1837207 : adjacentBlockCheck known1837207 1837207 rows1837207 = true := by decide +kernel
private theorem block1837207 (m : ℕ) (low : 1837207 ≤ m) (high : m < 1837335)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1837207 primes1837207 1837207 rows1837207 checked1837207 m low high prime

private def known1837335 : List ℕ := [3375851347613, 3375895444309, 3375961589621, 3375990987673, 3376005686861, 3376013036269, 3376027735439, 3376035085177, 3376137980233, 3376233527207]
private theorem primes1837335 : known1837335.Forall Nat.Prime :=
  ⟨p3375851347613, p3375895444309, p3375961589621, p3375990987673, p3376005686861, p3376013036269, p3376027735439, p3376035085177, p3376137980233, p3376233527207⟩

private def rows1837335 : List Row :=
  [.composite 3, .composite 2, .composite 73, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3375851347613 8 7,
   .composite 2, .composite 53, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .witness 3375895444309 5 4, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 691,
   .composite 2, .composite 3, .composite 2, .composite 547, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3375961589621 7 4,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3375990987673 11 4, .composite 2, .composite 3,
   .composite 2, .witness 3376005686861 7 4, .composite 2, .witness 3376013036269 7 7, .composite 2,
   .composite 3, .composite 2, .witness 3376027735439 4 7, .composite 2, .witness 3376035085177 2 5,
   .composite 2, .composite 3, .composite 2, .composite 293, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 103, .composite 2, .composite 3,
   .composite 2, .composite 773, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 3376137980233 11 4, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 743,
   .composite 2, .composite 139, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 3376233527207 4 2, .composite 2,
   .composite 3, .composite 2, .composite 37, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2]

private theorem checked1837335 : adjacentBlockCheck known1837335 1837335 rows1837335 = true := by decide +kernel
private theorem block1837335 (m : ℕ) (low : 1837335 ≤ m) (high : m < 1837463)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1837335 primes1837335 1837335 rows1837335 checked1837335 m low high prime

private def known1837463 : List ℕ := [3376321725521, 3376336425353, 3376365825113, 3376512825797, 3376556926657, 3376674530149]
private theorem primes1837463 : known1837463.Forall Nat.Prime :=
  ⟨p3376321725521, p3376336425353, p3376365825113, p3376512825797, p3376556926657, p3376674530149⟩

private def rows1837463 : List Row :=
  [.composite 31, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3376321725521 2 4,
   .composite 2, .composite 3, .composite 2, .witness 3376336425353 2 4, .composite 2,
   .composite 73, .composite 2, .composite 3, .composite 2, .composite 911,
   .composite 2, .witness 3376365825113 2 4, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 163, .composite 2, .composite 167, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 43, .composite 2, .composite 3, .composite 2,
   .composite 883, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3376512825797 8 5, .composite 2, .composite 37, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .witness 3376556926657 2 5, .composite 2,
   .composite 557, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 193, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 47, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 521,
   .composite 2, .composite 3, .composite 2, .composite 251, .composite 2,
   .witness 3376674530149 7 7, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 41, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2]

private theorem checked1837463 : adjacentBlockCheck known1837463 1837463 rows1837463 = true := by decide +kernel
private theorem block1837463 (m : ℕ) (low : 1837463 ≤ m) (high : m < 1837591)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1837463 primes1837463 1837463 rows1837463 checked1837463 m low high prime

private def known1837591 : List ℕ := [3376777435139, 3376799486447, 3376850939597, 3376917094297, 3376983249427, 3377005301561, 3377071457321, 3377093509943, 3377174368229]
private theorem primes1837591 : known1837591.Forall Nat.Prime :=
  ⟨p3376777435139, p3376799486447, p3376850939597, p3376917094297, p3376983249427, p3377005301561, p3377071457321, p3377093509943, p3377174368229⟩

private def rows1837591 : List Row :=
  [.composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 457, .composite 2, .composite 3, .composite 2,
   .witness 3376777435139 10 4, .composite 2, .composite 1277, .composite 2, .composite 3,
   .composite 2, .witness 3376799486447 4 2, .composite 2, .composite 67, .composite 2,
   .composite 3, .composite 2, .composite 1109, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 3376850939597 8 5, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 409, .composite 2, .witness 3376917094297 2 5, .composite 2,
   .composite 3, .composite 2, .composite 29, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 271, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3376983249427 10 7, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 3377005301561 2 4, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 53, .composite 2,
   .composite 3, .composite 2, .composite 59, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 37, .composite 2,
   .witness 3377071457321 2 8, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3377093509943 4 5, .composite 2, .composite 3, .composite 2,
   .composite 43, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 751, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3377174368229 7 8, .composite 2,
   .composite 31, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2]

private theorem checked1837591 : adjacentBlockCheck known1837591 1837591 rows1837591 = true := by decide +kernel
private theorem block1837591 (m : ℕ) (low : 1837591 ≤ m) (high : m < 1837719)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1837591 primes1837591 1837591 rows1837591 checked1837591 m low high prime

private def known1837719 : List ℕ := [3377240526503, 3377247877439, 3377262579287, 3377284632119, 3377291983073, 3377372843981, 3377468408341, 3377622784537, 3377644838567]
private theorem primes1837719 : known1837719.Forall Nat.Prime :=
  ⟨p3377240526503, p3377247877439, p3377262579287, p3377284632119, p3377291983073, p3377372843981, p3377468408341, p3377622784537, p3377644838567⟩

private def rows1837719 : List Row :=
  [.composite 3, .composite 2, .composite 359, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .witness 3377240526503 4 5, .composite 2,
   .witness 3377247877439 4 2, .composite 2, .composite 3, .composite 2, .witness 3377262579287 4 2,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3377284632119 4 2, .composite 2, .witness 3377291983073 2 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 47, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 37,
   .composite 2, .composite 3, .composite 2, .composite 449, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3377372843981 8 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 43, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 401,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 3377468408341 7 7, .composite 2, .composite 3, .composite 2, .composite 179,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 131, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 257, .composite 2,
   .composite 3, .composite 2, .composite 619, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 29, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 3377622784537 2 5, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3377644838567 4 2, .composite 2,
   .composite 3, .composite 2, .composite 47, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2]

private theorem checked1837719 : adjacentBlockCheck known1837719 1837719 rows1837719 = true := by decide +kernel
private theorem block1837719 (m : ℕ) (low : 1837719 ≤ m) (high : m < 1837847)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1837719 primes1837719 1837719 rows1837719 checked1837719 m low high prime

private def known1837847 : List ℕ := [3377755109681, 3377777164117, 3377799218257, 3377887437401, 3377946250541, 3377990360581, 3378012415961, 3378034471237, 3378100637459, 3378122693063, 3378144730579]
private theorem primes1837847 : known1837847.Forall Nat.Prime :=
  ⟨p3377755109681, p3377777164117, p3377799218257, p3377887437401, p3377946250541, p3377990360581, p3378012415961, p3378034471237, p3378100637459, p3378122693063, p3378144730579⟩

private def rows1837847 : List Row :=
  [.composite 11, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 97, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3377755109681 2 4, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 3377777164117 5 4, .composite 2, .composite 3, .composite 2,
   .composite 67, .composite 2, .witness 3377799218257 14 4, .composite 2, .composite 3,
   .composite 2, .composite 1231, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 31, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .witness 3377887437401 2 4, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .composite 59, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3377946250541 7 4, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3377990360581 7 7,
   .composite 2, .composite 29, .composite 2, .composite 3, .composite 2,
   .witness 3378012415961 2 4, .composite 2, .composite 89, .composite 2, .composite 3,
   .composite 2, .witness 3378034471237 5 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 43, .composite 2, .composite 659,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .witness 3378100637459 10 4,
   .composite 2, .composite 673, .composite 2, .composite 3, .composite 2,
   .witness 3378122693063 4 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 3378144730579 22 8, .composite 2]

private theorem checked1837847 : adjacentBlockCheck known1837847 1837847 rows1837847 = true := by decide +kernel
private theorem block1837847 (m : ℕ) (low : 1837847 ≤ m) (high : m < 1837975)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1837847 primes1837847 1837847 rows1837847 checked1837847 m low high prime

private def known1837975 : List ℕ := [3378174156307, 3378365308909, 3378416774189, 3378431478547, 3378475591949, 3378497648717, 3378563819473, 3378615286199]
private theorem primes1837975 : known1837975.Forall Nat.Prime :=
  ⟨p3378174156307, p3378365308909, p3378416774189, p3378431478547, p3378475591949, p3378497648717, p3378563819473, p3378615286199⟩

private def rows1837975 : List Row :=
  [.composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .witness 3378174156307 10 2, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 53, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .composite 191, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 307,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 383, .composite 2, .composite 3,
   .composite 2, .composite 31, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 59, .composite 2, .composite 47,
   .composite 2, .composite 3, .composite 2, .witness 3378365308909 7 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3378416774189 7 4, .composite 2, .composite 3,
   .composite 2, .witness 3378431478547 10 2, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 347,
   .composite 2, .composite 3, .composite 2, .witness 3378475591949 7 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3378497648717 8 5,
   .composite 2, .composite 41, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 269, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .witness 3378563819473 11 4, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 53, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 101,
   .composite 2, .witness 3378615286199 4 2, .composite 2]

private theorem checked1837975 : adjacentBlockCheck known1837975 1837975 rows1837975 = true := by decide +kernel
private theorem block1837975 (m : ℕ) (low : 1837975 ≤ m) (high : m < 1838103)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1837975 primes1837975 1837975 rows1837975 checked1837975 m low high prime

private def known1838103 : List ℕ := [3378725572939, 3378762335869, 3378769688009, 3378857919887, 3378879976943, 3378946152479, 3378990269189, 3379012327637]
private theorem primes1838103 : known1838103.Forall Nat.Prime :=
  ⟨p3378725572939, p3378762335869, p3378769688009, p3378857919887, p3378879976943, p3378946152479, p3378990269189, p3379012327637⟩

private def rows1838103 : List Row :=
  [.composite 3, .composite 2, .composite 5, .composite 2, .composite 29,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 61, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 71, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 137, .composite 2, .witness 3378725572939 10 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 3378762335869 5 4, .composite 2,
   .witness 3378769688009 2 8, .composite 2, .composite 3, .composite 2, .composite 1151,
   .composite 2, .composite 239, .composite 2, .composite 3, .composite 2,
   .composite 41, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3378857919887 4 2,
   .composite 2, .composite 3, .composite 2, .composite 113, .composite 2,
   .witness 3378879976943 16 2, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 223, .composite 2, .witness 3378946152479 4 2, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 37,
   .composite 2, .composite 3, .composite 2, .composite 83, .composite 2,
   .witness 3378990269189 7 4, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 3379012327637 8 5, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 821, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2]

private theorem checked1838103 : adjacentBlockCheck known1838103 1838103 rows1838103 = true := by decide +kernel
private theorem block1838103 (m : ℕ) (low : 1838103 ≤ m) (high : m < 1838231)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1838103 primes1838103 1838103 rows1838103 checked1838103 m low high prime

private def known1838231 : List ℕ := [3379100562067, 3379115268091, 3379188797521, 3379335860189, 3379343213221, 3379446158867, 3379497632261]
private theorem primes1838231 : known1838231.Forall Nat.Prime :=
  ⟨p3379100562067, p3379115268091, p3379188797521, p3379335860189, p3379343213221, p3379446158867, p3379497632261⟩

private def rows1838231 : List Row :=
  [.composite 19, .composite 2, .witness 3379100562067 10 7, .composite 2, .composite 3,
   .composite 2, .witness 3379115268091 10 5, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 79, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3379188797521 11 8, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 967, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 1031, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 67, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 43, .composite 2, .composite 3,
   .composite 2, .witness 3379335860189 7 4, .composite 2, .witness 3379343213221 7 7, .composite 2,
   .composite 3, .composite 2, .composite 367, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 47, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .composite 131, .composite 2, .composite 3,
   .composite 2, .witness 3379446158867 10 4, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 29, .composite 2,
   .witness 3379497632261 7 4, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 1123, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 61, .composite 2]

private theorem checked1838231 : adjacentBlockCheck known1838231 1838231 rows1838231 = true := by decide +kernel
private theorem block1838231 (m : ℕ) (low : 1838231 ≤ m) (high : m < 1838359)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1838231 primes1838231 1838231 rows1838231 checked1838231 m low high prime

private def known1838359 : List ℕ := [3379607933453, 3379629994109, 3379718236723, 3379740297641, 3379799126867, 3379821188039, 3379909433189, 3379938848443]
private theorem primes1838359 : known1838359.Forall Nat.Prime :=
  ⟨p3379607933453, p3379629994109, p3379718236723, p3379740297641, p3379799126867, p3379821188039, p3379909433189, p3379938848443⟩

private def rows1838359 : List Row :=
  [.composite 73, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .witness 3379607933453 8 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3379629994109 7 4, .composite 2,
   .composite 3, .composite 2, .composite 59, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 613, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 31,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 41, .composite 2, .witness 3379718236723 10 5, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3379740297641 2 4, .composite 2,
   .composite 3, .composite 2, .composite 53, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .witness 3379799126867 10 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3379821188039 4 2, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 709, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 211,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 277, .composite 2, .composite 3, .composite 2, .witness 3379909433189 7 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 3379938848443 10 5, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 547, .composite 2,
   .composite 3, .composite 2, .composite 173, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 163, .composite 2,
   .composite 61, .composite 2, .composite 3, .composite 2, .composite 719,
   .composite 2, .composite 5, .composite 2]

private theorem checked1838359 : adjacentBlockCheck known1838359 1838359 rows1838359 = true := by decide +kernel
private theorem block1838359 (m : ℕ) (low : 1838359 ≤ m) (high : m < 1838487)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1838359 primes1838359 1838359 rows1838359 checked1838359 m low high prime

private def known1838487 : List ℕ := [3380152113353, 3380159467387, 3380181529721, 3380196237953, 3380262425017, 3380335967737, 3380402156473, 3380416865269]
private theorem primes1838487 : known1838487.Forall Nat.Prime :=
  ⟨p3380152113353, p3380159467387, p3380181529721, p3380196237953, p3380262425017, p3380335967737, p3380402156473, p3380416865269⟩

private def rows1838487 : List Row :=
  [.composite 3, .composite 2, .composite 907, .composite 2, .composite 929,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 101, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 179, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3380152113353 2 4, .composite 2, .witness 3380159467387 10 2,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3380181529721 2 4, .composite 2, .composite 3, .composite 2, .witness 3380196237953 2 4,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 811, .composite 2, .composite 1283, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3380262425017 14 4, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 199,
   .composite 2, .composite 41, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .witness 3380335967737 2 5, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 31, .composite 2, .composite 107,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3380402156473 11 4, .composite 2, .composite 3, .composite 2, .witness 3380416865269 5 4,
   .composite 2, .composite 47, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 521, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2]

private theorem checked1838487 : adjacentBlockCheck known1838487 1838487 rows1838487 = true := by decide +kernel
private theorem block1838487 (m : ℕ) (low : 1838487 ≤ m) (high : m < 1838615)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1838487 primes1838487 1838487 rows1838487 checked1838487 m low high prime

private def known1838615 : List ℕ := [3380527181587, 3380666918273, 3380711046071, 3380791948153, 3380880205909, 3380887560937, 3380968465073]
private theorem primes1838615 : known1838615.Forall Nat.Prime :=
  ⟨p3380527181587, p3380666918273, p3380711046071, p3380791948153, p3380880205909, p3380887560937, p3380968465073⟩

private def rows1838615 : List Row :=
  [.composite 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .witness 3380527181587 10 2, .composite 2, .composite 53, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 263, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 881, .composite 2, .composite 3,
   .composite 2, .composite 73, .composite 2, .composite 103, .composite 2,
   .composite 3, .composite 2, .composite 557, .composite 2, .witness 3380666918273 2 4,
   .composite 2, .composite 3, .composite 2, .composite 1187, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 3380711046071 4 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 137, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .witness 3380791948153 11 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 83,
   .composite 2, .composite 1103, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 1061, .composite 2,
   .composite 3, .composite 2, .witness 3380880205909 7 7, .composite 2, .witness 3380887560937 2 5,
   .composite 2, .composite 3, .composite 2, .composite 43, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 53,
   .composite 2, .composite 1201, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .witness 3380968465073 2 4, .composite 2]

private theorem checked1838615 : adjacentBlockCheck known1838615 1838615 rows1838615 = true := by decide +kernel
private theorem block1838615 (m : ℕ) (low : 1838615 ≤ m) (high : m < 1838743)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1838615 primes1838615 1838615 rows1838615 checked1838615 m low high prime

private def known1838743 : List ℕ := [3380975819597, 3380990530007, 3381042015119, 3381086142493, 3381152341493, 3381211183241, 3381233248961, 3381255314707, 3381343578553, 3381439181443]
private theorem primes1838743 : known1838743.Forall Nat.Prime :=
  ⟨p3380975819597, p3380990530007, p3381042015119, p3381086142493, p3381152341493, p3381211183241, p3381233248961, p3381255314707, p3381343578553, p3381439181443⟩

private def rows1838743 : List Row :=
  [.witness 3380975819597 7 8, .composite 2, .composite 3, .composite 2, .witness 3380990530007 4 2,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .witness 3381042015119 4 2, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .witness 3381086142493 7 10, .composite 2, .composite 3, .composite 2, .composite 353,
   .composite 2, .composite 181, .composite 2, .composite 3, .composite 2,
   .composite 383, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 37, .composite 2, .witness 3381152341493 8 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 73,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .witness 3381211183241 2 4,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 3381233248961 2 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3381255314707 10 2, .composite 2, .composite 1021, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .composite 139, .composite 2,
   .composite 127, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .witness 3381343578553 11 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 113, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 809,
   .composite 2, .composite 3, .composite 2, .composite 29, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 179,
   .composite 2, .witness 3381439181443 22 4, .composite 2]

private theorem checked1838743 : adjacentBlockCheck known1838743 1838743 rows1838743 = true := by decide +kernel
private theorem block1838743 (m : ℕ) (low : 1838743 ≤ m) (high : m < 1838871)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1838743 primes1838743 1838743 rows1838743 checked1838743 m low high prime

private def known1838871 : List ℕ := [3381586310269, 3381593665897, 3381637799759, 3381674578411, 3381762847829, 3381858474227, 3381873186091, 3381880542119]
private theorem primes1838871 : known1838871.Forall Nat.Prime :=
  ⟨p3381586310269, p3381593665897, p3381637799759, p3381674578411, p3381762847829, p3381858474227, p3381873186091, p3381880542119⟩

private def rows1838871 : List Row :=
  [.composite 3, .composite 2, .composite 17, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 1217, .composite 2, .composite 3, .composite 2,
   .composite 41, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 1049, .composite 2, .composite 577, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3381586310269 5 4, .composite 2,
   .witness 3381593665897 2 5, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 317, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 3381637799759 4 7, .composite 2, .composite 3,
   .composite 2, .composite 227, .composite 2, .composite 461, .composite 2,
   .composite 3, .composite 2, .witness 3381674578411 10 5, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 109, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 31, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .witness 3381762847829 7 4, .composite 2, .composite 199, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 59, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 43, .composite 2, .witness 3381858474227 10 4, .composite 2, .composite 3,
   .composite 2, .witness 3381873186091 10 5, .composite 2, .witness 3381880542119 4 2, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked1838871 : adjacentBlockCheck known1838871 1838871 rows1838871 = true := by decide +kernel
private theorem block1838871 (m : ℕ) (low : 1838871 ≤ m) (high : m < 1838999)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1838871 primes1838871 1838871 rows1838871 checked1838871 m low high prime

private def known1838999 : List ℕ := [3381917321821, 3381924676847, 3382138005461, 3382189499327, 3382255706279, 3382366052257]
private theorem primes1838999 : known1838999.Forall Nat.Prime :=
  ⟨p3381917321821, p3381924676847, p3382138005461, p3382189499327, p3382255706279, p3382366052257⟩

private def rows1838999 : List Row :=
  [.witness 3381917321821 7 7, .composite 2, .witness 3381924676847 16 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 89, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 509, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 97,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 83, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 367, .composite 2,
   .composite 3, .composite 2, .composite 79, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 619, .composite 2, .composite 3, .composite 2, .composite 863,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3382138005461 7 4, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .witness 3382189499327 4 2,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 67,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 3382255706279 4 2, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 149, .composite 2,
   .composite 101, .composite 2, .composite 3, .composite 2, .composite 71,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 859, .composite 2, .witness 3382366052257 14 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2]

private theorem checked1838999 : adjacentBlockCheck known1838999 1838999 rows1838999 = true := by decide +kernel
private theorem block1838999 (m : ℕ) (low : 1838999 ≤ m) (high : m < 1839127)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1838999 primes1838999 1838999 rows1838999 checked1838999 m low high prime

theorem group1835031 (m : ℕ) (low : 1835031 ≤ m) (high : m < 1839127)
    (prime : m.Prime) : AdjacentRepresented m := by
  by_cases h1837079 : m < 1837079
  ·
    by_cases h1836055 : m < 1836055
    ·
      by_cases h1835543 : m < 1835543
      ·
        by_cases h1835287 : m < 1835287
        ·
          by_cases h1835159 : m < 1835159
          ·
            exact block1835031 m low h1835159 prime
          ·
            exact block1835159 m (Nat.le_of_not_gt h1835159) h1835287 prime
        ·
          by_cases h1835415 : m < 1835415
          ·
            exact block1835287 m (Nat.le_of_not_gt h1835287) h1835415 prime
          ·
            exact block1835415 m (Nat.le_of_not_gt h1835415) h1835543 prime
      ·
        by_cases h1835799 : m < 1835799
        ·
          by_cases h1835671 : m < 1835671
          ·
            exact block1835543 m (Nat.le_of_not_gt h1835543) h1835671 prime
          ·
            exact block1835671 m (Nat.le_of_not_gt h1835671) h1835799 prime
        ·
          by_cases h1835927 : m < 1835927
          ·
            exact block1835799 m (Nat.le_of_not_gt h1835799) h1835927 prime
          ·
            exact block1835927 m (Nat.le_of_not_gt h1835927) h1836055 prime
    ·
      by_cases h1836567 : m < 1836567
      ·
        by_cases h1836311 : m < 1836311
        ·
          by_cases h1836183 : m < 1836183
          ·
            exact block1836055 m (Nat.le_of_not_gt h1836055) h1836183 prime
          ·
            exact block1836183 m (Nat.le_of_not_gt h1836183) h1836311 prime
        ·
          by_cases h1836439 : m < 1836439
          ·
            exact block1836311 m (Nat.le_of_not_gt h1836311) h1836439 prime
          ·
            exact block1836439 m (Nat.le_of_not_gt h1836439) h1836567 prime
      ·
        by_cases h1836823 : m < 1836823
        ·
          by_cases h1836695 : m < 1836695
          ·
            exact block1836567 m (Nat.le_of_not_gt h1836567) h1836695 prime
          ·
            exact block1836695 m (Nat.le_of_not_gt h1836695) h1836823 prime
        ·
          by_cases h1836951 : m < 1836951
          ·
            exact block1836823 m (Nat.le_of_not_gt h1836823) h1836951 prime
          ·
            exact block1836951 m (Nat.le_of_not_gt h1836951) h1837079 prime
  ·
    by_cases h1838103 : m < 1838103
    ·
      by_cases h1837591 : m < 1837591
      ·
        by_cases h1837335 : m < 1837335
        ·
          by_cases h1837207 : m < 1837207
          ·
            exact block1837079 m (Nat.le_of_not_gt h1837079) h1837207 prime
          ·
            exact block1837207 m (Nat.le_of_not_gt h1837207) h1837335 prime
        ·
          by_cases h1837463 : m < 1837463
          ·
            exact block1837335 m (Nat.le_of_not_gt h1837335) h1837463 prime
          ·
            exact block1837463 m (Nat.le_of_not_gt h1837463) h1837591 prime
      ·
        by_cases h1837847 : m < 1837847
        ·
          by_cases h1837719 : m < 1837719
          ·
            exact block1837591 m (Nat.le_of_not_gt h1837591) h1837719 prime
          ·
            exact block1837719 m (Nat.le_of_not_gt h1837719) h1837847 prime
        ·
          by_cases h1837975 : m < 1837975
          ·
            exact block1837847 m (Nat.le_of_not_gt h1837847) h1837975 prime
          ·
            exact block1837975 m (Nat.le_of_not_gt h1837975) h1838103 prime
    ·
      by_cases h1838615 : m < 1838615
      ·
        by_cases h1838359 : m < 1838359
        ·
          by_cases h1838231 : m < 1838231
          ·
            exact block1838103 m (Nat.le_of_not_gt h1838103) h1838231 prime
          ·
            exact block1838231 m (Nat.le_of_not_gt h1838231) h1838359 prime
        ·
          by_cases h1838487 : m < 1838487
          ·
            exact block1838359 m (Nat.le_of_not_gt h1838359) h1838487 prime
          ·
            exact block1838487 m (Nat.le_of_not_gt h1838487) h1838615 prime
      ·
        by_cases h1838871 : m < 1838871
        ·
          by_cases h1838743 : m < 1838743
          ·
            exact block1838615 m (Nat.le_of_not_gt h1838615) h1838743 prime
          ·
            exact block1838743 m (Nat.le_of_not_gt h1838743) h1838871 prime
        ·
          by_cases h1838999 : m < 1838999
          ·
            exact block1838871 m (Nat.le_of_not_gt h1838871) h1838999 prime
          ·
            exact block1838999 m (Nat.le_of_not_gt h1838999) high prime


end AdjacentData
end SunA154258.SquareCertificate
