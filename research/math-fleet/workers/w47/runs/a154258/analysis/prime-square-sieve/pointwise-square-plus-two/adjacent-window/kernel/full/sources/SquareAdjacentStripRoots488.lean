import AdjacentCertificate
import SquareAdjacentStripPrimesD02S129
import SquareAdjacentStripPrimesD03S208
import SquareAdjacentStripPrimesD04S139
import SquareAdjacentStripPrimesD05S052
import SquareAdjacentStripPrimesD06S013
import SquareAdjacentStripPrimesD07S002
import SquareAdjacentStripPrimesD09S000

namespace SunA154258.SquareCertificate
namespace AdjacentData

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private def known1998871 : List ℕ := [3995525252141, 3995669172073, 3995693159833, 3995773117079, 3995789108789, 3995797104361, 3995845079477, 3995909046517, 3995965017911]
private theorem primes1998871 : known1998871.Forall Nat.Prime :=
  ⟨p3995525252141, p3995669172073, p3995693159833, p3995773117079, p3995789108789, p3995797104361, p3995845079477, p3995909046517, p3995965017911⟩

private def rows1998871 : List Row :=
  [.composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .witness 3995525252141 7 4, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 83, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 193, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 3995669172073 14 8, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .witness 3995693159833 11 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 131, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 79, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 3995773117079 4 7, .composite 2, .composite 3,
   .composite 2, .witness 3995789108789 7 4, .composite 2, .witness 3995797104361 13 4, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 73, .composite 2,
   .witness 3995845079477 8 5, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 137, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 31, .composite 2, .composite 3,
   .composite 2, .witness 3995909046517 5 4, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 881, .composite 2,
   .witness 3995965017911 4 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2]

private theorem checked1998871 : adjacentBlockCheck known1998871 1998871 rows1998871 = true := by decide +kernel
private theorem block1998871 (m : ℕ) (low : 1998871 ≤ m) (high : m < 1998999)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1998871 primes1998871 1998871 rows1998871 checked1998871 m low high prime

private def known1998999 : List ℕ := [3996028986029, 3996084958429, 3996132934993, 3996172911839, 3996244881701, 3996276866749, 3996396811793, 3996412804547, 3996444790309, 3996484772617]
private theorem primes1998999 : known1998999.Forall Nat.Prime :=
  ⟨p3996028986029, p3996084958429, p3996132934993, p3996172911839, p3996244881701, p3996276866749, p3996396811793, p3996412804547, p3996444790309, p3996484772617⟩

private def rows1998999 : List Row :=
  [.composite 3, .composite 2, .composite 53, .composite 2, .composite 593,
   .composite 2, .composite 3, .composite 2, .witness 3996028986029 7 4, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .witness 3996084958429 5 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 43, .composite 2,
   .composite 3, .composite 2, .composite 61, .composite 2, .witness 3996132934993 11 4,
   .composite 2, .composite 3, .composite 2, .composite 41, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3996172911839 16 10,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 47, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 29, .composite 2,
   .composite 3, .composite 2, .witness 3996244881701 7 4, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 3996276866749 5 4, .composite 2, .composite 3, .composite 2, .composite 37,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 67, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 643, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .composite 101,
   .composite 2, .composite 3, .composite 2, .composite 31, .composite 2,
   .witness 3996396811793 2 4, .composite 2, .composite 3, .composite 2, .witness 3996412804547 10 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 3996444790309 5 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 947, .composite 2,
   .composite 3, .composite 2, .witness 3996484772617 2 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2]

private theorem checked1998999 : adjacentBlockCheck known1998999 1998999 rows1998999 = true := by decide +kernel
private theorem block1998999 (m : ℕ) (low : 1998999 ≤ m) (high : m < 1999127)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1998999 primes1998999 1998999 rows1998999 checked1998999 m low high prime

private def known1999127 : List ℕ := [3996652700567, 3996708676801, 3996748660943, 3996844620917, 3996876609433, 3996892603721, 3996972573047, 3996988566983]
private theorem primes1999127 : known1999127.Forall Nat.Prime :=
  ⟨p3996652700567, p3996708676801, p3996748660943, p3996844620917, p3996876609433, p3996892603721, p3996972573047, p3996988566983⟩

private def rows1999127 : List Row :=
  [.composite 13, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 149, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 293, .composite 2, .composite 683,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 37, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 167, .composite 2, .composite 31, .composite 2, .composite 3,
   .composite 2, .witness 3996652700567 4 2, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 109, .composite 2, .composite 1399,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3996708676801 11 8, .composite 2, .composite 3, .composite 2, .composite 677,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .witness 3996748660943 4 5, .composite 2, .composite 227, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 41,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3996844620917 17 4,
   .composite 2, .composite 53, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .witness 3996876609433 11 8, .composite 2, .composite 3,
   .composite 2, .witness 3996892603721 2 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 137,
   .composite 2, .witness 3996972573047 4 2, .composite 2, .composite 3, .composite 2,
   .witness 3996988566983 4 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 79, .composite 2]

private theorem checked1999127 : adjacentBlockCheck known1999127 1999127 rows1999127 = true := by decide +kernel
private theorem block1999127 (m : ℕ) (low : 1999127 ≤ m) (high : m < 1999255)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1999127 primes1999127 1999127 rows1999127 checked1999127 m low high prime

private def known1999255 : List ℕ := [3997092528349, 3997188494183, 3997204488577, 3997212485731, 3997228480229, 3997324447483, 3997356436877, 3997372431197, 3997452405767, 3997516385257]
private theorem primes1999255 : known1999255.Forall Nat.Prime :=
  ⟨p3997092528349, p3997188494183, p3997204488577, p3997212485731, p3997228480229, p3997324447483, p3997356436877, p3997372431197, p3997452405767, p3997516385257⟩

private def rows1999255 : List Row :=
  [.composite 5, .composite 2, .composite 3, .composite 2, .composite 443,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 97, .composite 2, .composite 3,
   .composite 2, .composite 359, .composite 2, .witness 3997092528349 7 7, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 641,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 29,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3997188494183 4 5, .composite 2, .composite 3,
   .composite 2, .witness 3997204488577 2 5, .composite 2, .witness 3997212485731 10 5, .composite 2,
   .composite 3, .composite 2, .witness 3997228480229 7 4, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .witness 3997324447483 10 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 839, .composite 2, .witness 3997356436877 8 5,
   .composite 2, .composite 3, .composite 2, .witness 3997372431197 7 8, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 461, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 3997452405767 4 2, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .composite 37,
   .composite 2, .composite 3, .composite 2, .composite 233, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3997516385257 14 4,
   .composite 2, .composite 857, .composite 2]

private theorem checked1999255 : adjacentBlockCheck known1999255 1999255 rows1999255 = true := by decide +kernel
private theorem block1999255 (m : ℕ) (low : 1999255 ≤ m) (high : m < 1999383)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1999255 primes1999255 1999255 rows1999255 checked1999255 m low high prime

private def known1999383 : List ℕ := [3997692332833, 3997764312457, 3997884279787, 3997996250761]
private theorem primes1999383 : known1999383.Forall Nat.Prime :=
  ⟨p3997692332833, p3997764312457, p3997884279787, p3997996250761⟩

private def rows1999383 : List Row :=
  [.composite 3, .composite 2, .composite 5, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 151, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 61,
   .composite 2, .composite 229, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 431, .composite 2, .composite 79, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .witness 3997692332833 11 4, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 523, .composite 2, .composite 3, .composite 2,
   .composite 1181, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .witness 3997764312457 2 5, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 41,
   .composite 2, .composite 3, .composite 2, .composite 59, .composite 2,
   .composite 131, .composite 2, .composite 3, .composite 2, .composite 43,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 29, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 31, .composite 2, .witness 3997884279787 10 2, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 269,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 673, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 499, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3997996250761 13 4, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 181,
   .composite 2, .composite 3, .composite 2]

private theorem checked1999383 : adjacentBlockCheck known1999383 1999383 rows1999383 = true := by decide +kernel
private theorem block1999383 (m : ℕ) (low : 1999383 ≤ m) (high : m < 1999511)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1999383 primes1999383 1999383 rows1999383 checked1999383 m low high prime

private def known1999511 : List ℕ := [3998044238953, 3998052237167, 3998148214367, 3998196203231, 3998236194473, 3998244192697, 3998268187477, 3998412157589, 3998428154447, 3998476145099, 3998524136107, 3998532134687]
private theorem primes1999511 : known1999511.Forall Nat.Prime :=
  ⟨p3998044238953, p3998052237167, p3998148214367, p3998196203231, p3998236194473, p3998244192697, p3998268187477, p3998412157589, p3998428154447, p3998476145099, p3998524136107, p3998532134687⟩

private def rows1999511 : List Row :=
  [.witness 3998044238953 2 7, .composite 2, .witness 3998052237167 4 2, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 61, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 31, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3998148214367 4 2, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .witness 3998196203231 4 7, .composite 2,
   .composite 3, .composite 2, .composite 83, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3998236194473 2 4, .composite 2,
   .witness 3998244192697 2 5, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3998268187477 5 4, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 71, .composite 2, .composite 3,
   .composite 2, .composite 241, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 1229, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 263, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .composite 409, .composite 2, .witness 3998412157589 7 4, .composite 2, .composite 3,
   .composite 2, .witness 3998428154447 4 2, .composite 2, .composite 179, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3998476145099 10 4, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 3998524136107 10 2, .composite 2, .witness 3998532134687 4 2, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2]

private theorem checked1999511 : adjacentBlockCheck known1999511 1999511 rows1999511 = true := by decide +kernel
private theorem block1999511 (m : ℕ) (low : 1999511 ≤ m) (high : m < 1999639)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1999511 primes1999511 1999511 rows1999511 checked1999511 m low high prime

private def known1999639 : List ℕ := [3998604121793, 3998644114753, 3998668110881, 3998724101539, 3998764095461, 3998812083589, 3998884077833, 3998932071269]
private theorem primes1999639 : known1999639.Forall Nat.Prime :=
  ⟨p3998604121793, p3998644114753, p3998668110881, p3998724101539, p3998764095461, p3998812083589, p3998884077833, p3998932071269⟩

private def rows1999639 : List Row :=
  [.composite 631, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 1249, .composite 2, .witness 3998604121793 2 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .witness 3998644114753 2 7, .composite 2, .composite 277,
   .composite 2, .composite 3, .composite 2, .witness 3998668110881 2 4, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .witness 3998724101539 10 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 59, .composite 2,
   .composite 3, .composite 2, .witness 3998764095461 7 4, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .witness 3998812083589 17 10,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 47, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .witness 3998884077833 2 4, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 149, .composite 2, .composite 3, .composite 2, .witness 3998932071269 7 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 89, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 197, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 313, .composite 2,
   .composite 1291, .composite 2, .composite 3, .composite 2, .composite 61,
   .composite 2, .composite 5, .composite 2]

private theorem checked1999639 : adjacentBlockCheck known1999639 1999639 rows1999639 = true := by decide +kernel
private theorem block1999639 (m : ℕ) (low : 1999639 ≤ m) (high : m < 1999767)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1999639 primes1999639 1999639 rows1999639 checked1999639 m low high prime

private def known1999767 : List ℕ := [3999084052417, 3999196039873, 3999268033477, 3999276029717, 3999412021421, 3999436019879, 3999467999971, 3999484016419, 3999556012313, 3999564011869]
private theorem primes1999767 : known1999767.Forall Nat.Prime :=
  ⟨p3999084052417, p3999196039873, p3999268033477, p3999276029717, p3999412021421, p3999436019879, p3999467999971, p3999484016419, p3999556012313, p3999564011869⟩

private def rows1999767 : List Row :=
  [.composite 3, .composite 2, .composite 19, .composite 2, .witness 3999084052417 2 5,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 367, .composite 2, .composite 3, .composite 2,
   .composite 401, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 139, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3999196039873 11 8, .composite 2, .composite 43,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 37, .composite 2, .composite 3, .composite 2,
   .witness 3999268033477 5 4, .composite 2, .witness 3999276029717 8 10, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 1097,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 31,
   .composite 2, .composite 491, .composite 2, .composite 3, .composite 2,
   .composite 163, .composite 2, .composite 53, .composite 2, .composite 3,
   .composite 2, .witness 3999412021421 8 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3999436019879 4 2, .composite 2, .composite 509,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3999467999971 22 4, .composite 2, .composite 3, .composite 2, .witness 3999484016419 10 7,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3999556012313 2 4, .composite 2, .witness 3999564011869 5 4,
   .composite 2, .composite 3, .composite 2]

private theorem checked1999767 : adjacentBlockCheck known1999767 1999767 rows1999767 = true := by decide +kernel
private theorem block1999767 (m : ℕ) (low : 1999767 ≤ m) (high : m < 1999895)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1999767 primes1999767 1999767 rows1999767 checked1999767 m low high prime

private def known1999895 : List ℕ := [3999828001823, 3999876000959, 3999916000433, 3999972000029]
private theorem primes1999895 : known1999895.Forall Nat.Prime :=
  ⟨p3999828001823, p3999876000959, p3999916000433, p3999972000029⟩

private def rows1999895 : List Row :=
  [.composite 5, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 101, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 587,
   .composite 2, .composite 3, .composite 2, .composite 751, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 107, .composite 2, .composite 41,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 103, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3999828001823 4 5, .composite 2, .composite 3,
   .composite 2, .composite 37, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 179, .composite 2, .witness 3999876000959 4 2,
   .composite 2, .composite 3, .composite 2, .composite 43, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3999916000433 2 4,
   .composite 2, .composite 73, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 3999972000029 7 4, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 17,
   .composite 2]

private theorem checked1999895 : adjacentBlockCheck known1999895 1999895 rows1999895 = true := by decide +kernel
private theorem block1999895 (m : ℕ) (low : 1999895 ≤ m) (high : m < 2000001)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1999895 primes1999895 1999895 rows1999895 checked1999895 m low high prime

theorem group1998871 (m : ℕ) (low : 1998871 ≤ m) (high : m < 2000001)
    (prime : m.Prime) : AdjacentRepresented m := by
  by_cases h1999383 : m < 1999383
  ·
    by_cases h1999127 : m < 1999127
    ·
      by_cases h1998999 : m < 1998999
      ·
        exact block1998871 m low h1998999 prime
      ·
        exact block1998999 m (Nat.le_of_not_gt h1998999) h1999127 prime
    ·
      by_cases h1999255 : m < 1999255
      ·
        exact block1999127 m (Nat.le_of_not_gt h1999127) h1999255 prime
      ·
        exact block1999255 m (Nat.le_of_not_gt h1999255) h1999383 prime
  ·
    by_cases h1999639 : m < 1999639
    ·
      by_cases h1999511 : m < 1999511
      ·
        exact block1999383 m (Nat.le_of_not_gt h1999383) h1999511 prime
      ·
        exact block1999511 m (Nat.le_of_not_gt h1999511) h1999639 prime
    ·
      by_cases h1999767 : m < 1999767
      ·
        exact block1999639 m (Nat.le_of_not_gt h1999639) h1999767 prime
      ·
        by_cases h1999895 : m < 1999895
        ·
          exact block1999767 m (Nat.le_of_not_gt h1999767) h1999895 prime
        ·
          exact block1999895 m (Nat.le_of_not_gt h1999895) high prime


end AdjacentData
end SunA154258.SquareCertificate
