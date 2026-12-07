import AdjacentCertificate
import SquareAdjacentStripPrimesD02S106
import SquareAdjacentStripPrimesD03S118
import SquareAdjacentStripPrimesD03S119
import SquareAdjacentStripPrimesD04S056
import SquareAdjacentStripPrimesD04S057
import SquareAdjacentStripPrimesD05S016
import SquareAdjacentStripPrimesD06S003
import SquareAdjacentStripPrimesD07S000

namespace SunA154258.SquareCertificate
namespace AdjacentData

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private def known376855 : List ℕ := [142045318297, 142046825819, 142051348601, 142069440229, 142073962319, 142076978591, 142078486481, 142090548599, 142101103367, 142105626781]
private theorem primes376855 : known376855.Forall Nat.Prime :=
  ⟨p142045318297, p142046825819, p142051348601, p142069440229, p142073962319, p142076978591, p142078486481, p142090548599, p142101103367, p142105626781⟩

private def rows376855 : List Row :=
  [.composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 197, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 31, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 103, .composite 2, .composite 263,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 142045318297 2 5,
   .composite 2, .witness 142046825819 10 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 142051348601 2 4, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 29, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 37,
   .composite 2, .witness 142069440229 5 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 142073962319 16 5, .composite 2, .composite 3,
   .composite 2, .witness 142076978591 4 7, .composite 2, .witness 142078486481 2 4, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 71,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 142090548599 4 2,
   .composite 2, .composite 59, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .witness 142101103367 4 2, .composite 2,
   .composite 3, .composite 2, .composite 173, .composite 2, .witness 142105626781 7 7,
   .composite 2, .composite 3, .composite 2, .composite 479, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 11, .composite 2]

private theorem checked376855 : adjacentBlockCheck known376855 376855 rows376855 = true := by decide +kernel
private theorem block376855 (m : ℕ) (low : 376855 ≤ m) (high : m < 376983)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known376855 primes376855 376855 rows376855 checked376855 m low high prime

private def known376983 : List ℕ := [142137294097, 142144833997, 142167456589, 142173489097, 142182539021, 142203655777]
private theorem primes376983 : known376983.Forall Nat.Prime :=
  ⟨p142137294097, p142144833997, p142167456589, p142173489097, p142182539021, p142203655777⟩

private def rows376983 : List Row :=
  [.composite 3, .composite 2, .composite 5, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 31, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .composite 277,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .witness 142137294097 2 5, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .witness 142144833997 5 8, .composite 2,
   .composite 181, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 29, .composite 2, .composite 3, .composite 2,
   .composite 101, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .witness 142167456589 5 4, .composite 2,
   .composite 31, .composite 2, .composite 3, .composite 2, .composite 211,
   .composite 2, .witness 142173489097 14 4, .composite 2, .composite 3, .composite 2,
   .composite 127, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 142182539021 7 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 47, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 29,
   .composite 2, .composite 557, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 142203655777 2 5, .composite 2, .composite 439, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 139,
   .composite 2, .composite 3, .composite 2]

private theorem checked376983 : adjacentBlockCheck known376983 376983 rows376983 = true := by decide +kernel
private theorem block376983 (m : ℕ) (low : 376983 ≤ m) (high : m < 377111)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known376983 primes376983 376983 rows376983 checked376983 m low high prime

private def known377111 : List ℕ := [142221756689, 142226282563, 142232316691, 142239859607, 142257963187, 142259471909, 142267015249, 142277576801, 142294173949, 142303227307]
private theorem primes377111 : known377111.Forall Nat.Prime :=
  ⟨p142221756689, p142226282563, p142232316691, p142239859607, p142257963187, p142259471909, p142267015249, p142277576801, p142294173949, p142303227307⟩

private def rows377111 : List Row :=
  [.composite 7, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 149, .composite 2,
   .composite 3, .composite 2, .witness 142221756689 2 8, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 142226282563 10 5, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 142232316691 10 5, .composite 2, .composite 3, .composite 2,
   .composite 37, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .witness 142239859607 4 2, .composite 2, .composite 131, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 41, .composite 2,
   .composite 137, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 142257963187 10 2, .composite 2, .witness 142259471909 7 4, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .witness 142267015249 13 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 347, .composite 2,
   .composite 73, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 142277576801 2 4, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 142294173949 5 4, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 233, .composite 2, .composite 3, .composite 2,
   .witness 142303227307 10 2, .composite 2, .composite 97, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2]

private theorem checked377111 : adjacentBlockCheck known377111 377111 rows377111 = true := by decide +kernel
private theorem block377111 (m : ℕ) (low : 377111 ≤ m) (high : m < 377239)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known377111 primes377111 377111 rows377111 checked377111 m low high prime

private def known377239 : List ℕ := [142322843953, 142327371161, 142345480307, 142348498679, 142353026201, 142375664833, 142377174221, 142384720859, 142390758383, 142395286601]
private theorem primes377239 : known377239.Forall Nat.Prime :=
  ⟨p142322843953, p142327371161, p142345480307, p142348498679, p142353026201, p142375664833, p142377174221, p142384720859, p142390758383, p142395286601⟩

private def rows377239 : List Row :=
  [.composite 31, .composite 2, .composite 3, .composite 2, .composite 311,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 109, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 142322843953 11 4, .composite 2,
   .composite 3, .composite 2, .composite 29, .composite 2, .witness 142327371161 2 4,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 142345480307 10 4, .composite 2,
   .composite 3, .composite 2, .witness 142348498679 4 2, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 142353026201 2 4, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 307,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 359, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 127, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 41,
   .composite 2, .composite 3, .composite 2, .witness 142375664833 11 4, .composite 2,
   .witness 142377174221 7 4, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 142384720859 10 4, .composite 2, .composite 401, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 142390758383 4 5, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .witness 142395286601 2 4,
   .composite 2, .composite 3, .composite 2, .composite 353, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2]

private theorem checked377239 : adjacentBlockCheck known377239 377239 rows377239 = true := by decide +kernel
private theorem block377239 (m : ℕ) (low : 377239 ≤ m) (high : m < 377367)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known377239 primes377239 377239 rows377239 checked377239 m low high prime

private def known377367 : List ℕ := [142407361777, 142408871597, 142420947761, 142425476269, 142475296679, 142484355653, 142488885527, 142499455057]
private theorem primes377367 : known377367.Forall Nat.Prime :=
  ⟨p142407361777, p142408871597, p142420947761, p142425476269, p142475296679, p142484355653, p142488885527, p142499455057⟩

private def rows377367 : List Row :=
  [.composite 3, .composite 2, .witness 142407361777 14 4, .composite 2, .witness 142408871597 8 5,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 239,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .witness 142420947761 2 4, .composite 2, .composite 107, .composite 2, .composite 3,
   .composite 2, .witness 142425476269 7 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 83,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .composite 43,
   .composite 2, .composite 53, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 59, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 571,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 37, .composite 2, .composite 3, .composite 2, .composite 587,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 89, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 142475296679 4 2, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 109, .composite 2, .composite 3, .composite 2, .witness 142484355653 8 7,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .witness 142488885527 4 2, .composite 2, .composite 211, .composite 2, .composite 3,
   .composite 2, .composite 73, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 142499455057 2 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked377367 : adjacentBlockCheck known377367 377367 rows377367 = true := by decide +kernel
private theorem block377367 (m : ℕ) (low : 377367 ≤ m) (high : m < 377495)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known377367 primes377367 377367 rows377367 checked377367 m low high prime

private def known377495 : List ℕ := [142516065143, 142522105057, 142526635703, 142534186307, 142538716679, 142549288153, 142552308659, 142553818907, 142567411537, 142576473629, 142581004723, 142594598669]
private theorem primes377495 : known377495.Forall Nat.Prime :=
  ⟨p142516065143, p142522105057, p142526635703, p142534186307, p142538716679, p142549288153, p142552308659, p142553818907, p142567411537, p142576473629, p142581004723, p142594598669⟩

private def rows377495 : List Row :=
  [.composite 5, .composite 2, .composite 43, .composite 2, .composite 3,
   .composite 2, .composite 227, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .witness 142516065143 4 5, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .witness 142522105057 14 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 142526635703 4 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .witness 142534186307 10 4, .composite 2, .composite 223,
   .composite 2, .composite 3, .composite 2, .witness 142538716679 4 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 29, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 142549288153 11 4, .composite 2, .composite 3,
   .composite 2, .witness 142552308659 10 4, .composite 2, .witness 142553818907 10 4, .composite 2,
   .composite 3, .composite 2, .composite 83, .composite 2, .composite 41,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 491,
   .composite 2, .witness 142567411537 2 5, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .witness 142576473629 7 4, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .witness 142581004723 10 5,
   .composite 2, .composite 3, .composite 2, .composite 107, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 29,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 142594598669 7 4, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2]

private theorem checked377495 : adjacentBlockCheck known377495 377495 rows377495 = true := by decide +kernel
private theorem block377495 (m : ℕ) (low : 377495 ≤ m) (high : m < 377623)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known377495 primes377495 377495 rows377495 checked377495 m low high prime

private def known377623 : List ℕ := [142599129677, 142606682509, 142621788229, 142642937707, 142647469961, 142665599501, 142670131273, 142685241161, 142694306779]
private theorem primes377623 : known377623.Forall Nat.Prime :=
  ⟨p142599129677, p142606682509, p142621788229, p142642937707, p142647469961, p142665599501, p142670131273, p142685241161, p142694306779⟩

private def rows377623 : List Row :=
  [.witness 142599129677 7 8, .composite 2, .composite 3, .composite 2, .composite 89,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 142606682509 7 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 101, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 241,
   .composite 2, .composite 3, .composite 2, .composite 41, .composite 2,
   .witness 142621788229 7 7, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 37, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 43, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 293,
   .composite 2, .composite 3, .composite 2, .witness 142642937707 10 2, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .witness 142647469961 2 4,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 233, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .witness 142665599501 7 4, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 142670131273 14 8,
   .composite 2, .composite 389, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 53, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 142685241161 2 4,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 499, .composite 2, .composite 3, .composite 2, .composite 181,
   .composite 2, .witness 142694306779 10 7, .composite 2]

private theorem checked377623 : adjacentBlockCheck known377623 377623 rows377623 = true := by decide +kernel
private theorem block377623 (m : ℕ) (low : 377623 ≤ m) (high : m < 377751)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known377623 primes377623 377623 rows377623 checked377623 m low high prime

private def known377751 : List ℕ := [142703373119, 142710928439, 142716972817, 142724528459, 142733595421, 142739640419, 142753241909, 142756264537, 142765332623, 142771378157, 142788004067]
private theorem primes377751 : known377751.Forall Nat.Prime :=
  ⟨p142703373119, p142710928439, p142716972817, p142724528459, p142733595421, p142739640419, p142753241909, p142756264537, p142765332623, p142771378157, p142788004067⟩

private def rows377751 : List Row :=
  [.composite 3, .composite 2, .composite 503, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 113, .composite 2,
   .witness 142703373119 4 2, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .witness 142710928439 4 2, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .witness 142716972817 2 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 142724528459 10 4, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 142733595421 7 7, .composite 2, .composite 467, .composite 2, .composite 3,
   .composite 2, .composite 37, .composite 2, .witness 142739640419 10 4, .composite 2,
   .composite 3, .composite 2, .composite 67, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 142753241909 7 4, .composite 2, .composite 3, .composite 2,
   .witness 142756264537 2 5, .composite 2, .composite 47, .composite 2, .composite 3,
   .composite 2, .composite 53, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 142765332623 4 5, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 373, .composite 2,
   .witness 142771378157 8 5, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 79, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 379, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 179, .composite 2,
   .composite 3, .composite 2, .witness 142788004067 10 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked377751 : adjacentBlockCheck known377751 377751 rows377751 = true := by decide +kernel
private theorem block377751 (m : ℕ) (low : 377751 ≤ m) (high : m < 377879)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known377751 primes377751 377751 rows377751 checked377751 m low high prime

private def known377879 : List ℕ := [142798584743, 142816723537, 142856028929, 142869635921, 142883243957]
private theorem primes377879 : known377879.Forall Nat.Prime :=
  ⟨p142798584743, p142816723537, p142856028929, p142869635921, p142883243957⟩

private def rows377879 : List Row :=
  [.composite 443, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 142798584743 4 5, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .composite 109,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 142816723537 14 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 307, .composite 2,
   .composite 3, .composite 2, .composite 31, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 71,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 457, .composite 2, .composite 139, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 67, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 151,
   .composite 2, .composite 3, .composite 2, .composite 29, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .witness 142856028929 2 8,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 599, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 547, .composite 2,
   .composite 3, .composite 2, .witness 142869635921 2 8, .composite 2, .composite 31,
   .composite 2, .composite 3, .composite 2, .composite 431, .composite 2,
   .composite 191, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 142883243957 8 5, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2]

private theorem checked377879 : adjacentBlockCheck known377879 377879 rows377879 = true := by decide +kernel
private theorem block377879 (m : ℕ) (low : 377879 ≤ m) (high : m < 378007)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known377879 primes377879 377879 rows377879 checked377879 m low high prime

private def known378007 : List ℕ := [142892315941, 142898364341, 142901388503, 142914997669, 142937681039, 142946754869, 142951291913, 142960366033, 142980028127]
private theorem primes378007 : known378007.Forall Nat.Prime :=
  ⟨p142892315941, p142898364341, p142901388503, p142914997669, p142937681039, p142946754869, p142951291913, p142960366033, p142980028127⟩

private def rows378007 : List Row :=
  [.composite 7, .composite 2, .composite 3, .composite 2, .witness 142892315941 7 7,
   .composite 2, .composite 43, .composite 2, .composite 3, .composite 2,
   .composite 61, .composite 2, .witness 142898364341 7 4, .composite 2, .composite 3,
   .composite 2, .witness 142901388503 4 5, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 107,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .witness 142914997669 5 4,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 257, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 41,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 73, .composite 2, .composite 3, .composite 2, .witness 142937681039 4 2,
   .composite 2, .composite 29, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .witness 142946754869 7 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 142951291913 2 4, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .witness 142960366033 2 7,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 31, .composite 2, .composite 181, .composite 2, .composite 3,
   .composite 2, .composite 103, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 109,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 142980028127 4 2, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 7, .composite 2]

private theorem checked378007 : adjacentBlockCheck known378007 378007 rows378007 = true := by decide +kernel
private theorem block378007 (m : ℕ) (low : 378007 ≤ m) (high : m < 378135)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known378007 primes378007 378007 rows378007 checked378007 m low high prime

private def known378135 : List ℕ := [142987590547, 142996666123, 142998178747, 143007254557, 143010279877, 143019355873, 143029945237, 143052637709, 143057176421, 143064741101, 143066254057, 143075331821]
private theorem primes378135 : known378135.Forall Nat.Prime :=
  ⟨p142987590547, p142996666123, p142998178747, p143007254557, p143010279877, p143019355873, p143029945237, p143052637709, p143057176421, p143064741101, p143066254057, p143075331821⟩

private def rows378135 : List Row :=
  [.composite 3, .composite 2, .witness 142987590547 10 7, .composite 2, .composite 61,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 142996666123 10 5,
   .composite 2, .witness 142998178747 10 2, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 143007254557 5 4, .composite 2,
   .composite 3, .composite 2, .witness 143010279877 5 4, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 79, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 143019355873 2 7,
   .composite 2, .composite 317, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 509, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .witness 143029945237 5 4, .composite 2,
   .composite 3, .composite 2, .composite 131, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 113, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 613, .composite 2, .witness 143052637709 7 4, .composite 2,
   .composite 3, .composite 2, .composite 179, .composite 2, .witness 143057176421 7 4,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 143064741101 7 4,
   .composite 2, .witness 143066254057 2 5, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .composite 37, .composite 2, .witness 143075331821 8 7, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2]

private theorem checked378135 : adjacentBlockCheck known378135 378135 rows378135 = true := by decide +kernel
private theorem block378135 (m : ℕ) (low : 378135 ≤ m) (high : m < 378263)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known378135 primes378135 378135 rows378135 checked378135 m low high prime

private def known378263 : List ℕ := [143087436181, 143093486693, 143098028081, 143102567351, 143123752049, 143150992601, 143157046313, 143170667597]
private theorem primes378263 : known378263.Forall Nat.Prime :=
  ⟨p143087436181, p143093486693, p143098028081, p143102567351, p143123752049, p143150992601, p143157046313, p143170667597⟩

private def rows378263 : List Row :=
  [.composite 293, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 143087436181 7 7, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 143093486693 17 8,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .witness 143098028081 2 4, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 143102567351 4 7, .composite 2, .composite 3, .composite 2,
   .composite 31, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 199, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 41,
   .composite 2, .composite 3, .composite 2, .composite 149, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .witness 143123752049 2 8,
   .composite 2, .composite 103, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 79, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 239,
   .composite 2, .composite 3, .composite 2, .composite 397, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 67, .composite 2, .composite 3, .composite 2,
   .witness 143150992601 2 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 71, .composite 2, .witness 143157046313 2 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .composite 367,
   .composite 2, .witness 143170667597 8 5, .composite 2, .composite 3, .composite 2,
   .composite 61, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2]

private theorem checked378263 : adjacentBlockCheck known378263 378263 rows378263 = true := by decide +kernel
private theorem block378263 (m : ℕ) (low : 378263 ≤ m) (high : m < 378391)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known378263 primes378263 378263 rows378263 checked378263 m low high prime

private def known378391 : List ℕ := [143187316781, 143191857647, 143216076713, 143223645599, 143234242199, 143237269849, 143256951037, 143264520983, 143269063061]
private theorem primes378391 : known378391.Forall Nat.Prime :=
  ⟨p143187316781, p143191857647, p143216076713, p143223645599, p143234242199, p143237269849, p143256951037, p143264520983, p143269063061⟩

private def rows378391 : List Row :=
  [.composite 13, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 47, .composite 2, .composite 3, .composite 2,
   .witness 143187316781 7 4, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .witness 143191857647 4 2, .composite 2, .composite 227, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 223, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .witness 143216076713 2 4, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 143223645599 4 2, .composite 2,
   .composite 337, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 263, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .witness 143234242199 4 7, .composite 2, .composite 3,
   .composite 2, .witness 143237269849 13 4, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 37, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 29, .composite 2,
   .composite 461, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 311, .composite 2, .composite 3, .composite 2,
   .composite 47, .composite 2, .witness 143256951037 5 4, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .witness 143264520983 4 5, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 143269063061 7 4, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 89, .composite 2]

private theorem checked378391 : adjacentBlockCheck known378391 378391 rows378391 = true := by decide +kernel
private theorem block378391 (m : ℕ) (low : 378391 ≤ m) (high : m < 378519)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known378391 primes378391 378391 rows378391 checked378391 m low high prime

private def known378519 : List ℕ := [143279661517, 143287231649, 143300859589, 143306916457, 143314487741, 143316001861, 143325087701, 143332659637, 143338717189, 143352346717, 143359919621]
private theorem primes378519 : known378519.Forall Nat.Prime :=
  ⟨p143279661517, p143287231649, p143300859589, p143306916457, p143314487741, p143316001861, p143325087701, p143332659637, p143338717189, p143352346717, p143359919621⟩

private def rows378519 : List Row :=
  [.composite 3, .composite 2, .composite 11, .composite 2, .witness 143279661517 5 4,
   .composite 2, .composite 3, .composite 2, .composite 157, .composite 2,
   .composite 43, .composite 2, .composite 3, .composite 2, .witness 143287231649 2 8,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 31, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .witness 143300859589 5 4, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .witness 143306916457 2 5, .composite 2, .composite 3, .composite 2, .composite 83,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 143314487741 7 4, .composite 2, .witness 143316001861 7 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 347, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 143325087701 8 7,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 167, .composite 2, .composite 3, .composite 2, .witness 143332659637 5 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .witness 143338717189 5 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 241, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 67, .composite 2,
   .witness 143352346717 5 8, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 143359919621 7 4, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 71,
   .composite 2, .composite 3, .composite 2]

private theorem checked378519 : adjacentBlockCheck known378519 378519 rows378519 = true := by decide +kernel
private theorem block378519 (m : ℕ) (low : 378519 ≤ m) (high : m < 378647)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known378519 primes378519 378519 rows378519 checked378519 m low high prime

private def known378647 : List ℕ := [143384152913, 143388696827, 143391726239, 143400814463, 143406873479, 143423535383, 143438685227, 143443229953, 143456865037, 143459895097]
private theorem primes378647 : known378647.Forall Nat.Prime :=
  ⟨p143384152913, p143388696827, p143391726239, p143400814463, p143406873479, p143423535383, p143438685227, p143443229953, p143456865037, p143459895097⟩

private def rows378647 : List Row :=
  [.composite 79, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 277, .composite 2, .witness 143384152913 2 4,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 143388696827 10 4, .composite 2, .composite 3, .composite 2, .witness 143391726239 4 2,
   .composite 2, .composite 107, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 143400814463 4 5, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .witness 143406873479 4 2,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 43,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .witness 143423535383 16 2, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 103,
   .composite 2, .witness 143438685227 10 4, .composite 2, .composite 3, .composite 2,
   .composite 467, .composite 2, .witness 143443229953 2 7, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 67,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 143456865037 5 4, .composite 2, .composite 3, .composite 2, .witness 143459895097 2 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 521, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .composite 47, .composite 2]

private theorem checked378647 : adjacentBlockCheck known378647 378647 rows378647 = true := by decide +kernel
private theorem block378647 (m : ℕ) (low : 378647 ≤ m) (high : m < 378775)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known378647 primes378647 378647 rows378647 checked378647 m low high prime

private def known378775 : List ℕ := [143473530829, 143484136841, 143496258097, 143502319427, 143505350029, 143506865149, 143541719117, 143552327687, 143559905441, 143565967723]
private theorem primes378775 : known378775.Forall Nat.Prime :=
  ⟨p143473530829, p143484136841, p143496258097, p143502319427, p143505350029, p143506865149, p143541719117, p143552327687, p143559905441, p143565967723⟩

private def rows378775 : List Row :=
  [.composite 5, .composite 2, .composite 3, .composite 2, .witness 143473530829 5 4,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 143484136841 2 4, .composite 2,
   .composite 3, .composite 2, .composite 73, .composite 2, .composite 41,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 143496258097 14 4,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 143502319427 10 4, .composite 2, .composite 3,
   .composite 2, .witness 143505350029 5 4, .composite 2, .witness 143506865149 7 7, .composite 2,
   .composite 3, .composite 2, .composite 29, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 59,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 457, .composite 2,
   .composite 3, .composite 2, .composite 439, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 227, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 143541719117 8 5,
   .composite 2, .composite 61, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 223, .composite 2, .composite 3,
   .composite 2, .composite 41, .composite 2, .witness 143552327687 4 2, .composite 2,
   .composite 3, .composite 2, .composite 107, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 143559905441 2 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 563,
   .composite 2, .witness 143565967723 10 5, .composite 2]

private theorem checked378775 : adjacentBlockCheck known378775 378775 rows378775 = true := by decide +kernel
private theorem block378775 (m : ℕ) (low : 378775 ≤ m) (high : m < 378903)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known378775 primes378775 378775 rows378775 checked378775 m low high prime

private def known378903 : List ℕ := [143579608373, 143587186997, 143596280809, 143602344581, 143605376183, 143615986273, 143623566509, 143638725829, 143646306047, 143647822037, 143650854167]
private theorem primes378903 : known378903.Forall Nat.Prime :=
  ⟨p143579608373, p143587186997, p143596280809, p143602344581, p143605376183, p143615986273, p143623566509, p143638725829, p143646306047, p143647822037, p143650854167⟩

private def rows378903 : List Row :=
  [.composite 3, .composite 2, .composite 5, .composite 2, .composite 149,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 143579608373 8 7, .composite 2, .composite 3, .composite 2,
   .composite 167, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 143587186997 8 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .witness 143596280809 13 8, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .witness 143602344581 7 4, .composite 2, .composite 3, .composite 2,
   .witness 143605376183 4 5, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 143615986273 14 8,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 143623566509 7 4,
   .composite 2, .composite 97, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 37, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 143638725829 7 7,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 53, .composite 2, .composite 3, .composite 2, .witness 143646306047 4 2,
   .composite 2, .witness 143647822037 8 5, .composite 2, .composite 3, .composite 2,
   .witness 143650854167 4 2, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 67, .composite 2, .composite 269, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2]

private theorem checked378903 : adjacentBlockCheck known378903 378903 rows378903 = true := by decide +kernel
private theorem block378903 (m : ℕ) (low : 378903 ≤ m) (high : m < 379031)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known378903 primes378903 378903 rows378903 checked378903 m low high prime

private def known379031 : List ℕ := [143666014273, 143670563513, 143696339327, 143702404553, 143706953567, 143714535313, 143719083793, 143734249121, 143741831669, 143752447589, 143760030629]
private theorem primes379031 : known379031.Forall Nat.Prime :=
  ⟨p143666014273, p143670563513, p143696339327, p143702404553, p143706953567, p143714535313, p143719083793, p143734249121, p143741831669, p143752447589, p143760030629⟩

private def rows379031 : List Row :=
  [.composite 19, .composite 2, .witness 143666014273 14 8, .composite 2, .composite 3,
   .composite 2, .composite 31, .composite 2, .witness 143670563513 2 4, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 89, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 83, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .witness 143696339327 4 2, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 137, .composite 2,
   .witness 143702404553 2 4, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 143706953567 4 2, .composite 2, .composite 3, .composite 2,
   .composite 233, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .witness 143714535313 11 4, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 143719083793 14 8, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .composite 367, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 79, .composite 2, .witness 143734249121 2 4, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 271, .composite 2,
   .composite 3, .composite 2, .witness 143741831669 7 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 37, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 143752447589 7 4, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 67, .composite 2, .composite 3,
   .composite 2, .witness 143760030629 7 4, .composite 2]

private theorem checked379031 : adjacentBlockCheck known379031 379031 rows379031 = true := by decide +kernel
private theorem block379031 (m : ℕ) (low : 379031 ≤ m) (high : m < 379159)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known379031 primes379031 379031 rows379031 checked379031 m low high prime

private def known379159 : List ℕ := [143764580347, 143775197317, 143782780949, 143784297697, 143791881593, 143797948787, 143848008527, 143851042721, 143855594027]
private theorem primes379159 : known379159.Forall Nat.Prime :=
  ⟨p143764580347, p143775197317, p143782780949, p143784297697, p143791881593, p143797948787, p143848008527, p143851042721, p143855594027⟩

private def rows379159 : List Row :=
  [.composite 11, .composite 2, .composite 3, .composite 2, .witness 143764580347 10 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 143775197317 5 4, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 143782780949 7 4, .composite 2,
   .witness 143784297697 2 5, .composite 2, .composite 3, .composite 2, .composite 59,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 143791881593 2 4, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 143797948787 10 4, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 37,
   .composite 2, .composite 3, .composite 2, .composite 43, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 89, .composite 2, .composite 601, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 61, .composite 2,
   .composite 3, .composite 2, .composite 541, .composite 2, .composite 47,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 251, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 347, .composite 2, .witness 143848008527 4 2,
   .composite 2, .composite 3, .composite 2, .witness 143851042721 2 4, .composite 2,
   .composite 79, .composite 2, .composite 3, .composite 2, .witness 143855594027 10 4,
   .composite 2, .composite 5, .composite 2]

private theorem checked379159 : adjacentBlockCheck known379159 379159 rows379159 = true := by decide +kernel
private theorem block379159 (m : ℕ) (low : 379159 ≤ m) (high : m < 379287)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known379159 primes379159 379159 rows379159 checked379159 m low high prime

private def known379287 : List ℕ := [143860145467, 143873800153, 143882903753, 143893524869, 143901111209, 143920837667, 143934495743, 143937530873, 143942083583, 143943600961]
private theorem primes379287 : known379287.Forall Nat.Prime :=
  ⟨p143860145467, p143873800153, p143882903753, p143893524869, p143901111209, p143920837667, p143934495743, p143937530873, p143942083583, p143943600961⟩

private def rows379287 : List Row :=
  [.composite 3, .composite 2, .witness 143860145467 10 2, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 43, .composite 2, .composite 3, .composite 2,
   .witness 143873800153 11 4, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 143882903753 2 4, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 139,
   .composite 2, .witness 143893524869 7 4, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .witness 143901111209 2 8, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 29, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 37,
   .composite 2, .composite 349, .composite 2, .composite 3, .composite 2,
   .composite 97, .composite 2, .witness 143920837667 10 8, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 73,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 143934495743 4 5, .composite 2, .composite 3, .composite 2, .witness 143937530873 2 4,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 143942083583 4 5, .composite 2, .witness 143943600961 13 4, .composite 2, .composite 3,
   .composite 2, .composite 461, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 31, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2]

private theorem checked379287 : adjacentBlockCheck known379287 379287 rows379287 = true := by decide +kernel
private theorem block379287 (m : ℕ) (low : 379287 ≤ m) (high : m < 379415)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known379287 primes379287 379287 rows379287 checked379287 m low high prime

private def known379415 : List ℕ := [143957259869, 143969401481, 143973954337, 143975472457, 143983059797, 143989132669, 144019490981, 144021008821, 144030117157, 144043779907, 144051370627]
private theorem primes379415 : known379415.Forall Nat.Prime :=
  ⟨p143957259869, p143969401481, p143973954337, p143975472457, p143983059797, p143989132669, p144019490981, p144021008821, p144030117157, p144043779907, p144051370627⟩

private def rows379415 : List Row :=
  [.composite 5, .composite 2, .witness 143957259869 7 4, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 53, .composite 2, .composite 59,
   .composite 2, .composite 3, .composite 2, .witness 143969401481 2 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 143973954337 14 4,
   .composite 2, .witness 143975472457 2 5, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 613, .composite 2, .composite 3,
   .composite 2, .witness 143983059797 17 4, .composite 2, .composite 229, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .witness 143989132669 5 4,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 157,
   .composite 2, .composite 31, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 61, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 199, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 144019490981 7 4,
   .composite 2, .witness 144021008821 7 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 131, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .witness 144030117157 5 4, .composite 2,
   .composite 3, .composite 2, .composite 191, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 107,
   .composite 2, .witness 144043779907 10 2, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 41, .composite 2, .composite 3,
   .composite 2, .witness 144051370627 10 2, .composite 2]

private theorem checked379415 : adjacentBlockCheck known379415 379415 rows379415 = true := by decide +kernel
private theorem block379415 (m : ℕ) (low : 379415 ≤ m) (high : m < 379543)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known379415 primes379415 379415 rows379415 checked379415 m low high prime

private def known379543 : List ℕ := [144057443213, 144074144029, 144075662327, 144080217221, 144093882397, 144101473921, 144121214663, 144133362817, 144143993561, 144147030877]
private theorem primes379543 : known379543.Forall Nat.Prime :=
  ⟨p144057443213, p144074144029, p144075662327, p144080217221, p144093882397, p144101473921, p144121214663, p144133362817, p144143993561, p144147030877⟩

private def rows379543 : List Row :=
  [.composite 491, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 144057443213 8 7, .composite 2, .composite 3, .composite 2,
   .composite 383, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 113,
   .composite 2, .composite 3, .composite 2, .witness 144074144029 5 4, .composite 2,
   .witness 144075662327 4 2, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .witness 144080217221 7 4, .composite 2, .composite 3, .composite 2,
   .composite 37, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 167, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 144093882397 5 4,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 144101473921 11 8,
   .composite 2, .composite 139, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 41, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 144121214663 4 5, .composite 2, .composite 3, .composite 2, .composite 71,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 144133362817 14 4, .composite 2, .composite 443, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 31,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .witness 144143993561 2 4, .composite 2, .composite 3, .composite 2, .witness 144147030877 5 4,
   .composite 2, .composite 313, .composite 2]

private theorem checked379543 : adjacentBlockCheck known379543 379543 rows379543 = true := by decide +kernel
private theorem block379543 (m : ℕ) (low : 379543 ≤ m) (high : m < 379671)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known379543 primes379543 379543 rows379543 checked379543 m low high prime

private def known379671 : List ℕ := [144156143029, 144157661699, 144166774247, 144171330581, 144174368029, 144188037797, 144189556507, 144192594361, 144210821981, 144230569667, 144238165361]
private theorem primes379671 : known379671.Forall Nat.Prime :=
  ⟨p144156143029, p144157661699, p144166774247, p144171330581, p144174368029, p144188037797, p144189556507, p144192594361, p144210821981, p144230569667, p144238165361⟩

private def rows379671 : List Row :=
  [.composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 144156143029 5 4, .composite 2,
   .witness 144157661699 10 4, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .witness 144166774247 4 2, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .witness 144171330581 7 4, .composite 2,
   .composite 3, .composite 2, .witness 144174368029 7 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 431, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .witness 144188037797 8 5, .composite 2, .witness 144189556507 10 7, .composite 2, .composite 3,
   .composite 2, .witness 144192594361 2 7, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 43, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 499, .composite 2,
   .composite 433, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 401, .composite 2, .composite 3, .composite 2,
   .witness 144210821981 7 4, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 307, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 144230569667 10 4, .composite 2, .composite 3, .composite 2,
   .composite 31, .composite 2, .composite 41, .composite 2, .composite 3,
   .composite 2, .witness 144238165361 2 4, .composite 2, .composite 587, .composite 2,
   .composite 3, .composite 2, .composite 113, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked379671 : adjacentBlockCheck known379671 379671 rows379671 = true := by decide +kernel
private theorem block379671 (m : ℕ) (low : 379671 ≤ m) (high : m < 379799)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known379671 primes379671 379671 rows379671 checked379671 m low high prime

private def known379799 : List ℕ := [144256395709, 144260950453, 144276146491, 144285262633, 144288301607, 144292859827, 144306535103, 144315652301, 144326289407, 144330848261, 144333887557]
private theorem primes379799 : known379799.Forall Nat.Prime :=
  ⟨p144256395709, p144260950453, p144276146491, p144285262633, p144288301607, p144292859827, p144306535103, p144315652301, p144326289407, p144330848261, p144333887557⟩

private def rows379799 : List Row :=
  [.composite 7, .composite 2, .composite 149, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 47, .composite 2,
   .composite 3, .composite 2, .witness 144256395709 5 4, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 144260950453 7 10, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 67,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 144276146491 10 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 31,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .witness 144285262633 2 7, .composite 2, .composite 3, .composite 2, .witness 144288301607 4 2,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 144292859827 10 2, .composite 2, .composite 101, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 29, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .witness 144306535103 4 5, .composite 2,
   .composite 37, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 144315652301 7 4, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 47, .composite 2, .witness 144326289407 4 2,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .witness 144330848261 7 4, .composite 2, .composite 3, .composite 2, .witness 144333887557 5 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 181, .composite 2, .composite 71, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2]

private theorem checked379799 : adjacentBlockCheck known379799 379799 rows379799 = true := by decide +kernel
private theorem block379799 (m : ℕ) (low : 379799 ≤ m) (high : m < 379927)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known379799 primes379799 379799 rows379799 checked379799 m low high prime

private def known379927 : List ℕ := [144344525161, 144347564759, 144371881189, 144384040387, 144394680047, 144397719931, 144399239989, 144431161153, 144435722113]
private theorem primes379927 : known379927.Forall Nat.Prime :=
  ⟨p144344525161, p144347564759, p144371881189, p144384040387, p144394680047, p144397719931, p144399239989, p144431161153, p144435722113⟩

private def rows379927 : List Row :=
  [.witness 144344525161 2 7, .composite 2, .composite 3, .composite 2, .witness 144347564759 4 2,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 97, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 53, .composite 2, .composite 3, .composite 2, .composite 409,
   .composite 2, .witness 144371881189 7 7, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 61, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 144384040387 10 2, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .composite 43,
   .composite 2, .witness 144394680047 4 2, .composite 2, .composite 3, .composite 2,
   .witness 144397719931 10 5, .composite 2, .witness 144399239989 5 4, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 211,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 293,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 37, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 419, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .witness 144431161153 11 8,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 144435722113 11 4, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 389, .composite 2]

private theorem checked379927 : adjacentBlockCheck known379927 379927 rows379927 = true := by decide +kernel
private theorem block379927 (m : ℕ) (low : 379927 ≤ m) (high : m < 380055)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known379927 primes379927 379927 rows379927 checked379927 m low high prime

private def known380055 : List ℕ := [144444843479, 144453965039, 144488933681, 144498056579, 144499577141, 144507179879, 144511741597, 144536072033]
private theorem primes380055 : known380055.Forall Nat.Prime :=
  ⟨p144444843479, p144453965039, p144488933681, p144498056579, p144499577141, p144507179879, p144511741597, p144536072033⟩

private def rows380055 : List Row :=
  [.composite 3, .composite 2, .composite 19, .composite 2, .witness 144444843479 4 2,
   .composite 2, .composite 3, .composite 2, .composite 53, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .witness 144453965039 4 2, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 43, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 373, .composite 2, .composite 47,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 149,
   .composite 2, .composite 37, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 41, .composite 2, .composite 593, .composite 2,
   .composite 3, .composite 2, .witness 144488933681 2 4, .composite 2, .composite 89,
   .composite 2, .composite 3, .composite 2, .composite 463, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 144498056579 10 4,
   .composite 2, .witness 144499577141 7 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .witness 144507179879 4 2, .composite 2, .composite 97, .composite 2,
   .composite 3, .composite 2, .witness 144511741597 5 4, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 31, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 29, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 103, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 144536072033 2 4,
   .composite 2, .composite 3, .composite 2]

private theorem checked380055 : adjacentBlockCheck known380055 380055 rows380055 = true := by decide +kernel
private theorem block380055 (m : ℕ) (low : 380055 ≤ m) (high : m < 380183)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known380055 primes380055 380055 rows380055 checked380055 m low high prime

private def known380183 : List ℕ := [144543675719, 144549758747, 144552800339, 144554321183, 144557362823, 144575613317, 144590822939, 144602991227, 144604512341, 144618202361, 144621244657, 144627329347, 144634935041]
private theorem primes380183 : known380183.Forall Nat.Prime :=
  ⟨p144543675719, p144549758747, p144552800339, p144554321183, p144557362823, p144575613317, p144590822939, p144602991227, p144604512341, p144618202361, p144621244657, p144627329347, p144634935041⟩

private def rows380183 : List Row :=
  [.composite 47, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 144543675719 4 2, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 144549758747 10 4,
   .composite 2, .composite 3, .composite 2, .witness 144552800339 10 4, .composite 2,
   .witness 144554321183 4 5, .composite 2, .composite 3, .composite 2, .witness 144557362823 4 5,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 523, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 79,
   .composite 2, .composite 3, .composite 2, .witness 144575613317 8 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 577, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 37, .composite 2, .witness 144590822939 10 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 73,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .witness 144602991227 10 4,
   .composite 2, .witness 144604512341 7 4, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 163, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 144618202361 2 4,
   .composite 2, .composite 3, .composite 2, .witness 144621244657 2 5, .composite 2,
   .composite 131, .composite 2, .composite 3, .composite 2, .composite 89,
   .composite 2, .witness 144627329347 10 2, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 144634935041 2 8, .composite 2]

private theorem checked380183 : adjacentBlockCheck known380183 380183 rows380183 = true := by decide +kernel
private theorem block380183 (m : ℕ) (low : 380183 ≤ m) (high : m < 380311)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known380183 primes380183 380183 rows380183 checked380183 m low high prime

private def known380311 : List ℕ := [144636456677, 144648626917, 144650148163, 144653182969, 144676011749, 144686662121, 144691226663, 144717093827, 144721658489]
private theorem primes380311 : known380311.Forall Nat.Prime :=
  ⟨p144636456677, p144648626917, p144650148163, p144653182969, p144676011749, p144686662121, p144691226663, p144717093827, p144721658489⟩

private def rows380311 : List Row :=
  [.witness 144636456677 8 5, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 277, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .witness 144648626917 5 4, .composite 2, .witness 144650148163 10 5, .composite 2,
   .composite 3, .composite 2, .witness 144653182969 2 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 31, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .composite 311, .composite 2, .composite 3,
   .composite 2, .composite 41, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 144676011749 7 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 47, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 144686662121 2 4, .composite 2, .composite 3, .composite 2,
   .composite 53, .composite 2, .witness 144691226663 4 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 83, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 197, .composite 2, .composite 3, .composite 2,
   .composite 157, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .witness 144717093827 10 4, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .witness 144721658489 2 8, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 557, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 19, .composite 2]

private theorem checked380311 : adjacentBlockCheck known380311 380311 rows380311 = true := by decide +kernel
private theorem block380311 (m : ℕ) (low : 380311 ≤ m) (high : m < 380439)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known380311 primes380311 380311 rows380311 checked380311 m low high prime

private def known380439 : List ℕ := [144735354241, 144739919789, 144744484987, 144749050657, 144750572467, 144767313211, 144782532481, 144805357157, 144823630223, 144828196801]
private theorem primes380439 : known380439.Forall Nat.Prime :=
  ⟨p144735354241, p144739919789, p144744484987, p144749050657, p144750572467, p144767313211, p144782532481, p144805357157, p144823630223, p144828196801⟩

private def rows380439 : List Row :=
  [.composite 3, .composite 2, .witness 144735354241 13 4, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 144739919789 7 4, .composite 2,
   .composite 137, .composite 2, .composite 3, .composite 2, .witness 144744484987 10 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 144749050657 2 5, .composite 2, .witness 144750572467 10 2, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 101, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 337,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .witness 144767313211 10 5,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .composite 59, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .witness 144782532481 11 8,
   .composite 2, .composite 3, .composite 2, .composite 43, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 109, .composite 2, .composite 41, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 97, .composite 2, .witness 144805357157 20 7,
   .composite 2, .composite 3, .composite 2, .composite 443, .composite 2,
   .composite 241, .composite 2, .composite 3, .composite 2, .composite 79,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 144823630223 4 5, .composite 2,
   .composite 3, .composite 2, .composite 263, .composite 2, .witness 144828196801 2 7,
   .composite 2, .composite 3, .composite 2]

private theorem checked380439 : adjacentBlockCheck known380439 380439 rows380439 = true := by decide +kernel
private theorem block380439 (m : ℕ) (low : 380439 ≤ m) (high : m < 380567)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known380439 primes380439 380439 rows380439 checked380439 m low high prime

private def known380567 : List ℕ := [144849509093, 144872345633, 144873868121, 144878435633, 144887570827, 144895183747, 144899751637]
private theorem primes380567 : known380567.Forall Nat.Prime :=
  ⟨p144849509093, p144872345633, p144873868121, p144878435633, p144887570827, p144895183747, p144899751637⟩

private def rows380567 : List Row :=
  [.composite 11, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 431, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 31, .composite 2, .composite 3, .composite 2, .witness 144849509093 8 7,
   .composite 2, .composite 43, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 107, .composite 2, .composite 3,
   .composite 2, .composite 41, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 59, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 257, .composite 2, .composite 3, .composite 2, .witness 144872345633 2 4,
   .composite 2, .witness 144873868121 2 4, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .witness 144878435633 2 4, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 144887570827 10 2,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .witness 144895183747 10 2,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 144899751637 5 4, .composite 2, .composite 347, .composite 2, .composite 3,
   .composite 2, .composite 191, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 101, .composite 2, .composite 151,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 29, .composite 2, .composite 3, .composite 2,
   .composite 199, .composite 2, .composite 617, .composite 2, .composite 3,
   .composite 2, .composite 37, .composite 2]

private theorem checked380567 : adjacentBlockCheck known380567 380567 rows380567 = true := by decide +kernel
private theorem block380567 (m : ℕ) (low : 380567 ≤ m) (high : m < 380695)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known380567 primes380567 380567 rows380567 checked380567 m low high prime

private def known380695 : List ℕ := [144937819661, 144942388181, 144954571057, 144972846829, 144991123559, 145006354769, 145010924801, 145023110737]
private theorem primes380695 : known380695.Forall Nat.Prime :=
  ⟨p144937819661, p144942388181, p144954571057, p144972846829, p144991123559, p145006354769, p145010924801, p145023110737⟩

private def rows380695 : List Row :=
  [.composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 61, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 144937819661 8 7, .composite 2, .composite 3,
   .composite 2, .composite 31, .composite 2, .witness 144942388181 8 7, .composite 2,
   .composite 3, .composite 2, .composite 317, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 144954571057 14 4,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 47, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .witness 144972846829 7 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 349,
   .composite 2, .composite 67, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 37, .composite 2, .composite 3,
   .composite 2, .composite 503, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .witness 144991123559 4 7, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 193,
   .composite 2, .composite 103, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 145006354769 2 8, .composite 2, .composite 3,
   .composite 2, .composite 197, .composite 2, .witness 145010924801 2 4, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 107, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 145023110737 2 5,
   .composite 2, .composite 7, .composite 2]

private theorem checked380695 : adjacentBlockCheck known380695 380695 rows380695 = true := by decide +kernel
private theorem block380695 (m : ℕ) (low : 380695 ≤ m) (high : m < 380823)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known380695 primes380695 380695 rows380695 checked380695 m low high prime

private def known380823 : List ℕ := [145036820347, 145038343753, 145041390629, 145059671249, 145061194921, 145068812579, 145070335981, 145091666059, 145097760887, 145106903033]
private theorem primes380823 : known380823.Forall Nat.Prime :=
  ⟨p145036820347, p145038343753, p145041390629, p145059671249, p145061194921, p145068812579, p145070335981, p145091666059, p145097760887, p145106903033⟩

private def rows380823 : List Row :=
  [.composite 3, .composite 2, .composite 5, .composite 2, .composite 229,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 373, .composite 2, .composite 3, .composite 2, .witness 145036820347 10 7,
   .composite 2, .witness 145038343753 2 7, .composite 2, .composite 3, .composite 2,
   .witness 145041390629 7 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 145059671249 2 8,
   .composite 2, .witness 145061194921 13 4, .composite 2, .composite 3, .composite 2,
   .composite 127, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 145068812579 10 4, .composite 2, .witness 145070335981 7 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 359, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 145091666059 10 7, .composite 2, .composite 53, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 145097760887 4 2,
   .composite 2, .composite 3, .composite 2, .composite 313, .composite 2,
   .composite 113, .composite 2, .composite 3, .composite 2, .composite 167,
   .composite 2, .witness 145106903033 2 4, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2]

private theorem checked380823 : adjacentBlockCheck known380823 380823 rows380823 = true := by decide +kernel
private theorem block380823 (m : ℕ) (low : 380823 ≤ m) (high : m < 380951)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known380823 primes380823 380823 rows380823 checked380823 m low high prime

theorem group376855 (m : ℕ) (low : 376855 ≤ m) (high : m < 380951)
    (prime : m.Prime) : AdjacentRepresented m := by
  by_cases h378903 : m < 378903
  ·
    by_cases h377879 : m < 377879
    ·
      by_cases h377367 : m < 377367
      ·
        by_cases h377111 : m < 377111
        ·
          by_cases h376983 : m < 376983
          ·
            exact block376855 m low h376983 prime
          ·
            exact block376983 m (Nat.le_of_not_gt h376983) h377111 prime
        ·
          by_cases h377239 : m < 377239
          ·
            exact block377111 m (Nat.le_of_not_gt h377111) h377239 prime
          ·
            exact block377239 m (Nat.le_of_not_gt h377239) h377367 prime
      ·
        by_cases h377623 : m < 377623
        ·
          by_cases h377495 : m < 377495
          ·
            exact block377367 m (Nat.le_of_not_gt h377367) h377495 prime
          ·
            exact block377495 m (Nat.le_of_not_gt h377495) h377623 prime
        ·
          by_cases h377751 : m < 377751
          ·
            exact block377623 m (Nat.le_of_not_gt h377623) h377751 prime
          ·
            exact block377751 m (Nat.le_of_not_gt h377751) h377879 prime
    ·
      by_cases h378391 : m < 378391
      ·
        by_cases h378135 : m < 378135
        ·
          by_cases h378007 : m < 378007
          ·
            exact block377879 m (Nat.le_of_not_gt h377879) h378007 prime
          ·
            exact block378007 m (Nat.le_of_not_gt h378007) h378135 prime
        ·
          by_cases h378263 : m < 378263
          ·
            exact block378135 m (Nat.le_of_not_gt h378135) h378263 prime
          ·
            exact block378263 m (Nat.le_of_not_gt h378263) h378391 prime
      ·
        by_cases h378647 : m < 378647
        ·
          by_cases h378519 : m < 378519
          ·
            exact block378391 m (Nat.le_of_not_gt h378391) h378519 prime
          ·
            exact block378519 m (Nat.le_of_not_gt h378519) h378647 prime
        ·
          by_cases h378775 : m < 378775
          ·
            exact block378647 m (Nat.le_of_not_gt h378647) h378775 prime
          ·
            exact block378775 m (Nat.le_of_not_gt h378775) h378903 prime
  ·
    by_cases h379927 : m < 379927
    ·
      by_cases h379415 : m < 379415
      ·
        by_cases h379159 : m < 379159
        ·
          by_cases h379031 : m < 379031
          ·
            exact block378903 m (Nat.le_of_not_gt h378903) h379031 prime
          ·
            exact block379031 m (Nat.le_of_not_gt h379031) h379159 prime
        ·
          by_cases h379287 : m < 379287
          ·
            exact block379159 m (Nat.le_of_not_gt h379159) h379287 prime
          ·
            exact block379287 m (Nat.le_of_not_gt h379287) h379415 prime
      ·
        by_cases h379671 : m < 379671
        ·
          by_cases h379543 : m < 379543
          ·
            exact block379415 m (Nat.le_of_not_gt h379415) h379543 prime
          ·
            exact block379543 m (Nat.le_of_not_gt h379543) h379671 prime
        ·
          by_cases h379799 : m < 379799
          ·
            exact block379671 m (Nat.le_of_not_gt h379671) h379799 prime
          ·
            exact block379799 m (Nat.le_of_not_gt h379799) h379927 prime
    ·
      by_cases h380439 : m < 380439
      ·
        by_cases h380183 : m < 380183
        ·
          by_cases h380055 : m < 380055
          ·
            exact block379927 m (Nat.le_of_not_gt h379927) h380055 prime
          ·
            exact block380055 m (Nat.le_of_not_gt h380055) h380183 prime
        ·
          by_cases h380311 : m < 380311
          ·
            exact block380183 m (Nat.le_of_not_gt h380183) h380311 prime
          ·
            exact block380311 m (Nat.le_of_not_gt h380311) h380439 prime
      ·
        by_cases h380695 : m < 380695
        ·
          by_cases h380567 : m < 380567
          ·
            exact block380439 m (Nat.le_of_not_gt h380439) h380567 prime
          ·
            exact block380567 m (Nat.le_of_not_gt h380567) h380695 prime
        ·
          by_cases h380823 : m < 380823
          ·
            exact block380695 m (Nat.le_of_not_gt h380695) h380823 prime
          ·
            exact block380823 m (Nat.le_of_not_gt h380823) high prime


end AdjacentData
end SunA154258.SquareCertificate
