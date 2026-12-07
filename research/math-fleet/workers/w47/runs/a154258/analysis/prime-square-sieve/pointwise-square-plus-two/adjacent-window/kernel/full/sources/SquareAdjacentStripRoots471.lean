import AdjacentCertificate
import SquareAdjacentStripPrimesD02S128
import SquareAdjacentStripPrimesD03S205
import SquareAdjacentStripPrimesD04S135
import SquareAdjacentStripPrimesD04S136
import SquareAdjacentStripPrimesD05S050
import SquareAdjacentStripPrimesD06S013
import SquareAdjacentStripPrimesD07S002
import SquareAdjacentStripPrimesD08S000
import SquareAdjacentStripPrimesD09S000

namespace SunA154258.SquareCertificate
namespace AdjacentData

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private def known1929239 : List ℕ := [3722009420957, 3722086591429, 3722148328189, 3722156045501, 3722225500229, 3722240934697, 3722310390061, 3722318107549, 3722387563793]
private theorem primes1929239 : known1929239.Forall Nat.Prime :=
  ⟨p3722009420957, p3722086591429, p3722148328189, p3722156045501, p3722225500229, p3722240934697, p3722310390061, p3722318107549, p3722387563793⟩

private def rows1929239 : List Row :=
  [.composite 13, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 61, .composite 2,
   .composite 3, .composite 2, .witness 3722009420957 8 5, .composite 2, .composite 53,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 79, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 547, .composite 2, .witness 3722086591429 5 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 43, .composite 2, .composite 29,
   .composite 2, .composite 3, .composite 2, .witness 3722148328189 7 7, .composite 2,
   .witness 3722156045501 7 4, .composite 2, .composite 3, .composite 2, .composite 103,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 257, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3722225500229 7 4, .composite 2,
   .composite 3, .composite 2, .witness 3722240934697 2 5, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3722310390061 7 7, .composite 2, .witness 3722318107549 5 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 41, .composite 2,
   .composite 3, .composite 2, .composite 29, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 3722387563793 2 4, .composite 2, .composite 3, .composite 2, .composite 449,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 53, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2]

private theorem checked1929239 : adjacentBlockCheck known1929239 1929239 rows1929239 = true := by decide +kernel
private theorem block1929239 (m : ℕ) (low : 1929239 ≤ m) (high : m < 1929367)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1929239 primes1929239 1929239 rows1929239 checked1929239 m low high prime

private def known1929367 : List ℕ := [3722611371641, 3722634524381, 3722781161389, 3722842904063, 3722896929359]
private theorem primes1929367 : known1929367.Forall Nat.Prime :=
  ⟨p3722611371641, p3722634524381, p3722781161389, p3722842904063, p3722896929359⟩

private def rows1929367 : List Row :=
  [.composite 11, .composite 2, .composite 3, .composite 2, .composite 137,
   .composite 2, .composite 157, .composite 2, .composite 3, .composite 2,
   .composite 971, .composite 2, .composite 599, .composite 2, .composite 3,
   .composite 2, .composite 1301, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 827,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 47, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 3722611371641 2 4, .composite 2, .composite 31, .composite 2, .composite 3,
   .composite 2, .witness 3722634524381 8 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 41, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 97, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 251, .composite 2, .composite 37, .composite 2, .composite 3,
   .composite 2, .composite 421, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .witness 3722781161389 5 4,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .composite 1129,
   .composite 2, .composite 73, .composite 2, .composite 3, .composite 2,
   .witness 3722842904063 4 5, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 569, .composite 2, .witness 3722896929359 4 2,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 47,
   .composite 2, .composite 23, .composite 2]

private theorem checked1929367 : adjacentBlockCheck known1929367 1929367 rows1929367 = true := by decide +kernel
private theorem block1929367 (m : ℕ) (low : 1929367 ≤ m) (high : m < 1929495)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1929367 primes1929367 1929367 rows1929367 checked1929367 m low high prime

private def known1929495 : List ℕ := [3722958673001, 3722981827007, 3723004981019, 3723059006857, 3723074443703, 3723128470673, 3723174778823, 3723197934457, 3723213370967, 3723236525759, 3723282834889, 3723313708469, 3723360019199, 3723383174353, 3723398610649, 3723421766593]
private theorem primes1929495 : known1929495.Forall Nat.Prime :=
  ⟨p3722958673001, p3722981827007, p3723004981019, p3723059006857, p3723074443703, p3723128470673, p3723174778823, p3723197934457, p3723213370967, p3723236525759, p3723282834889, p3723313708469, p3723360019199, p3723383174353, p3723398610649, p3723421766593⟩

private def rows1929495 : List Row :=
  [.composite 3, .composite 2, .witness 3722958673001 2 4, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .witness 3722981827007 4 2, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3723004981019 10 4,
   .composite 2, .composite 127, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .witness 3723059006857 13 8, .composite 2,
   .composite 3, .composite 2, .witness 3723074443703 4 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 31, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .witness 3723128470673 2 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 1277, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .witness 3723174778823 16 2, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 3723197934457 2 5,
   .composite 2, .composite 3, .composite 2, .witness 3723213370967 4 2, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3723236525759 4 2,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .witness 3723282834889 13 8, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .witness 3723313708469 7 8,
   .composite 2, .composite 3, .composite 2, .composite 757, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 3723360019199 4 2, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3723383174353 11 4, .composite 2, .composite 3,
   .composite 2, .witness 3723398610649 13 8, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 3723421766593 11 4, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2]

private theorem checked1929495 : adjacentBlockCheck known1929495 1929495 rows1929495 = true := by decide +kernel
private theorem block1929495 (m : ℕ) (low : 1929495 ≤ m) (high : m < 1929623)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1929495 primes1929495 1929495 rows1929495 checked1929495 m low high prime

private def known1929623 : List ℕ := [3723498951743, 3723537544547, 3723545263189, 3723630168233, 3723707355427, 3723861732359, 3723931202993]
private theorem primes1929623 : known1929623.Forall Nat.Prime :=
  ⟨p3723498951743, p3723537544547, p3723545263189, p3723630168233, p3723707355427, p3723861732359, p3723931202993⟩

private def rows1929623 : List Row :=
  [.composite 1097, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3723498951743 4 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 643, .composite 2, .composite 3, .composite 2, .witness 3723537544547 10 4,
   .composite 2, .witness 3723545263189 5 4, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 37, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 67,
   .composite 2, .composite 3, .composite 2, .witness 3723630168233 2 4, .composite 2,
   .composite 191, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 47, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .witness 3723707355427 10 2, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 113, .composite 2,
   .composite 199, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 71, .composite 2, .composite 3, .composite 2,
   .composite 59, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 227,
   .composite 2, .composite 3, .composite 2, .witness 3723861732359 4 2, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 139,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 1303, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3723931202993 2 4, .composite 2]

private theorem checked1929623 : adjacentBlockCheck known1929623 1929623 rows1929623 = true := by decide +kernel
private theorem block1929623 (m : ℕ) (low : 1929623 ≤ m) (high : m < 1929751)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1929623 primes1929623 1929623 rows1929623 checked1929623 m low high prime

private def known1929751 : List ℕ := [3723938921957, 3724046988839, 3724101022847, 3724139618713, 3724209091963, 3724232249867, 3724278565901, 3724286285227, 3724309443313, 3724394357107, 3724402076453, 3724425234601]
private theorem primes1929751 : known1929751.Forall Nat.Prime :=
  ⟨p3723938921957, p3724046988839, p3724101022847, p3724139618713, p3724209091963, p3724232249867, p3724278565901, p3724286285227, p3724309443313, p3724394357107, p3724402076453, p3724425234601⟩

private def rows1929751 : List Row :=
  [.witness 3723938921957 8 5, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 163, .composite 2, .composite 3, .composite 2,
   .composite 131, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3724046988839 4 2, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 89, .composite 2, .composite 3, .composite 2,
   .composite 271, .composite 2, .witness 3724101022847 4 2, .composite 2, .composite 3,
   .composite 2, .composite 43, .composite 2, .composite 179, .composite 2,
   .composite 3, .composite 2, .witness 3724139618713 11 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 397, .composite 2, .composite 3, .composite 2,
   .witness 3724209091963 10 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 3724232249867 10 4, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 83, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3724278565901 7 4, .composite 2,
   .witness 3724286285227 10 2, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3724309443313 11 4, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 701, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 277, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3724394357107 10 2, .composite 2,
   .witness 3724402076453 8 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3724425234601 11 8, .composite 2]

private theorem checked1929751 : adjacentBlockCheck known1929751 1929751 rows1929751 = true := by decide +kernel
private theorem block1929751 (m : ℕ) (low : 1929751 ≤ m) (high : m < 1929879)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1929751 primes1929751 1929751 rows1929751 checked1929751 m low high prime

private def known1929879 : List ℕ := [3724510150189, 3724564187549, 3724602785921, 3724625944801, 3724679983247, 3724695422587, 3724788060673, 3724795772807]
private theorem primes1929879 : known1929879.Forall Nat.Prime :=
  ⟨p3724510150189, p3724564187549, p3724602785921, p3724625944801, p3724679983247, p3724695422587, p3724788060673, p3724795772807⟩

private def rows1929879 : List Row :=
  [.composite 3, .composite 2, .composite 433, .composite 2, .composite 37,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3724510150189 5 4, .composite 2, .composite 73, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 41, .composite 2, .witness 3724564187549 7 4,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 137, .composite 2, .composite 3, .composite 2, .witness 3724602785921 2 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3724625944801 13 4, .composite 2, .composite 151, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 383, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .witness 3724679983247 4 2,
   .composite 2, .composite 3, .composite 2, .witness 3724695422587 10 7, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .witness 3724788060673 2 7, .composite 2, .witness 3724795772807 4 11,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 733, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 149, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 181,
   .composite 2, .composite 3, .composite 2]

private theorem checked1929879 : adjacentBlockCheck known1929879 1929879 rows1929879 = true := by decide +kernel
private theorem block1929879 (m : ℕ) (low : 1929879 ≤ m) (high : m < 1930007)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1929879 primes1929879 1929879 rows1929879 checked1929879 m low high prime

private def known1930007 : List ℕ := [3724981060429, 3725065981841, 3725120023187, 3725181785159, 3725204946187, 3725212666537, 3725235827399, 3725282149349, 3725413397611]
private theorem primes1930007 : known1930007.Forall Nat.Prime :=
  ⟨p3724981060429, p3725065981841, p3725120023187, p3725181785159, p3725204946187, p3725212666537, p3725235827399, p3725282149349, p3725413397611⟩

private def rows1930007 : List Row :=
  [.composite 1201, .composite 2, .composite 97, .composite 2, .composite 3,
   .composite 2, .composite 401, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 3724981060429 5 4,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 37,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 29, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .witness 3725065981841 2 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 641,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3725120023187 10 4, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 109, .composite 2, .composite 3, .composite 2,
   .composite 59, .composite 2, .composite 67, .composite 2, .composite 3,
   .composite 2, .witness 3725181785159 4 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3725204946187 10 2, .composite 2, .witness 3725212666537 2 5,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3725235827399 4 7, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .witness 3725282149349 7 8, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 307, .composite 2, .composite 467,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 491,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 677, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .witness 3725413397611 10 5, .composite 2]

private theorem checked1930007 : adjacentBlockCheck known1930007 1930007 rows1930007 = true := by decide +kernel
private theorem block1930007 (m : ℕ) (low : 1930007 ≤ m) (high : m < 1930135)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1930007 primes1930007 1930007 rows1930007 checked1930007 m low high prime

private def known1930135 : List ℕ := [3725436559259, 3725467441583, 3725583251321, 3725668179433, 3725745387521, 3725814875641, 3725861201617, 3725899806913, 3725907528043]
private theorem primes1930135 : known1930135.Forall Nat.Prime :=
  ⟨p3725436559259, p3725467441583, p3725583251321, p3725668179433, p3725745387521, p3725814875641, p3725861201617, p3725899806913, p3725907528043⟩

private def rows1930135 : List Row :=
  [.composite 5, .composite 2, .composite 3, .composite 2, .witness 3725436559259 10 4,
   .composite 2, .composite 43, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3725467441583 4 5, .composite 2, .composite 3,
   .composite 2, .composite 443, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 41, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 241,
   .composite 2, .composite 821, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3725583251321 2 4, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 281,
   .composite 2, .composite 3, .composite 2, .composite 73, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3725668179433 2 7,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 53, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .composite 317, .composite 2,
   .composite 3, .composite 2, .composite 1009, .composite 2, .witness 3725745387521 2 8,
   .composite 2, .composite 3, .composite 2, .composite 61, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3725814875641 11 8, .composite 2, .composite 3,
   .composite 2, .composite 229, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .witness 3725861201617 14 4,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3725899806913 2 7,
   .composite 2, .witness 3725907528043 10 5, .composite 2]

private theorem checked1930135 : adjacentBlockCheck known1930135 1930135 rows1930135 = true := by decide +kernel
private theorem block1930135 (m : ℕ) (low : 1930135 ≤ m) (high : m < 1930263)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1930135 primes1930135 1930135 rows1930135 checked1930135 m low high prime

private def known1930263 : List ℕ := [3726015623513, 3726046508131, 3726061950217, 3726085114229, 3726092835469, 3726247261739, 3726254979191, 3726339916093]
private theorem primes1930263 : known1930263.Forall Nat.Prime :=
  ⟨p3726015623513, p3726046508131, p3726061950217, p3726085114229, p3726092835469, p3726247261739, p3726254979191, p3726339916093⟩

private def rows1930263 : List Row :=
  [.composite 3, .composite 2, .composite 5, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 127, .composite 2, .composite 3, .composite 2, .composite 31,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 439, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3726015623513 2 4, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3726046508131 10 5,
   .composite 2, .composite 3, .composite 2, .witness 3726061950217 14 4, .composite 2,
   .composite 59, .composite 2, .composite 3, .composite 2, .witness 3726085114229 7 4,
   .composite 2, .witness 3726092835469 5 4, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 349, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 47,
   .composite 2, .composite 31, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3726247261739 10 4, .composite 2, .witness 3726254979191 16 10, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 347, .composite 2,
   .composite 547, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 3726339916093 7 10, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 107,
   .composite 2, .composite 3, .composite 2]

private theorem checked1930263 : adjacentBlockCheck known1930263 1930263 rows1930263 = true := by decide +kernel
private theorem block1930263 (m : ℕ) (low : 1930263 ≤ m) (high : m < 1930391)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1930263 primes1930263 1930263 rows1930263 checked1930263 m low high prime

private def known1930391 : List ℕ := [3726409412827, 3726509793869, 3726548402251, 3726556123861, 3726571567487, 3726625619713, 3726641063399, 3726741447349, 3726764613287, 3726803223029, 3726895884263]
private theorem primes1930391 : known1930391.Forall Nat.Prime :=
  ⟨p3726409412827, p3726509793869, p3726548402251, p3726556123861, p3726571567487, p3726625619713, p3726641063399, p3726741447349, p3726764613287, p3726803223029, p3726895884263⟩

private def rows1930391 : List Row :=
  [.witness 3726409412827 10 2, .composite 2, .composite 523, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 43, .composite 2,
   .composite 3, .composite 2, .composite 41, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3726509793869 7 4, .composite 2, .composite 3, .composite 2,
   .composite 59, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .witness 3726548402251 10 5, .composite 2, .witness 3726556123861 7 7, .composite 2,
   .composite 3, .composite 2, .witness 3726571567487 4 2, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 251, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3726625619713 11 4, .composite 2, .composite 3, .composite 2,
   .witness 3726641063399 4 2, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .composite 31, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 67, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3726741447349 7 7, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 3726764613287 4 2, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .witness 3726803223029 7 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 89, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 173, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .witness 3726895884263 4 10, .composite 2]

private theorem checked1930391 : adjacentBlockCheck known1930391 1930391 rows1930391 = true := by decide +kernel
private theorem block1930391 (m : ℕ) (low : 1930391 ≤ m) (high : m < 1930519)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1930391 primes1930391 1930391 rows1930391 checked1930391 m low high prime

private def known1930519 : List ℕ := [3726903609283, 3726988552603, 3726996274829, 3727034885747, 3727112108309, 3727150719869, 3727227943547, 3727320613067, 3727343780519]
private theorem primes1930519 : known1930519.Forall Nat.Prime :=
  ⟨p3726903609283, p3726988552603, p3726996274829, p3727034885747, p3727112108309, p3727150719869, p3727227943547, p3727320613067, p3727343780519⟩

private def rows1930519 : List Row :=
  [.witness 3726903609283 10 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 103, .composite 2, .composite 863, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 3726988552603 10 5, .composite 2, .witness 3726996274829 7 4,
   .composite 2, .composite 3, .composite 2, .composite 131, .composite 2,
   .composite 37, .composite 2, .composite 3, .composite 2, .witness 3727034885747 10 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 29, .composite 2, .composite 71, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 41, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .witness 3727112108309 7 4,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3727150719869 7 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 61, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .composite 107, .composite 2, .witness 3727227943547 10 4,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 269,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 47, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3727320613067 10 4, .composite 2,
   .composite 3, .composite 2, .composite 53, .composite 2, .witness 3727343780519 4 7,
   .composite 2, .composite 3, .composite 2, .composite 509, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 5, .composite 2]

private theorem checked1930519 : adjacentBlockCheck known1930519 1930519 rows1930519 = true := by decide +kernel
private theorem block1930519 (m : ℕ) (low : 1930519 ≤ m) (high : m < 1930647)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1930519 primes1930519 1930519 rows1930519 checked1930519 m low high prime

private def known1930647 : List ℕ := [3727475064881, 3727521400861, 3727575460247, 3727714471057, 3727822592609, 3727845760549]
private theorem primes1930647 : known1930647.Forall Nat.Prime :=
  ⟨p3727475064881, p3727521400861, p3727575460247, p3727714471057, p3727822592609, p3727845760549⟩

private def rows1930647 : List Row :=
  [.composite 3, .composite 2, .composite 7, .composite 2, .composite 241,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 43, .composite 2, .composite 3, .composite 2, .composite 619,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 3727475064881 2 4, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3727521400861 7 7, .composite 2, .composite 79,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 3727575460247 4 2, .composite 2, .composite 3, .composite 2,
   .composite 37, .composite 2, .composite 229, .composite 2, .composite 3,
   .composite 2, .composite 71, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 31,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 109, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 181, .composite 2, .witness 3727714471057 14 4, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 67, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 281,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .witness 3727822592609 2 8, .composite 2, .composite 1229, .composite 2, .composite 3,
   .composite 2, .witness 3727845760549 17 5, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 1109, .composite 2, .composite 37,
   .composite 2, .composite 3, .composite 2]

private theorem checked1930647 : adjacentBlockCheck known1930647 1930647 rows1930647 = true := by decide +kernel
private theorem block1930647 (m : ℕ) (low : 1930647 ≤ m) (high : m < 1930775)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1930647 primes1930647 1930647 rows1930647 checked1930647 m low high prime

private def known1930775 : List ℕ := [3727922993087, 3727961608829, 3727992501599, 3728031117697, 3728077457317, 3728293712629, 3728309159677]
private theorem primes1930775 : known1930775.Forall Nat.Prime :=
  ⟨p3727922993087, p3727961608829, p3727992501599, p3728031117697, p3728077457317, p3728293712629, p3728309159677⟩

private def rows1930775 : List Row :=
  [.composite 5, .composite 2, .composite 73, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .witness 3727922993087 4 2, .composite 2,
   .composite 3, .composite 2, .composite 367, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 3727961608829 7 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .witness 3727992501599 4 2, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 47, .composite 2, .composite 3,
   .composite 2, .witness 3728031117697 2 5, .composite 2, .composite 41, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .witness 3728077457317 5 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 43,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 317, .composite 2, .composite 29,
   .composite 2, .composite 3, .composite 2, .composite 173, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 211, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 607, .composite 2, .composite 3,
   .composite 2, .composite 233, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .witness 3728293712629 5 4,
   .composite 2, .composite 3, .composite 2, .witness 3728309159677 5 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 409,
   .composite 2, .composite 149, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 31, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2]

private theorem checked1930775 : adjacentBlockCheck known1930775 1930775 rows1930775 = true := by decide +kernel
private theorem block1930775 (m : ℕ) (low : 1930775 ≤ m) (high : m < 1930903)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1930775 primes1930775 1930775 rows1930775 checked1930775 m low high prime

private def known1930903 : List ℕ := [3728479079317, 3728494526737, 3728517697907, 3728525421701, 3728610383341, 3728618105749, 3728641278953, 3728795758027]
private theorem primes1930903 : known1930903.Forall Nat.Prime :=
  ⟨p3728479079317, p3728494526737, p3728517697907, p3728525421701, p3728610383341, p3728618105749, p3728641278953, p3728795758027⟩

private def rows1930903 : List Row :=
  [.composite 13, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 283, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .composite 653, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3728479079317 5 4,
   .composite 2, .composite 3, .composite 2, .witness 3728494526737 2 5, .composite 2,
   .composite 947, .composite 2, .composite 3, .composite 2, .witness 3728517697907 10 4,
   .composite 2, .witness 3728525421701 7 4, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 53, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 3728610383341 7 7, .composite 2,
   .witness 3728618105749 17 5, .composite 2, .composite 3, .composite 2, .composite 277,
   .composite 2, .witness 3728641278953 2 4, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 71,
   .composite 2, .composite 3, .composite 2, .composite 811, .composite 2,
   .composite 37, .composite 2, .composite 3, .composite 2, .composite 79,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 907, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3728795758027 10 2, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 31, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 107, .composite 2]

private theorem checked1930903 : adjacentBlockCheck known1930903 1930903 rows1930903 = true := by decide +kernel
private theorem block1930903 (m : ℕ) (low : 1930903 ≤ m) (high : m < 1931031)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1930903 primes1930903 1930903 rows1930903 checked1930903 m low high prime

private def known1931031 : List ℕ := [3728957964217, 3728965688801, 3729120174629, 3729151072193, 3729197418547, 3729236041121, 3729313286423]
private theorem primes1931031 : known1931031.Forall Nat.Prime :=
  ⟨p3728957964217, p3728965688801, p3729120174629, p3729151072193, p3729197418547, p3729236041121, p3729313286423⟩

private def rows1931031 : List Row :=
  [.composite 3, .composite 2, .composite 13, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .witness 3728957964217 14 4, .composite 2, .witness 3728965688801 2 4, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 1031, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 131, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 61, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 43, .composite 2, .composite 47, .composite 2,
   .composite 3, .composite 2, .witness 3729120174629 7 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 967, .composite 2,
   .witness 3729151072193 2 4, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 757, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 3729197418547 10 7, .composite 2, .composite 3,
   .composite 2, .composite 1223, .composite 2, .composite 557, .composite 2,
   .composite 3, .composite 2, .witness 3729236041121 2 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 59, .composite 2,
   .composite 797, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .witness 3729313286423 4 5, .composite 2, .composite 3,
   .composite 2, .composite 103, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked1931031 : adjacentBlockCheck known1931031 1931031 rows1931031 = true := by decide +kernel
private theorem block1931031 (m : ℕ) (low : 1931031 ≤ m) (high : m < 1931159)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1931031 primes1931031 1931031 rows1931031 checked1931031 m low high prime

private def known1931159 : List ℕ := [3729375083219, 3729444605233, 3729545027147, 3729583650841, 3729637725001, 3729684074953, 3729769048517, 3729815399543]
private theorem primes1931159 : known1931159.Forall Nat.Prime :=
  ⟨p3729375083219, p3729444605233, p3729545027147, p3729583650841, p3729637725001, p3729684074953, p3729769048517, p3729815399543⟩

private def rows1931159 : List Row :=
  [.witness 3729375083219 10 4, .composite 2, .composite 53, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 43,
   .composite 2, .composite 3, .composite 2, .witness 3729444605233 11 4, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 197, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 29, .composite 2,
   .composite 3, .composite 2, .composite 191, .composite 2, .witness 3729545027147 10 4,
   .composite 2, .composite 3, .composite 2, .composite 31, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3729583650841 11 8,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 577, .composite 2, .composite 101, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3729637725001 11 8, .composite 2,
   .composite 3, .composite 2, .composite 179, .composite 2, .composite 1297,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 3729684074953 2 7, .composite 2, .composite 3, .composite 2, .composite 107,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 1187, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 157, .composite 2,
   .composite 3, .composite 2, .witness 3729769048517 17 4, .composite 2, .composite 353,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 31, .composite 2, .composite 3, .composite 2, .witness 3729815399543 16 2,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2]

private theorem checked1931159 : adjacentBlockCheck known1931159 1931159 rows1931159 = true := by decide +kernel
private theorem block1931159 (m : ℕ) (low : 1931159 ≤ m) (high : m < 1931287)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1931159 primes1931159 1931159 rows1931159 checked1931159 m low high prime

private def known1931287 : List ℕ := [3729884926637, 3729908102131, 3729915825781, 3729954453479, 3729985354411, 3730008530233, 3730031706197, 3730070332909, 3730078058279, 3730139861353, 3730232567137, 3730240292663, 3730302097021, 3730348450877]
private theorem primes1931287 : known1931287.Forall Nat.Prime :=
  ⟨p3729884926637, p3729908102131, p3729915825781, p3729954453479, p3729985354411, p3730008530233, p3730031706197, p3730070332909, p3730078058279, p3730139861353, p3730232567137, p3730240292663, p3730302097021, p3730348450877⟩

private def rows1931287 : List Row :=
  [.composite 23, .composite 2, .composite 3, .composite 2, .witness 3729884926637 8 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 3729908102131 10 5, .composite 2, .witness 3729915825781 17 5, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3729954453479 4 2, .composite 2, .composite 431,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3729985354411 10 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 3730008530233 11 4, .composite 2, .composite 3, .composite 2,
   .composite 83, .composite 2, .witness 3730031706197 8 5, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3730070332909 5 4, .composite 2, .witness 3730078058279 4 2,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 193,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .witness 3730139861353 11 4, .composite 2, .composite 239, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3730232567137 2 5,
   .composite 2, .witness 3730240292663 4 5, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 89, .composite 2, .composite 3,
   .composite 2, .composite 31, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3730302097021 7 7, .composite 2, .composite 593,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .witness 3730348450877 8 5,
   .composite 2, .composite 11, .composite 2]

private theorem checked1931287 : adjacentBlockCheck known1931287 1931287 rows1931287 = true := by decide +kernel
private theorem block1931287 (m : ℕ) (low : 1931287 ≤ m) (high : m < 1931415)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1931287 primes1931287 1931287 rows1931287 checked1931287 m low high prime

private def known1931415 : List ℕ := [3730510691189, 3730587949651, 3730603401517, 3730680661007, 3730742468641, 3730765647353, 3730819729993, 3730835182357, 3730842908341]
private theorem primes1931415 : known1931415.Forall Nat.Prime :=
  ⟨p3730510691189, p3730587949651, p3730603401517, p3730680661007, p3730742468641, p3730765647353, p3730819729993, p3730835182357, p3730842908341⟩

private def rows1931415 : List Row :=
  [.composite 3, .composite 2, .composite 271, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 29,
   .composite 2, .composite 43, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 37, .composite 2, .composite 3,
   .composite 2, .composite 151, .composite 2, .composite 61, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .witness 3730510691189 7 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 991,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 1193, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .witness 3730587949651 10 5, .composite 2,
   .composite 3, .composite 2, .witness 3730603401517 5 4, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 631, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3730680661007 4 2, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 73, .composite 2, .composite 113,
   .composite 2, .composite 3, .composite 2, .witness 3730742468641 11 8, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3730765647353 2 4,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 3730819729993 11 4, .composite 2,
   .composite 3, .composite 2, .witness 3730835182357 5 4, .composite 2, .witness 3730842908341 7 7,
   .composite 2, .composite 3, .composite 2]

private theorem checked1931415 : adjacentBlockCheck known1931415 1931415 rows1931415 = true := by decide +kernel
private theorem block1931415 (m : ℕ) (low : 1931415 ≤ m) (high : m < 1931543)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1931415 primes1931415 1931415 rows1931415 checked1931415 m low high prime

private def known1931543 : List ℕ := [3730881539393, 3730958798737, 3731051517629, 3731167413949, 3731182867121, 3731260132547, 3731275585777, 3731321945567, 3731345125553]
private theorem primes1931543 : known1931543.Forall Nat.Prime :=
  ⟨p3730881539393, p3730958798737, p3731051517629, p3731167413949, p3731182867121, p3731260132547, p3731275585777, p3731321945567, p3731345125553⟩

private def rows1931543 : List Row :=
  [.composite 67, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3730881539393 2 4, .composite 2, .composite 41, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 97, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .witness 3730958798737 2 10, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 823, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .witness 3731051517629 7 4, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 1087, .composite 2, .composite 3, .composite 2,
   .composite 29, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 401,
   .composite 2, .composite 3, .composite 2, .composite 311, .composite 2,
   .witness 3731167413949 7 7, .composite 2, .composite 3, .composite 2, .witness 3731182867121 2 4,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 727, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3731260132547 10 4,
   .composite 2, .composite 3, .composite 2, .witness 3731275585777 2 5, .composite 2,
   .composite 47, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .witness 3731321945567 4 2, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3731345125553 2 4, .composite 2]

private theorem checked1931543 : adjacentBlockCheck known1931543 1931543 rows1931543 = true := by decide +kernel
private theorem block1931543 (m : ℕ) (low : 1931543 ≤ m) (high : m < 1931671)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1931543 primes1931543 1931543 rows1931543 checked1931543 m low high prime

private def known1931671 : List ℕ := [3731391485749, 3731530568069, 3731553748651, 3731576929429, 3731669653007, 3731692834073, 3731739196363, 3731746923503, 3731808740509]
private theorem primes1931671 : known1931671.Forall Nat.Prime :=
  ⟨p3731391485749, p3731530568069, p3731553748651, p3731576929429, p3731669653007, p3731692834073, p3731739196363, p3731746923503, p3731808740509⟩

private def rows1931671 : List Row :=
  [.composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .witness 3731391485749 5 4, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 61, .composite 2, .composite 43, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 409, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 3731530568069 7 4, .composite 2, .composite 29, .composite 2,
   .composite 3, .composite 2, .witness 3731553748651 10 5, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3731576929429 5 4, .composite 2,
   .composite 953, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 193, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .witness 3731669653007 4 2, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3731692834073 2 4, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 373, .composite 2, .composite 3, .composite 2,
   .witness 3731739196363 10 5, .composite 2, .witness 3731746923503 4 5, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .composite 359, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3731808740509 5 4, .composite 2,
   .composite 1013, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2]

private theorem checked1931671 : adjacentBlockCheck known1931671 1931671 rows1931671 = true := by decide +kernel
private theorem block1931671 (m : ℕ) (low : 1931671 ≤ m) (high : m < 1931799)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1931671 primes1931671 1931671 rows1931671 checked1931671 m low high prime

private def known1931799 : List ℕ := [3731855103589, 3731924648741, 3731932375861, 3731978739721, 3732017375663, 3732048286157, 3732187380529, 3732318750197]
private theorem primes1931799 : known1931799.Forall Nat.Prime :=
  ⟨p3731855103589, p3731924648741, p3731932375861, p3731978739721, p3732017375663, p3732048286157, p3732187380529, p3732318750197⟩

private def rows1931799 : List Row :=
  [.composite 3, .composite 2, .witness 3731855103589 5 4, .composite 2, .composite 233,
   .composite 2, .composite 3, .composite 2, .composite 37, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3731924648741 7 4, .composite 2, .witness 3731932375861 7 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .witness 3731978739721 2 7,
   .composite 2, .composite 3, .composite 2, .composite 59, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3732017375663 16 2,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 223, .composite 2, .witness 3732048286157 8 5, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 131, .composite 2,
   .composite 3, .composite 2, .composite 43, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 257, .composite 2, .composite 3, .composite 2, .composite 941,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 41, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3732187380529 13 4, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 29,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 619, .composite 2, .composite 3, .composite 2, .composite 53,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 541, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .witness 3732318750197 8 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2]

private theorem checked1931799 : adjacentBlockCheck known1931799 1931799 rows1931799 = true := by decide +kernel
private theorem block1931799 (m : ℕ) (low : 1931799 ≤ m) (high : m < 1931927)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1931799 primes1931799 1931799 rows1931799 checked1931799 m low high prime

private def known1931927 : List ℕ := [3732341933251, 3732365116481, 3732457849847, 3732558312281, 3732573767999, 3732581496043, 3732627863779, 3732666504097, 3732689688281, 3732766969343]
private theorem primes1931927 : known1931927.Forall Nat.Prime :=
  ⟨p3732341933251, p3732365116481, p3732457849847, p3732558312281, p3732573767999, p3732581496043, p3732627863779, p3732666504097, p3732689688281, p3732766969343⟩

private def rows1931927 : List Row :=
  [.witness 3732341933251 10 5, .composite 2, .composite 487, .composite 2, .composite 3,
   .composite 2, .witness 3732365116481 2 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 43, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 719, .composite 2, .composite 3, .composite 2,
   .witness 3732457849847 4 2, .composite 2, .composite 271, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 103,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 71,
   .composite 2, .witness 3732558312281 2 4, .composite 2, .composite 3, .composite 2,
   .witness 3732573767999 4 7, .composite 2, .witness 3732581496043 10 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .witness 3732627863779 10 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3732666504097 2 5,
   .composite 2, .composite 31, .composite 2, .composite 3, .composite 2,
   .witness 3732689688281 2 4, .composite 2, .composite 1381, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 877,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3732766969343 4 5, .composite 2, .composite 3, .composite 2, .composite 283,
   .composite 2, .composite 41, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2]

private theorem checked1931927 : adjacentBlockCheck known1931927 1931927 rows1931927 = true := by decide +kernel
private theorem block1931927 (m : ℕ) (low : 1931927 ≤ m) (high : m < 1932055)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1931927 primes1931927 1931927 rows1931927 checked1931927 m low high prime

private def known1932055 : List ℕ := [3732851979457, 3732859707701, 3732898349029, 3732967903699, 3733037459429, 3733045187713, 3733060644767, 3733091558587, 3733130201107, 3733323416737]
private theorem primes1932055 : known1932055.Forall Nat.Prime :=
  ⟨p3732851979457, p3732859707701, p3732898349029, p3732967903699, p3733037459429, p3733045187713, p3733060644767, p3733091558587, p3733130201107, p3733323416737⟩

private def rows1932055 : List Row :=
  [.composite 5, .composite 2, .composite 3, .composite 2, .witness 3732851979457 2 5,
   .composite 2, .witness 3732859707701 7 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .witness 3732898349029 5 4, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 67,
   .composite 2, .composite 3, .composite 2, .composite 149, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3732967903699 10 7,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 241, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 37, .composite 2,
   .composite 3, .composite 2, .witness 3733037459429 7 4, .composite 2, .witness 3733045187713 2 7,
   .composite 2, .composite 3, .composite 2, .witness 3733060644767 4 2, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 3733091558587 10 2, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 211, .composite 2, .composite 3,
   .composite 2, .witness 3733130201107 10 2, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 31, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 97, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 313,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 83, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 389, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 431, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 761,
   .composite 2, .witness 3733323416737 2 5, .composite 2]

private theorem checked1932055 : adjacentBlockCheck known1932055 1932055 rows1932055 = true := by decide +kernel
private theorem block1932055 (m : ℕ) (low : 1932055 ≤ m) (high : m < 1932183)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1932055 primes1932055 1932055 rows1932055 checked1932055 m low high prime

private def known1932183 : List ℕ := [3733369789241, 3733385246797, 3733431619657, 3733485721717, 3733578469007, 3733640301143, 3733694403743, 3733717591103]
private theorem primes1932183 : known1932183.Forall Nat.Prime :=
  ⟨p3733369789241, p3733385246797, p3733431619657, p3733485721717, p3733578469007, p3733640301143, p3733694403743, p3733717591103⟩

private def rows1932183 : List Row :=
  [.composite 3, .composite 2, .composite 5, .composite 2, .composite 113,
   .composite 2, .composite 3, .composite 2, .composite 59, .composite 2,
   .witness 3733369789241 2 4, .composite 2, .composite 3, .composite 2, .witness 3733385246797 5 4,
   .composite 2, .composite 31, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3733431619657 2 5, .composite 2, .composite 1289, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 53, .composite 2,
   .witness 3733485721717 5 4, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 557, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 139, .composite 2, .composite 29, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3733578469007 4 2,
   .composite 2, .composite 3, .composite 2, .composite 37, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .composite 863,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 3733640301143 4 5, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 233, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3733694403743 16 2,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .witness 3733717591103 16 2, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 41, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 23, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2]

private theorem checked1932183 : adjacentBlockCheck known1932183 1932183 rows1932183 = true := by decide +kernel
private theorem block1932183 (m : ℕ) (low : 1932183 ≤ m) (high : m < 1932311)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1932183 primes1932183 1932183 rows1932183 checked1932183 m low high prime

private def known1932311 : List ℕ := [3733848988411, 3733903093507, 3733941740279, 3733988116589, 3734019034099, 3734042222663, 3734088599473, 3734158165607, 3734173624781, 3734250921229, 3734289569233]
private theorem primes1932311 : known1932311.Forall Nat.Prime :=
  ⟨p3733848988411, p3733903093507, p3733941740279, p3733988116589, p3734019034099, p3734042222663, p3734088599473, p3734158165607, p3734173624781, p3734250921229, p3734289569233⟩

private def rows1932311 : List Row :=
  [.composite 47, .composite 2, .composite 107, .composite 2, .composite 3,
   .composite 2, .witness 3733848988411 10 5, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 31, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 3733903093507 10 2, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .witness 3733941740279 4 2, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 67, .composite 2, .composite 1303, .composite 2,
   .composite 3, .composite 2, .witness 3733988116589 7 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .witness 3734019034099 10 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3734042222663 4 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 43, .composite 2, .witness 3734088599473 2 7, .composite 2,
   .composite 3, .composite 2, .composite 73, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 521, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3734158165607 4 2, .composite 2, .composite 3, .composite 2,
   .witness 3734173624781 7 4, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 1201, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 61, .composite 2,
   .witness 3734250921229 5 4, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 3734289569233 11 8, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2]

private theorem checked1932311 : adjacentBlockCheck known1932311 1932311 rows1932311 = true := by decide +kernel
private theorem block1932311 (m : ℕ) (low : 1932311 ≤ m) (high : m < 1932439)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1932311 primes1932311 1932311 rows1932311 checked1932311 m low high prime

private def known1932439 : List ℕ := [3734320488709, 3734428706087, 3734506005149, 3734529194971, 3734567843389, 3734645141519, 3734683796069, 3734799748961]
private theorem primes1932439 : known1932439.Forall Nat.Prime :=
  ⟨p3734320488709, p3734428706087, p3734506005149, p3734529194971, p3734567843389, p3734645141519, p3734683796069, p3734799748961⟩

private def rows1932439 : List Row :=
  [.witness 3734320488709 5 4, .composite 2, .composite 3, .composite 2, .composite 347,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 251, .composite 2, .composite 227, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 89, .composite 2,
   .composite 3, .composite 2, .composite 109, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .witness 3734428706087 4 2, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 29,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 433, .composite 2, .composite 67, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3734506005149 7 4, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .witness 3734529194971 10 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 47, .composite 2, .composite 3, .composite 2, .witness 3734567843389 17 5,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 139, .composite 2,
   .composite 3, .composite 2, .composite 379, .composite 2, .witness 3734645141519 16 10,
   .composite 2, .composite 3, .composite 2, .composite 107, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .witness 3734683796069 7 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 547, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 127, .composite 2, .composite 3, .composite 2, .witness 3734799748961 2 4,
   .composite 2, .composite 5, .composite 2]

private theorem checked1932439 : adjacentBlockCheck known1932439 1932439 rows1932439 = true := by decide +kernel
private theorem block1932439 (m : ℕ) (low : 1932439 ≤ m) (high : m < 1932567)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1932439 primes1932439 1932439 rows1932439 checked1932439 m low high prime

private def known1932567 : List ℕ := [3734938894747, 3735062581993, 3735101234819, 3735240386309]
private theorem primes1932567 : known1932567.Forall Nat.Prime :=
  ⟨p3734938894747, p3735062581993, p3735101234819, p3735240386309⟩

private def rows1932567 : List Row :=
  [.composite 3, .composite 2, .composite 1279, .composite 2, .composite 31,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 173, .composite 2, .composite 3, .composite 2,
   .composite 593, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3734938894747 10 2, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 283, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 811, .composite 2, .composite 3, .composite 2,
   .composite 41, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 277, .composite 2, .witness 3735062581993 2 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3735101234819 10 4,
   .composite 2, .composite 131, .composite 2, .composite 3, .composite 2,
   .composite 29, .composite 2, .composite 151, .composite 2, .composite 3,
   .composite 2, .composite 457, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 137, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 509, .composite 2, .composite 3, .composite 2,
   .witness 3735240386309 7 4, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 1123, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 71,
   .composite 2, .composite 3, .composite 2]

private theorem checked1932567 : adjacentBlockCheck known1932567 1932567 rows1932567 = true := by decide +kernel
private theorem block1932567 (m : ℕ) (low : 1932567 ≤ m) (high : m < 1932695)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1932567 primes1932567 1932567 rows1932567 checked1932567 m low high prime

private def known1932695 : List ℕ := [3735340885223, 3735402732907, 3735449117921, 3735480042101, 3735565082941, 3735704243197, 3735727436783]
private theorem primes1932695 : known1932695.Forall Nat.Prime :=
  ⟨p3735340885223, p3735402732907, p3735449117921, p3735480042101, p3735565082941, p3735704243197, p3735727436783⟩

private def rows1932695 : List Row :=
  [.composite 5, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 809, .composite 2, .witness 3735340885223 16 2, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 331,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3735402732907 10 2,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 691, .composite 2, .composite 3,
   .composite 2, .witness 3735449117921 2 8, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .witness 3735480042101 7 4,
   .composite 2, .composite 3, .composite 2, .composite 1033, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 53, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 31, .composite 2, .composite 3,
   .composite 2, .witness 3735565082941 7 7, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 197, .composite 2, .composite 37,
   .composite 2, .composite 3, .composite 2, .composite 887, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 563,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 263, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 239, .composite 2,
   .composite 3, .composite 2, .witness 3735704243197 5 4, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .witness 3735727436783 4 5, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 443,
   .composite 2, .composite 421, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 907, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2]

private theorem checked1932695 : adjacentBlockCheck known1932695 1932695 rows1932695 = true := by decide +kernel
private theorem block1932695 (m : ℕ) (low : 1932695 ≤ m) (high : m < 1932823)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1932695 primes1932695 1932695 rows1932695 checked1932695 m low high prime

private def known1932823 : List ℕ := [3735804749161, 3735827943073, 3735866599897, 3735874331279, 3735943913879, 3735982571117, 3735990301037, 3736013497121, 3736106275793, 3736144933877, 3736191323833, 3736284104783, 3736291836593]
private theorem primes1932823 : known1932823.Forall Nat.Prime :=
  ⟨p3735804749161, p3735827943073, p3735866599897, p3735874331279, p3735943913879, p3735982571117, p3735990301037, p3736013497121, p3736106275793, p3736144933877, p3736191323833, p3736284104783, p3736291836593⟩

private def rows1932823 : List Row :=
  [.witness 3735804749161 2 7, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .witness 3735827943073 2 7, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3735866599897 2 5, .composite 2, .witness 3735874331279 4 2, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 53,
   .composite 2, .witness 3735943913879 4 2, .composite 2, .composite 3, .composite 2,
   .composite 41, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3735982571117 8 5, .composite 2, .witness 3735990301037 17 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3736013497121 2 4,
   .composite 2, .composite 3, .composite 2, .composite 31, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 43, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 59, .composite 2, .witness 3736106275793 2 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 61,
   .composite 2, .composite 3, .composite 2, .witness 3736144933877 8 5, .composite 2,
   .composite 467, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 97, .composite 2, .composite 3, .composite 2,
   .witness 3736191323833 11 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 173, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 29,
   .composite 2, .composite 3, .composite 2, .composite 389, .composite 2,
   .composite 23, .composite 2, .composite 3, .composite 2, .witness 3736284104783 4 5,
   .composite 2, .witness 3736291836593 2 4, .composite 2]

private theorem checked1932823 : adjacentBlockCheck known1932823 1932823 rows1932823 = true := by decide +kernel
private theorem block1932823 (m : ℕ) (low : 1932823 ≤ m) (high : m < 1932951)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1932823 primes1932823 1932823 rows1932823 checked1932823 m low high prime

private def known1932951 : List ℕ := [3736338227477, 3736516061879, 3736539258091, 3736632042917, 3736678436233]
private theorem primes1932951 : known1932951.Forall Nat.Prime :=
  ⟨p3736338227477, p3736516061879, p3736539258091, p3736632042917, p3736678436233⟩

private def rows1932951 : List Row :=
  [.composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 3736338227477 8 5, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 73, .composite 2, .composite 3, .composite 2,
   .composite 211, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 149, .composite 2, .composite 43, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 23, .composite 2,
   .composite 37, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .witness 3736516061879 4 7, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .witness 3736539258091 10 5, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 179, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 41, .composite 2, .composite 3, .composite 2,
   .composite 937, .composite 2, .composite 967, .composite 2, .composite 3,
   .composite 2, .witness 3736632042917 7 8, .composite 2, .composite 101, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3736678436233 2 7, .composite 2,
   .composite 79, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 31, .composite 2, .composite 53, .composite 2,
   .composite 3, .composite 2, .composite 139, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked1932951 : adjacentBlockCheck known1932951 1932951 rows1932951 = true := by decide +kernel
private theorem block1932951 (m : ℕ) (low : 1932951 ≤ m) (high : m < 1933079)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1932951 primes1932951 1932951 rows1932951 checked1932951 m low high prime

private def known1933079 : List ℕ := [3736864011401, 3736887208601, 3736964533121, 3737003195663, 3737057323513, 3737103719257, 3737119184473, 3737150115239, 3737173313327, 3737188778753, 3737258373581]
private theorem primes1933079 : known1933079.Forall Nat.Prime :=
  ⟨p3736864011401, p3736887208601, p3736964533121, p3737003195663, p3737057323513, p3737103719257, p3737119184473, p3737150115239, p3737173313327, p3737188778753, p3737258373581⟩

private def rows1933079 : List Row :=
  [.composite 19, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 113, .composite 2, .composite 727,
   .composite 2, .composite 3, .composite 2, .witness 3736864011401 2 4, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3736887208601 2 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 41, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .witness 3736964533121 2 4,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .witness 3737003195663 4 5,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3737057323513 11 4, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 83,
   .composite 2, .composite 3, .composite 2, .composite 47, .composite 2,
   .witness 3737103719257 2 5, .composite 2, .composite 3, .composite 2, .witness 3737119184473 11 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 3737150115239 4 2, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3737173313327 4 2, .composite 2,
   .composite 3, .composite 2, .witness 3737188778753 2 4, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 223, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3737258373581 7 4, .composite 2, .composite 233, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2]

private theorem checked1933079 : adjacentBlockCheck known1933079 1933079 rows1933079 = true := by decide +kernel
private theorem block1933079 (m : ℕ) (low : 1933079 ≤ m) (high : m < 1933207)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1933079 primes1933079 1933079 rows1933079 checked1933079 m low high prime

private def known1933207 : List ℕ := [3737374366261, 3737443962983, 3737559958709, 3737606357519, 3737652756107, 3737768755537]
private theorem primes1933207 : known1933207.Forall Nat.Prime :=
  ⟨p3737374366261, p3737443962983, p3737559958709, p3737606357519, p3737652756107, p3737768755537⟩

private def rows1933207 : List Row :=
  [.composite 103, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 37, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3737374366261 7 7, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 43, .composite 2, .composite 3, .composite 2, .composite 101,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .witness 3737443962983 4 5, .composite 2, .composite 929, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 71, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 239,
   .composite 2, .composite 41, .composite 2, .composite 3, .composite 2,
   .witness 3737559958709 7 4, .composite 2, .composite 379, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3737606357519 4 2, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 1181, .composite 2, .composite 3, .composite 2, .witness 3737652756107 10 8,
   .composite 2, .composite 269, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 263, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 83, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .witness 3737768755537 2 5,
   .composite 2, .composite 109, .composite 2]

private theorem checked1933207 : adjacentBlockCheck known1933207 1933207 rows1933207 = true := by decide +kernel
private theorem block1933207 (m : ℕ) (low : 1933207 ≤ m) (high : m < 1933335)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1933207 primes1933207 1933207 rows1933207 checked1933207 m low high prime

theorem group1929239 (m : ℕ) (low : 1929239 ≤ m) (high : m < 1933335)
    (prime : m.Prime) : AdjacentRepresented m := by
  by_cases h1931287 : m < 1931287
  ·
    by_cases h1930263 : m < 1930263
    ·
      by_cases h1929751 : m < 1929751
      ·
        by_cases h1929495 : m < 1929495
        ·
          by_cases h1929367 : m < 1929367
          ·
            exact block1929239 m low h1929367 prime
          ·
            exact block1929367 m (Nat.le_of_not_gt h1929367) h1929495 prime
        ·
          by_cases h1929623 : m < 1929623
          ·
            exact block1929495 m (Nat.le_of_not_gt h1929495) h1929623 prime
          ·
            exact block1929623 m (Nat.le_of_not_gt h1929623) h1929751 prime
      ·
        by_cases h1930007 : m < 1930007
        ·
          by_cases h1929879 : m < 1929879
          ·
            exact block1929751 m (Nat.le_of_not_gt h1929751) h1929879 prime
          ·
            exact block1929879 m (Nat.le_of_not_gt h1929879) h1930007 prime
        ·
          by_cases h1930135 : m < 1930135
          ·
            exact block1930007 m (Nat.le_of_not_gt h1930007) h1930135 prime
          ·
            exact block1930135 m (Nat.le_of_not_gt h1930135) h1930263 prime
    ·
      by_cases h1930775 : m < 1930775
      ·
        by_cases h1930519 : m < 1930519
        ·
          by_cases h1930391 : m < 1930391
          ·
            exact block1930263 m (Nat.le_of_not_gt h1930263) h1930391 prime
          ·
            exact block1930391 m (Nat.le_of_not_gt h1930391) h1930519 prime
        ·
          by_cases h1930647 : m < 1930647
          ·
            exact block1930519 m (Nat.le_of_not_gt h1930519) h1930647 prime
          ·
            exact block1930647 m (Nat.le_of_not_gt h1930647) h1930775 prime
      ·
        by_cases h1931031 : m < 1931031
        ·
          by_cases h1930903 : m < 1930903
          ·
            exact block1930775 m (Nat.le_of_not_gt h1930775) h1930903 prime
          ·
            exact block1930903 m (Nat.le_of_not_gt h1930903) h1931031 prime
        ·
          by_cases h1931159 : m < 1931159
          ·
            exact block1931031 m (Nat.le_of_not_gt h1931031) h1931159 prime
          ·
            exact block1931159 m (Nat.le_of_not_gt h1931159) h1931287 prime
  ·
    by_cases h1932311 : m < 1932311
    ·
      by_cases h1931799 : m < 1931799
      ·
        by_cases h1931543 : m < 1931543
        ·
          by_cases h1931415 : m < 1931415
          ·
            exact block1931287 m (Nat.le_of_not_gt h1931287) h1931415 prime
          ·
            exact block1931415 m (Nat.le_of_not_gt h1931415) h1931543 prime
        ·
          by_cases h1931671 : m < 1931671
          ·
            exact block1931543 m (Nat.le_of_not_gt h1931543) h1931671 prime
          ·
            exact block1931671 m (Nat.le_of_not_gt h1931671) h1931799 prime
      ·
        by_cases h1932055 : m < 1932055
        ·
          by_cases h1931927 : m < 1931927
          ·
            exact block1931799 m (Nat.le_of_not_gt h1931799) h1931927 prime
          ·
            exact block1931927 m (Nat.le_of_not_gt h1931927) h1932055 prime
        ·
          by_cases h1932183 : m < 1932183
          ·
            exact block1932055 m (Nat.le_of_not_gt h1932055) h1932183 prime
          ·
            exact block1932183 m (Nat.le_of_not_gt h1932183) h1932311 prime
    ·
      by_cases h1932823 : m < 1932823
      ·
        by_cases h1932567 : m < 1932567
        ·
          by_cases h1932439 : m < 1932439
          ·
            exact block1932311 m (Nat.le_of_not_gt h1932311) h1932439 prime
          ·
            exact block1932439 m (Nat.le_of_not_gt h1932439) h1932567 prime
        ·
          by_cases h1932695 : m < 1932695
          ·
            exact block1932567 m (Nat.le_of_not_gt h1932567) h1932695 prime
          ·
            exact block1932695 m (Nat.le_of_not_gt h1932695) h1932823 prime
      ·
        by_cases h1933079 : m < 1933079
        ·
          by_cases h1932951 : m < 1932951
          ·
            exact block1932823 m (Nat.le_of_not_gt h1932823) h1932951 prime
          ·
            exact block1932951 m (Nat.le_of_not_gt h1932951) h1933079 prime
        ·
          by_cases h1933207 : m < 1933207
          ·
            exact block1933079 m (Nat.le_of_not_gt h1933079) h1933207 prime
          ·
            exact block1933207 m (Nat.le_of_not_gt h1933207) high prime


end AdjacentData
end SunA154258.SquareCertificate
