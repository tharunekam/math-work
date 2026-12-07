import AdjacentCertificate
import SquareAdjacentStripPrimesD02S126
import SquareAdjacentStripPrimesD03S196
import SquareAdjacentStripPrimesD04S127
import SquareAdjacentStripPrimesD05S046
import SquareAdjacentStripPrimesD06S012

namespace SunA154258.SquareCertificate
namespace AdjacentData

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private def known1740823 : List ℕ := [3030485607217, 3030569167597, 3030583094269, 3030652726103, 3030666656117, 3030771109913, 3030792000811, 3030840746309, 3030882529247]
private theorem primes1740823 : known1740823.Forall Nat.Prime :=
  ⟨p3030485607217, p3030569167597, p3030583094269, p3030652726103, p3030666656117, p3030771109913, p3030792000811, p3030840746309, p3030882529247⟩

private def rows1740823 : List Row :=
  [.composite 7, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .witness 3030485607217 2 5, .composite 2, .composite 3, .composite 2,
   .composite 47, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 109, .composite 2, .composite 29, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 3030569167597 5 4, .composite 2, .composite 3, .composite 2, .witness 3030583094269 7 7,
   .composite 2, .composite 97, .composite 2, .composite 3, .composite 2,
   .composite 227, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3030652726103 4 10,
   .composite 2, .composite 3, .composite 2, .witness 3030666656117 8 5, .composite 2,
   .composite 503, .composite 2, .composite 3, .composite 2, .composite 37,
   .composite 2, .composite 197, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .composite 41, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 3030771109913 2 4, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .witness 3030792000811 10 5,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 79, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 31, .composite 2, .witness 3030840746309 7 8, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 43, .composite 2,
   .witness 3030882529247 4 2, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 7, .composite 2]

private theorem checked1740823 : adjacentBlockCheck known1740823 1740823 rows1740823 = true := by decide +kernel
private theorem block1740823 (m : ℕ) (low : 1740823 ≤ m) (high : m < 1740951)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1740823 primes1740823 1740823 rows1740823 checked1740823 m low high prime

private def known1740951 : List ℕ := [3030980022661, 3031105373987, 3031126266001, 3031209834929, 3031251620389, 3031300369967]
private theorem primes1740951 : known1740951.Forall Nat.Prime :=
  ⟨p3030980022661, p3031105373987, p3031126266001, p3031209834929, p3031251620389, p3031300369967⟩

private def rows1740951 : List Row :=
  [.composite 3, .composite 2, .composite 17, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 37, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 683, .composite 2, .composite 3, .composite 2,
   .witness 3030980022661 7 7, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 571, .composite 2,
   .composite 3, .composite 2, .composite 41, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 53, .composite 2, .composite 3, .composite 2,
   .composite 61, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .witness 3031105373987 10 4, .composite 2, .composite 103, .composite 2,
   .composite 3, .composite 2, .witness 3031126266001 2 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 3031209834929 2 8, .composite 2, .composite 181, .composite 2,
   .composite 3, .composite 2, .composite 127, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3031251620389 5 4, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 109, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 3031300369967 4 2, .composite 2, .composite 3,
   .composite 2, .composite 523, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 29, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked1740951 : adjacentBlockCheck known1740951 1740951 rows1740951 = true := by decide +kernel
private theorem block1740951 (m : ℕ) (low : 1740951 ≤ m) (high : m < 1741079)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1740951 primes1740951 1740951 rows1740951 checked1740951 m low high prime

private def known1741079 : List ℕ := [3031356084221, 3031425727739, 3031467514267, 3031523230121, 3031606804631, 3031613769407, 3031648592129, 3031676451233]
private theorem primes1741079 : known1741079.Forall Nat.Prime :=
  ⟨p3031356084221, p3031425727739, p3031467514267, p3031523230121, p3031606804631, p3031613769407, p3031648592129, p3031676451233⟩

private def rows1741079 : List Row :=
  [.witness 3031356084221 7 4, .composite 2, .composite 79, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 229, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 433,
   .composite 2, .composite 3, .composite 2, .composite 601, .composite 2,
   .witness 3031425727739 10 4, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 37, .composite 2, .witness 3031467514267 10 2, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 131, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .witness 3031523230121 2 4, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 71,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 101, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 41, .composite 2,
   .composite 3, .composite 2, .witness 3031606804631 4 7, .composite 2, .witness 3031613769407 4 2,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3031648592129 2 8,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .witness 3031676451233 2 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 37,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .composite 859,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 43, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2]

private theorem checked1741079 : adjacentBlockCheck known1741079 1741079 rows1741079 = true := by decide +kernel
private theorem block1741079 (m : ℕ) (low : 1741079 ≤ m) (high : m < 1741207)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1741079 primes1741079 1741079 rows1741079 checked1741079 m low high prime

private def known1741207 : List ℕ := [3031822711129, 3031885395353, 3031920219841, 3031948061851, 3032031660467, 3032094346637, 3032191859377, 3032198824987]
private theorem primes1741207 : known1741207.Forall Nat.Prime :=
  ⟨p3031822711129, p3031885395353, p3031920219841, p3031948061851, p3032031660467, p3032094346637, p3032191859377, p3032198824987⟩

private def rows1741207 : List Row :=
  [.composite 13, .composite 2, .composite 3, .composite 2, .composite 107,
   .composite 2, .witness 3031822711129 13 4, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 313, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 3031885395353 2 4,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 269, .composite 2, .composite 3, .composite 2, .witness 3031920219841 13 4,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 29, .composite 2, .witness 3031948061851 22 8, .composite 2, .composite 3,
   .composite 2, .composite 139, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 3032031660467 10 4, .composite 2, .composite 3, .composite 2,
   .composite 1171, .composite 2, .composite 337, .composite 2, .composite 3,
   .composite 2, .composite 197, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .witness 3032094346637 8 5,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 127, .composite 2, .composite 3, .composite 2, .composite 31,
   .composite 2, .composite 47, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .composite 167, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3032191859377 14 4, .composite 2, .witness 3032198824987 10 2,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 11, .composite 2]

private theorem checked1741207 : adjacentBlockCheck known1741207 1741207 rows1741207 = true := by decide +kernel
private theorem block1741207 (m : ℕ) (low : 1741207 ≤ m) (high : m < 1741335)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1741207 primes1741207 1741207 rows1741207 checked1741207 m low high prime

private def known1741335 : List ℕ := [3032261512393, 3032303305147, 3032379924677, 3032400813709, 3032407787153, 3032428683707, 3032505305279, 3032567996303, 3032637653797, 3032651585339, 3032679448657]
private theorem primes1741335 : known1741335.Forall Nat.Prime :=
  ⟨p3032261512393, p3032303305147, p3032379924677, p3032400813709, p3032407787153, p3032428683707, p3032505305279, p3032567996303, p3032637653797, p3032651585339, p3032679448657⟩

private def rows1741335 : List Row :=
  [.composite 3, .composite 2, .composite 13, .composite 2, .witness 3032261512393 11 8,
   .composite 2, .composite 3, .composite 2, .composite 463, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 353,
   .composite 2, .witness 3032303305147 10 2, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 281, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 61, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 3032379924677 7 8, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3032400813709 7 11,
   .composite 2, .witness 3032407787153 2 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3032428683707 10 4, .composite 2, .composite 3,
   .composite 2, .composite 331, .composite 2, .composite 41, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 1117, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3032505305279 4 2,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 71, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 83, .composite 2,
   .composite 3, .composite 2, .witness 3032567996303 4 5, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 443, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3032637653797 5 4, .composite 2, .composite 3,
   .composite 2, .witness 3032651585339 10 4, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 43, .composite 2, .witness 3032679448657 2 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked1741335 : adjacentBlockCheck known1741335 1741335 rows1741335 = true := by decide +kernel
private theorem block1741335 (m : ℕ) (low : 1741335 ≤ m) (high : m < 1741463)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1741335 primes1741335 1741335 rows1741335 checked1741335 m low high prime

private def known1741463 : List ℕ := [3032714277773, 3032742141509, 3032860563113, 3032881461193, 3032923257779, 3032965054657, 3032985953147, 3033076514161]
private theorem primes1741463 : known1741463.Forall Nat.Prime :=
  ⟨p3032714277773, p3032742141509, p3032860563113, p3032881461193, p3032923257779, p3032965054657, p3032985953147, p3033076514161⟩

private def rows1741463 : List Row :=
  [.composite 17, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3032714277773 8 7, .composite 2, .composite 1019, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3032742141509 7 4,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 61, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 277, .composite 2, .composite 383, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 1051,
   .composite 2, .composite 3, .composite 2, .witness 3032860563113 2 4, .composite 2,
   .composite 439, .composite 2, .composite 3, .composite 2, .witness 3032881461193 11 4,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3032923257779 10 4, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 3032965054657 2 5, .composite 2,
   .composite 43, .composite 2, .composite 3, .composite 2, .witness 3032985953147 10 4,
   .composite 2, .composite 31, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 73, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 967,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .witness 3033076514161 2 7, .composite 2, .composite 3, .composite 2, .composite 491,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 83, .composite 2]

private theorem checked1741463 : adjacentBlockCheck known1741463 1741463 rows1741463 = true := by decide +kernel
private theorem block1741463 (m : ℕ) (low : 1741463 ≤ m) (high : m < 1741591)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1741463 primes1741463 1741463 rows1741463 checked1741463 m low high prime

private def known1741591 : List ℕ := [3033181009601, 3033201908641, 3033215841707, 3033348205357, 3033369104663, 3033473605949, 3033494506187, 3033508439281, 3033515406589]
private theorem primes1741591 : known1741591.Forall Nat.Prime :=
  ⟨p3033181009601, p3033201908641, p3033215841707, p3033348205357, p3033369104663, p3033473605949, p3033494506187, p3033508439281, p3033515406589⟩

private def rows1741591 : List Row :=
  [.composite 173, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 157, .composite 2, .witness 3033181009601 2 4, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 3033201908641 13 4, .composite 2,
   .composite 3, .composite 2, .witness 3033215841707 10 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 37, .composite 2, .composite 3, .composite 2,
   .composite 787, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 1103, .composite 2, .composite 41, .composite 2,
   .composite 3, .composite 2, .composite 167, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 3033348205357 5 8, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3033369104663 16 2, .composite 2, .composite 3, .composite 2,
   .composite 149, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 113, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 47, .composite 2,
   .composite 137, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3033473605949 7 4, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 3033494506187 10 4, .composite 2, .composite 3,
   .composite 2, .witness 3033508439281 11 8, .composite 2, .witness 3033515406589 5 4, .composite 2,
   .composite 3, .composite 2, .composite 521, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 569, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 271, .composite 2]

private theorem checked1741591 : adjacentBlockCheck known1741591 1741591 rows1741591 = true := by decide +kernel
private theorem block1741591 (m : ℕ) (low : 1741591 ≤ m) (high : m < 1741719)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1741591 primes1741591 1741591 rows1741591 checked1741591 m low high prime

private def known1741719 : List ℕ := [3033599008717, 3033661711057, 3033717446987, 3033801051959, 3033842854829, 3033891625223, 3033905559667, 3034010068127]
private theorem primes1741719 : known1741719.Forall Nat.Prime :=
  ⟨p3033599008717, p3033661711057, p3033717446987, p3033801051959, p3033842854829, p3033891625223, p3033905559667, p3034010068127⟩

private def rows1741719 : List Row :=
  [.composite 3, .composite 2, .composite 23, .composite 2, .witness 3033599008717 5 4,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 53, .composite 2, .witness 3033661711057 2 5, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .witness 3033717446987 10 4, .composite 2,
   .composite 997, .composite 2, .composite 3, .composite 2, .composite 181,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 227, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 809, .composite 2,
   .composite 3, .composite 2, .witness 3033801051959 4 2, .composite 2, .composite 419,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3033842854829 7 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 67, .composite 2, .composite 43, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3033891625223 4 5, .composite 2,
   .composite 3, .composite 2, .witness 3033905559667 10 2, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 89, .composite 2, .composite 3, .composite 2, .composite 739,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 97, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .witness 3034010068127 16 7, .composite 2, .composite 71,
   .composite 2, .composite 3, .composite 2]

private theorem checked1741719 : adjacentBlockCheck known1741719 1741719 rows1741719 = true := by decide +kernel
private theorem block1741719 (m : ℕ) (low : 1741719 ≤ m) (high : m < 1741847)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1741719 primes1741719 1741719 rows1741719 checked1741719 m low high prime

private def known1741847 : List ℕ := [3034135483103, 3034142450639, 3034184255827, 3034205158601, 3034226061407, 3034260899491, 3034455996907]
private theorem primes1741847 : known1741847.Forall Nat.Prime :=
  ⟨p3034135483103, p3034142450639, p3034184255827, p3034205158601, p3034226061407, p3034260899491, p3034455996907⟩

private def rows1741847 : List Row :=
  [.composite 199, .composite 2, .composite 37, .composite 2, .composite 3,
   .composite 2, .composite 73, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 47, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 3034135483103 4 5, .composite 2, .witness 3034142450639 4 2, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 503, .composite 2, .witness 3034184255827 10 2,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3034205158601 2 4, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 3034226061407 4 2, .composite 2, .composite 3, .composite 2,
   .composite 131, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .witness 3034260899491 10 5, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 281, .composite 2, .composite 31,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 409,
   .composite 2, .composite 67, .composite 2, .composite 3, .composite 2,
   .composite 173, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 577, .composite 2, .composite 3, .composite 2,
   .composite 41, .composite 2, .witness 3034455996907 10 2, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2]

private theorem checked1741847 : adjacentBlockCheck known1741847 1741847 rows1741847 = true := by decide +kernel
private theorem block1741847 (m : ℕ) (low : 1741847 ≤ m) (high : m < 1741975)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1741847 primes1741847 1741847 rows1741847 checked1741847 m low high prime

private def known1741975 : List ℕ := [3034490836387, 3034623228193, 3034637164421, 3034678973087, 3034741686589, 3034783495747, 3034832273833, 3034915894193]
private theorem primes1741975 : known1741975.Forall Nat.Prime :=
  ⟨p3034490836387, p3034623228193, p3034637164421, p3034678973087, p3034741686589, p3034783495747, p3034832273833, p3034915894193⟩

private def rows1741975 : List Row :=
  [.composite 5, .composite 2, .composite 3, .composite 2, .witness 3034490836387 10 2,
   .composite 2, .composite 163, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 977, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 229, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 499,
   .composite 2, .composite 691, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3034623228193 11 4, .composite 2, .composite 3,
   .composite 2, .witness 3034637164421 7 4, .composite 2, .composite 97, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 79,
   .composite 2, .composite 3, .composite 2, .witness 3034678973087 4 2, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 1129, .composite 2, .composite 3,
   .composite 2, .witness 3034741686589 5 4, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 53, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .witness 3034783495747 10 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 37, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3034832273833 11 4, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 83, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .composite 59, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 61,
   .composite 2, .witness 3034915894193 2 4, .composite 2]

private theorem checked1741975 : adjacentBlockCheck known1741975 1741975 rows1741975 = true := by decide +kernel
private theorem block1741975 (m : ℕ) (low : 1741975 ≤ m) (high : m < 1742103)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1741975 primes1741975 1741975 rows1741975 checked1741975 m low high prime

private def known1742103 : List ℕ := [3035124949897, 3035159792747, 3035166761927, 3035187667861, 3035250386801]
private theorem primes1742103 : known1742103.Forall Nat.Prime :=
  ⟨p3035124949897, p3035159792747, p3035166761927, p3035187667861, p3035250386801⟩

private def rows1742103 : List Row :=
  [.composite 3, .composite 2, .composite 5, .composite 2, .composite 31,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 523, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 461, .composite 2, .composite 3, .composite 2,
   .composite 479, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 41, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 719,
   .composite 2, .composite 3, .composite 2, .composite 233, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 47, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 883, .composite 2, .witness 3035124949897 2 5, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 3035159792747 10 8, .composite 2,
   .witness 3035166761927 4 2, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .witness 3035187667861 7 7, .composite 2, .composite 3, .composite 2,
   .composite 1153, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 241, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3035250386801 2 4,
   .composite 2, .composite 3, .composite 2, .composite 67, .composite 2,
   .composite 257, .composite 2, .composite 3, .composite 2, .composite 179,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 37, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2]

private theorem checked1742103 : adjacentBlockCheck known1742103 1742103 rows1742103 = true := by decide +kernel
private theorem block1742103 (m : ℕ) (low : 1742103 ≤ m) (high : m < 1742231)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1742103 primes1742103 1742103 rows1742103 checked1742103 m low high prime

private def known1742231 : List ℕ := [3035431577993, 3035473392109, 3035598835769, 3035619743137, 3035640651479, 3035745190741]
private theorem primes1742231 : known1742231.Forall Nat.Prime :=
  ⟨p3035431577993, p3035473392109, p3035598835769, p3035619743137, p3035640651479, p3035745190741⟩

private def rows1742231 : List Row :=
  [.composite 31, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 1109, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3035431577993 2 4, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .witness 3035473392109 5 4, .composite 2, .composite 379, .composite 2, .composite 3,
   .composite 2, .composite 383, .composite 2, .composite 53, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 347, .composite 2, .composite 3, .composite 2,
   .composite 29, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 3035598835769 2 8, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .witness 3035619743137 13 8, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3035640651479 4 2, .composite 2,
   .composite 167, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 43, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 1091, .composite 2, .composite 59, .composite 2,
   .composite 3, .composite 2, .composite 683, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3035745190741 7 7, .composite 2,
   .composite 733, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 89, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2]

private theorem checked1742231 : adjacentBlockCheck known1742231 1742231 rows1742231 = true := by decide +kernel
private theorem block1742231 (m : ℕ) (low : 1742231 ≤ m) (high : m < 1742359)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1742231 primes1742231 1742231 rows1742231 checked1742231 m low high prime

private def known1742359 : List ℕ := [3035814884819, 3035849732117, 3035898518677, 3035912457749, 3035933366371, 3035961244357, 3036003062129, 3036037910921, 3036107608223, 3036142456969, 3036191245649, 3036212155633]
private theorem primes1742359 : known1742359.Forall Nat.Prime :=
  ⟨p3035814884819, p3035849732117, p3035898518677, p3035912457749, p3035933366371, p3035961244357, p3036003062129, p3036037910921, p3036107608223, p3036142456969, p3036191245649, p3036212155633⟩

private def rows1742359 : List Row :=
  [.witness 3035814884819 10 4, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3035849732117 8 5, .composite 2, .composite 647, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .witness 3035898518677 5 4,
   .composite 2, .composite 3, .composite 2, .witness 3035912457749 7 4, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .witness 3035933366371 10 5,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 1319, .composite 2, .witness 3035961244357 5 8, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 29, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .witness 3036003062129 2 8,
   .composite 2, .composite 3, .composite 2, .composite 31, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3036037910921 2 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 47, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 73, .composite 2,
   .composite 3, .composite 2, .composite 37, .composite 2, .witness 3036107608223 4 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .witness 3036142456969 13 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 41, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3036191245649 2 8, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .witness 3036212155633 11 4,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 31, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 5, .composite 2]

private theorem checked1742359 : adjacentBlockCheck known1742359 1742359 rows1742359 = true := by decide +kernel
private theorem block1742359 (m : ℕ) (low : 1742359 ≤ m) (high : m < 1742487)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1742359 primes1742359 1742359 rows1742359 checked1742359 m low high prime

private def known1742487 : List ℕ := [3036295795007, 3036309734957, 3036351554641, 3036400345703, 3036435196273, 3036442166477, 3036525808907, 3036581571197, 3036623393059, 3036630363647]
private theorem primes1742487 : known1742487.Forall Nat.Prime :=
  ⟨p3036295795007, p3036309734957, p3036351554641, p3036400345703, p3036435196273, p3036442166477, p3036525808907, p3036581571197, p3036623393059, p3036630363647⟩

private def rows1742487 : List Row :=
  [.composite 3, .composite 2, .composite 7, .composite 2, .composite 599,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3036295795007 4 2, .composite 2, .composite 3, .composite 2, .witness 3036309734957 8 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .witness 3036351554641 11 8, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 421, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3036400345703 4 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .witness 3036435196273 11 4, .composite 2, .witness 3036442166477 8 5, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 349, .composite 2, .composite 3, .composite 2, .composite 541,
   .composite 2, .witness 3036525808907 10 4, .composite 2, .composite 3, .composite 2,
   .composite 127, .composite 2, .composite 449, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3036581571197 8 5, .composite 2, .composite 29,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3036623393059 10 7,
   .composite 2, .witness 3036630363647 4 2, .composite 2, .composite 3, .composite 2,
   .composite 193, .composite 2, .composite 877, .composite 2, .composite 3,
   .composite 2, .composite 31, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2]

private theorem checked1742487 : adjacentBlockCheck known1742487 1742487 rows1742487 = true := by decide +kernel
private theorem block1742487 (m : ℕ) (low : 1742487 ≤ m) (high : m < 1742615)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1742487 primes1742487 1742487 rows1742487 checked1742487 m low high prime

private def known1742615 : List ℕ := [3036714008663, 3036818566169, 3036860390261, 3036895243553, 3036923126267, 3036937067321, 3037006775399, 3037027686863, 3037041629519, 3037083454549, 3037111338139]
private theorem primes1742615 : known1742615.Forall Nat.Prime :=
  ⟨p3036714008663, p3036818566169, p3036860390261, p3036895243553, p3036923126267, p3036937067321, p3037006775399, p3037027686863, p3037041629519, p3037083454549, p3037111338139⟩

private def rows1742615 : List Row :=
  [.composite 5, .composite 2, .witness 3036714008663 4 5, .composite 2, .composite 3,
   .composite 2, .composite 419, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 337, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 163, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 29,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3036818566169 2 8, .composite 2, .composite 3,
   .composite 2, .composite 1201, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 3036860390261 7 4,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3036895243553 2 4,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3036923126267 10 4, .composite 2, .composite 3,
   .composite 2, .witness 3036937067321 2 8, .composite 2, .composite 59, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 53, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 3037006775399 4 2, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3037027686863 16 2, .composite 2, .composite 3,
   .composite 2, .witness 3037041629519 4 2, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 257, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .witness 3037083454549 7 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 73,
   .composite 2, .witness 3037111338139 10 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2]

private theorem checked1742615 : adjacentBlockCheck known1742615 1742615 rows1742615 = true := by decide +kernel
private theorem block1742615 (m : ℕ) (low : 1742615 ≤ m) (high : m < 1742743)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1742615 primes1742615 1742615 rows1742615 checked1742615 m low high prime

private def known1742743 : List ℕ := [3037188018841, 3037250758363, 3037257729509, 3037320469657, 3037383210469, 3037501722641, 3037564465151]
private theorem primes1742743 : known1742743.Forall Nat.Prime :=
  ⟨p3037188018841, p3037250758363, p3037257729509, p3037320469657, p3037383210469, p3037501722641, p3037564465151⟩

private def rows1742743 : List Row :=
  [.composite 911, .composite 2, .composite 3, .composite 2, .composite 43,
   .composite 2, .composite 409, .composite 2, .composite 3, .composite 2,
   .witness 3037188018841 2 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 613, .composite 2, .composite 353, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .witness 3037250758363 10 5, .composite 2,
   .witness 3037257729509 7 4, .composite 2, .composite 3, .composite 2, .composite 137,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .witness 3037320469657 2 5, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 59, .composite 2,
   .composite 587, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .witness 3037383210469 5 4, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 127, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 593,
   .composite 2, .composite 3, .composite 2, .composite 61, .composite 2,
   .composite 43, .composite 2, .composite 3, .composite 2, .composite 71,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 3037501722641 2 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 181, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .witness 3037564465151 4 7, .composite 2,
   .composite 103, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 41, .composite 2]

private theorem checked1742743 : adjacentBlockCheck known1742743 1742743 rows1742743 = true := by decide +kernel
private theorem block1742743 (m : ℕ) (low : 1742743 ≤ m) (high : m < 1742871)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1742743 primes1742743 1742743 rows1742743 checked1742743 m low high prime

private def known1742871 : List ℕ := [3037676009227, 3037696924033, 3037710867407, 3037843321561, 3037864244587, 3037940934937, 3037947906839, 3038010654067]
private theorem primes1742871 : known1742871.Forall Nat.Prime :=
  ⟨p3037676009227, p3037696924033, p3037710867407, p3037843321561, p3037864244587, p3037940934937, p3037947906839, p3038010654067⟩

private def rows1742871 : List Row :=
  [.composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 641, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 89, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .witness 3037676009227 10 7, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .witness 3037696924033 2 7, .composite 2,
   .composite 3, .composite 2, .witness 3037710867407 4 2, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 859, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 139, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 29, .composite 2,
   .composite 3, .composite 2, .composite 1237, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .witness 3037843321561 2 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3037864244587 10 7, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 61, .composite 2, .composite 3,
   .composite 2, .composite 101, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3037940934937 2 5, .composite 2,
   .witness 3037947906839 4 2, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 79, .composite 2, .composite 3, .composite 2,
   .composite 347, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .witness 3038010654067 10 2, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked1742871 : adjacentBlockCheck known1742871 1742871 rows1742871 = true := by decide +kernel
private theorem block1742871 (m : ℕ) (low : 1742871 ≤ m) (high : m < 1742999)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1742871 primes1742871 1742871 rows1742871 checked1742871 m low high prime

private def known1742999 : List ℕ := [3038045513981, 3038094318167, 3038108262193, 3038129178349, 3038157066577, 3038212844201, 3038254677473, 3038282566037, 3038442930749]
private theorem primes1742999 : known1742999.Forall Nat.Prime :=
  ⟨p3038045513981, p3038094318167, p3038108262193, p3038129178349, p3038157066577, p3038212844201, p3038254677473, p3038282566037, p3038442930749⟩

private def rows1742999 : List Row :=
  [.witness 3038045513981 7 4, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 53, .composite 2, .witness 3038094318167 4 2,
   .composite 2, .composite 3, .composite 2, .witness 3038108262193 11 4, .composite 2,
   .composite 109, .composite 2, .composite 3, .composite 2, .witness 3038129178349 7 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 373, .composite 2, .witness 3038157066577 14 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 281,
   .composite 2, .composite 3, .composite 2, .witness 3038212844201 2 4, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3038254677473 2 4, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3038282566037 7 8, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 233,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 83,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 47, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 313, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .composite 29,
   .composite 2, .composite 3, .composite 2, .composite 37, .composite 2,
   .composite 389, .composite 2, .composite 3, .composite 2, .witness 3038442930749 7 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 71, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2]

private theorem checked1742999 : adjacentBlockCheck known1742999 1742999 rows1742999 = true := by decide +kernel
private theorem block1742999 (m : ℕ) (low : 1742999 ≤ m) (high : m < 1743127)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1742999 primes1742999 1742999 rows1742999 checked1742999 m low high prime

private def known1743127 : List ℕ := [3038491738127, 3038547517921, 3038568436199, 3038673021421, 3038819454829, 3038847346429, 3038861292287, 3038889184073]
private theorem primes1743127 : known1743127.Forall Nat.Prime :=
  ⟨p3038491738127, p3038547517921, p3038568436199, p3038673021421, p3038819454829, p3038847346429, p3038861292287, p3038889184073⟩

private def rows1743127 : List Row :=
  [.witness 3038491738127 4 2, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 67, .composite 2, .composite 3,
   .composite 2, .witness 3038547517921 11 8, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3038568436199 4 2, .composite 2, .composite 149,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 73, .composite 2, .composite 991, .composite 2, .composite 3,
   .composite 2, .composite 643, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3038673021421 17 10, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 97, .composite 2, .composite 3, .composite 2, .composite 223,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 139, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 181,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3038819454829 5 4,
   .composite 2, .composite 31, .composite 2, .composite 3, .composite 2,
   .composite 397, .composite 2, .witness 3038847346429 5 4, .composite 2, .composite 3,
   .composite 2, .witness 3038861292287 4 2, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .witness 3038889184073 2 4,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 113,
   .composite 2, .composite 197, .composite 2]

private theorem checked1743127 : adjacentBlockCheck known1743127 1743127 rows1743127 = true := by decide +kernel
private theorem block1743127 (m : ℕ) (low : 1743127 ≤ m) (high : m < 1743255)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1743127 primes1743127 1743127 rows1743127 checked1743127 m low high prime

private def known1743255 : List ℕ := [3038993779433, 3039035618077, 3039154162463, 3039237842237, 3039279682597, 3039300602803]
private theorem primes1743255 : known1743255.Forall Nat.Prime :=
  ⟨p3038993779433, p3039035618077, p3039154162463, p3039237842237, p3039279682597, p3039300602803⟩

private def rows1743255 : List Row :=
  [.composite 3, .composite 2, .composite 191, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 43, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .witness 3038993779433 2 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .composite 179, .composite 2, .witness 3039035618077 5 4, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 547,
   .composite 2, .composite 3, .composite 2, .composite 79, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 467, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .witness 3039154162463 4 5, .composite 2, .composite 61,
   .composite 2, .composite 3, .composite 2, .composite 769, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 1163, .composite 2, .composite 3,
   .composite 2, .witness 3039237842237 8 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 31, .composite 2, .composite 43,
   .composite 2, .composite 3, .composite 2, .witness 3039279682597 5 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3039300602803 10 5,
   .composite 2, .composite 41, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 1013, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2]

private theorem checked1743255 : adjacentBlockCheck known1743255 1743255 rows1743255 = true := by decide +kernel
private theorem block1743255 (m : ℕ) (low : 1743255 ≤ m) (high : m < 1743383)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1743255 primes1743255 1743255 rows1743255 checked1743255 m low high prime

private def known1743383 : List ℕ := [3039433099601, 3039509809393, 3039558625463, 3039572572961, 3039642310829, 3039656258501, 3039663232189, 3039698101703, 3039746917133, 3039760866911]
private theorem primes1743383 : known1743383.Forall Nat.Prime :=
  ⟨p3039433099601, p3039509809393, p3039558625463, p3039572572961, p3039642310829, p3039656258501, p3039663232189, p3039698101703, p3039746917133, p3039760866911⟩

private def rows1743383 : List Row :=
  [.composite 19, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 269, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3039433099601 2 4,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 37, .composite 2, .composite 3, .composite 2, .composite 67,
   .composite 2, .composite 31, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3039509809393 2 7, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 709, .composite 2,
   .witness 3039558625463 4 5, .composite 2, .composite 3, .composite 2, .witness 3039572572961 2 4,
   .composite 2, .composite 199, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 149, .composite 2, .composite 29, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3039642310829 7 4,
   .composite 2, .composite 3, .composite 2, .witness 3039656258501 7 4, .composite 2,
   .witness 3039663232189 7 7, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 3039698101703 4 5, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 131, .composite 2, .composite 103, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3039746917133 17 8,
   .composite 2, .composite 3, .composite 2, .witness 3039760866911 4 7, .composite 2,
   .composite 211, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 881, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2]

private theorem checked1743383 : adjacentBlockCheck known1743383 1743383 rows1743383 = true := by decide +kernel
private theorem block1743383 (m : ℕ) (low : 1743383 ≤ m) (high : m < 1743511)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1743383 primes1743383 1743383 rows1743383 checked1743383 m low high prime

private def known1743511 : List ℕ := [3039851529287, 3039872451289, 3039886399709, 3039893373821, 3039991012061, 3040032857759, 3040102600753, 3040116549647, 3040144447181, 3040186293761, 3040242089597, 3040249063991]
private theorem primes1743511 : known1743511.Forall Nat.Prime :=
  ⟨p3039851529287, p3039872451289, p3039886399709, p3039893373821, p3039991012061, p3040032857759, p3040102600753, p3040116549647, p3040144447181, p3040186293761, p3040242089597, p3040249063991⟩

private def rows1743511 : List Row :=
  [.composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3039851529287 4 2, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .witness 3039872451289 13 4, .composite 2, .composite 3,
   .composite 2, .witness 3039886399709 7 4, .composite 2, .witness 3039893373821 7 4, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 53, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 37, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 3039991012061 8 7, .composite 2, .composite 47, .composite 2,
   .composite 3, .composite 2, .composite 61, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3040032857759 4 2, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 127, .composite 2, .composite 3,
   .composite 2, .composite 227, .composite 2, .witness 3040102600753 2 7, .composite 2,
   .composite 3, .composite 2, .witness 3040116549647 4 2, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .witness 3040144447181 7 4, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .witness 3040186293761 2 4, .composite 2, .composite 3,
   .composite 2, .composite 367, .composite 2, .composite 1171, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3040242089597 8 5, .composite 2,
   .witness 3040249063991 4 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2]

private theorem checked1743511 : adjacentBlockCheck known1743511 1743511 rows1743511 = true := by decide +kernel
private theorem block1743511 (m : ℕ) (low : 1743511 ≤ m) (high : m < 1743639)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1743511 primes1743511 1743511 rows1743511 checked1743511 m low high prime

private def known1743639 : List ℕ := [3040283936827, 3040346708059, 3040353682909, 3040388556229, 3040493172781, 3040535026181, 3040583850349, 3040618725107, 3040625700109, 3040702425119]
private theorem primes1743639 : known1743639.Forall Nat.Prime :=
  ⟨p3040283936827, p3040346708059, p3040353682909, p3040388556229, p3040493172781, p3040535026181, p3040583850349, p3040618725107, p3040625700109, p3040702425119⟩

private def rows1743639 : List Row :=
  [.composite 3, .composite 2, .witness 3040283936827 10 2, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 53, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3040346708059 10 7, .composite 2, .witness 3040353682909 5 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 173, .composite 2,
   .composite 3, .composite 2, .witness 3040388556229 5 4, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 29,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 41, .composite 2, .composite 433, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 251, .composite 2,
   .composite 3, .composite 2, .witness 3040493172781 17 10, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .witness 3040535026181 8 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 31, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3040583850349 7 7, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 929,
   .composite 2, .composite 3, .composite 2, .witness 3040618725107 10 4, .composite 2,
   .witness 3040625700109 5 4, .composite 2, .composite 3, .composite 2, .composite 673,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 73, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 937, .composite 2,
   .composite 3, .composite 2, .witness 3040702425119 4 2, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2]

private theorem checked1743639 : adjacentBlockCheck known1743639 1743639 rows1743639 = true := by decide +kernel
private theorem block1743639 (m : ℕ) (low : 1743639 ≤ m) (high : m < 1743767)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1743639 primes1743639 1743639 rows1743639 checked1743639 m low high prime

private def known1743767 : List ℕ := [3040814026841, 3040848902801, 3040876803709, 3040918655251, 3040932605903, 3040939578163, 3041016310147, 3041079089159, 3041086064617, 3041120939137]
private theorem primes1743767 : known1743767.Forall Nat.Prime :=
  ⟨p3040814026841, p3040848902801, p3040876803709, p3040918655251, p3040932605903, p3040939578163, p3041016310147, p3041079089159, p3041086064617, p3041120939137⟩

private def rows1743767 : List Row :=
  [.composite 79, .composite 2, .composite 97, .composite 2, .composite 3,
   .composite 2, .composite 37, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 43, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 521, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 3040814026841 2 4, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .witness 3040848902801 2 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .witness 3040876803709 5 4,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 317, .composite 2, .composite 3, .composite 2, .composite 743,
   .composite 2, .witness 3040918655251 10 5, .composite 2, .composite 3, .composite 2,
   .witness 3040932605903 4 5, .composite 2, .witness 3040939578163 10 10, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3041016310147 10 2,
   .composite 2, .composite 41, .composite 2, .composite 3, .composite 2,
   .composite 29, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3041079089159 4 2, .composite 2, .witness 3041086064617 2 5,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .witness 3041120939137 2 10,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .composite 389, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 103, .composite 2]

private theorem checked1743767 : adjacentBlockCheck known1743767 1743767 rows1743767 = true := by decide +kernel
private theorem block1743767 (m : ℕ) (low : 1743767 ≤ m) (high : m < 1743895)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1743767 primes1743767 1743767 rows1743767 checked1743767 m low high prime

private def known1743895 : List ℕ := [3041253478499, 3041267429909, 3041330211473, 3041434848817, 3041560415987, 3041567392037]
private theorem primes1743895 : known1743895.Forall Nat.Prime :=
  ⟨p3041253478499, p3041267429909, p3041330211473, p3041434848817, p3041560415987, p3041567392037⟩

private def rows1743895 : List Row :=
  [.composite 5, .composite 2, .composite 3, .composite 2, .composite 151,
   .composite 2, .composite 503, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 83, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 3041253478499 10 4,
   .composite 2, .composite 3, .composite 2, .witness 3041267429909 7 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .witness 3041330211473 2 4, .composite 2, .composite 67, .composite 2,
   .composite 3, .composite 2, .composite 487, .composite 2, .composite 401,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 1217, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 31, .composite 2, .composite 3,
   .composite 2, .witness 3041434848817 2 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 587, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 239, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 179, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 131, .composite 2,
   .composite 3, .composite 2, .witness 3041560415987 10 4, .composite 2, .witness 3041567392037 8 5,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 1123,
   .composite 2, .composite 23, .composite 2]

private theorem checked1743895 : adjacentBlockCheck known1743895 1743895 rows1743895 = true := by decide +kernel
private theorem block1743895 (m : ℕ) (low : 1743895 ≤ m) (high : m < 1744023)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1743895 primes1743895 1743895 rows1743895 checked1743895 m low high prime

private def known1744023 : List ℕ := [3041630176709, 3041706914357, 3041755747957, 3041839463389, 3041874345347, 3041895274597, 3041923180319, 3042020851301]
private theorem primes1744023 : known1744023.Forall Nat.Prime :=
  ⟨p3041630176709, p3041706914357, p3041755747957, p3041839463389, p3041874345347, p3041895274597, p3041923180319, p3042020851301⟩

private def rows1744023 : List Row :=
  [.composite 3, .composite 2, .composite 5, .composite 2, .witness 3041630176709 7 4,
   .composite 2, .composite 3, .composite 2, .composite 29, .composite 2,
   .composite 139, .composite 2, .composite 3, .composite 2, .composite 43,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3041706914357 8 5, .composite 2, .composite 61, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .witness 3041755747957 5 4, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 37, .composite 2, .composite 3, .composite 2,
   .composite 727, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 83, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3041839463389 7 7,
   .composite 2, .composite 3, .composite 2, .composite 31, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .witness 3041874345347 10 4,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 3041895274597 5 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 109, .composite 2, .witness 3041923180319 4 2, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 241,
   .composite 2, .composite 3, .composite 2, .composite 463, .composite 2,
   .composite 43, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 283, .composite 2, .composite 3, .composite 2,
   .composite 89, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3042020851301 7 4, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 29,
   .composite 2, .composite 3, .composite 2]

private theorem checked1744023 : adjacentBlockCheck known1744023 1744023 rows1744023 = true := by decide +kernel
private theorem block1744023 (m : ℕ) (low : 1744023 ≤ m) (high : m < 1744151)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1744023 primes1744023 1744023 rows1744023 checked1744023 m low high prime

private def known1744151 : List ℕ := [3042062710723, 3042188290961, 3042278989129, 3042341781359, 3042383643041, 3042397596989, 3042446436101, 3042488298361]
private theorem primes1744151 : known1744151.Forall Nat.Prime :=
  ⟨p3042062710723, p3042188290961, p3042278989129, p3042341781359, p3042383643041, p3042397596989, p3042446436101, p3042488298361⟩

private def rows1744151 : List Row :=
  [.witness 3042062710723 10 5, .composite 2, .composite 31, .composite 2, .composite 3,
   .composite 2, .composite 97, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .composite 653, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 53, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 3042188290961 2 4, .composite 2, .composite 73, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 251, .composite 2,
   .composite 151, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 107, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 3042278989129 13 4, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 293, .composite 2,
   .witness 3042341781359 4 2, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 79, .composite 2, .witness 3042383643041 2 4, .composite 2, .composite 3,
   .composite 2, .witness 3042397596989 7 4, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .witness 3042446436101 7 4, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 577, .composite 2, .witness 3042488298361 2 7, .composite 2, .composite 3,
   .composite 2, .composite 31, .composite 2]

private theorem checked1744151 : adjacentBlockCheck known1744151 1744151 rows1744151 = true := by decide +kernel
private theorem block1744151 (m : ℕ) (low : 1744151 ≤ m) (high : m < 1744279)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1744151 primes1744151 1744151 rows1744151 checked1744151 m low high prime

private def known1744279 : List ℕ := [3042509228687, 3042544115509, 3042606910237, 3042627841801, 3042690637541, 3042781343353, 3042795298099, 3042802275673, 3042816230677, 3042920893589]
private theorem primes1744279 : known1744279.Forall Nat.Prime :=
  ⟨p3042509228687, p3042544115509, p3042606910237, p3042627841801, p3042690637541, p3042781343353, p3042795298099, p3042802275673, p3042816230677, p3042920893589⟩

private def rows1744279 : List Row :=
  [.witness 3042509228687 16 7, .composite 2, .composite 3, .composite 2, .composite 53,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3042544115509 5 4, .composite 2, .composite 37, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .witness 3042606910237 5 4, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3042627841801 2 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .witness 3042690637541 7 4, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 31, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 313, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3042781343353 11 4, .composite 2,
   .composite 3, .composite 2, .witness 3042795298099 10 7, .composite 2, .witness 3042802275673 11 4,
   .composite 2, .composite 3, .composite 2, .witness 3042816230677 5 4, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 659,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 43, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 3042920893589 7 4, .composite 2,
   .composite 71, .composite 2, .composite 3, .composite 2, .composite 191,
   .composite 2, .composite 5, .composite 2]

private theorem checked1744279 : adjacentBlockCheck known1744279 1744279 rows1744279 = true := by decide +kernel
private theorem block1744279 (m : ℕ) (low : 1744279 ≤ m) (high : m < 1744407)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1744279 primes1744279 1744279 rows1744279 checked1744279 m low high prime

private def known1744407 : List ℕ := [3043011602927, 3043032536039, 3043046490479, 3043074402457, 3043172091577, 3043255827047, 3043304673047, 3043339562849, 3043388409949]
private theorem primes1744407 : known1744407.Forall Nat.Prime :=
  ⟨p3043011602927, p3043032536039, p3043046490479, p3043074402457, p3043172091577, p3043255827047, p3043304673047, p3043339562849, p3043388409949⟩

private def rows1744407 : List Row :=
  [.composite 3, .composite 2, .composite 19, .composite 2, .composite 83,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 61, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 3043011602927 4 2, .composite 2, .composite 3, .composite 2,
   .composite 41, .composite 2, .witness 3043032536039 4 2, .composite 2, .composite 3,
   .composite 2, .witness 3043046490479 16 5, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 37, .composite 2, .witness 3043074402457 2 5,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 317,
   .composite 2, .composite 59, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 643, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3043172091577 14 4, .composite 2, .composite 233,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 1049, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .witness 3043255827047 4 2, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 47, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3043304673047 4 2, .composite 2, .composite 3, .composite 2, .composite 103,
   .composite 2, .composite 37, .composite 2, .composite 3, .composite 2,
   .witness 3043339562849 2 8, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 223, .composite 2, .witness 3043388409949 5 4,
   .composite 2, .composite 3, .composite 2]

private theorem checked1744407 : adjacentBlockCheck known1744407 1744407 rows1744407 = true := by decide +kernel
private theorem block1744407 (m : ℕ) (low : 1744407 ≤ m) (high : m < 1744535)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1744407 primes1744407 1744407 rows1744407 checked1744407 m low high prime

private def known1744535 : List ℕ := [3043430278321, 3043451213393, 3043486104419, 3043555887061, 3043569843877, 3043618692347, 3043660562837, 3043702433633, 3043779197447, 3043828047427]
private theorem primes1744535 : known1744535.Forall Nat.Prime :=
  ⟨p3043430278321, p3043451213393, p3043486104419, p3043555887061, p3043569843877, p3043618692347, p3043660562837, p3043702433633, p3043779197447, p3043828047427⟩

private def rows1744535 : List Row :=
  [.composite 5, .composite 2, .composite 379, .composite 2, .composite 3,
   .composite 2, .composite 71, .composite 2, .witness 3043430278321 11 8, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 3043451213393 2 4,
   .composite 2, .composite 3, .composite 2, .composite 29, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3043486104419 10 4,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 59, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .composite 83, .composite 2, .witness 3043555887061 7 7,
   .composite 2, .composite 3, .composite 2, .witness 3043569843877 5 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3043618692347 10 4, .composite 2, .composite 3,
   .composite 2, .composite 53, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 113, .composite 2, .witness 3043660562837 8 5,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .witness 3043702433633 2 4, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 73, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .witness 3043779197447 4 2, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 31,
   .composite 2, .composite 349, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3043828047427 10 7, .composite 2, .composite 3,
   .composite 2, .composite 37, .composite 2]

private theorem checked1744535 : adjacentBlockCheck known1744535 1744535 rows1744535 = true := by decide +kernel
private theorem block1744535 (m : ℕ) (low : 1744535 ≤ m) (high : m < 1744663)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1744535 primes1744535 1744535 rows1744535 checked1744535 m low high prime

private def known1744663 : List ℕ := [3043848983401, 3043904812979, 3043967621789, 3044009494679, 3044058346727, 3044093241121, 3044163030023, 3044246779289]
private theorem primes1744663 : known1744663.Forall Nat.Prime :=
  ⟨p3043848983401, p3043904812979, p3043967621789, p3044009494679, p3044058346727, p3044093241121, p3044163030023, p3044246779289⟩

private def rows1744663 : List Row :=
  [.witness 3043848983401 2 7, .composite 2, .composite 3, .composite 2, .composite 89,
   .composite 2, .composite 29, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3043904812979 10 4, .composite 2, .composite 307, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .witness 3043967621789 7 4,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 601, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3044009494679 4 2, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .witness 3044058346727 4 2, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 3044093241121 2 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 97, .composite 2, .composite 157, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 67,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .witness 3044163030023 16 2, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 211, .composite 2, .composite 3, .composite 2,
   .composite 109, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3044246779289 2 8,
   .composite 2, .composite 3, .composite 2, .composite 47, .composite 2,
   .composite 61, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 19, .composite 2]

private theorem checked1744663 : adjacentBlockCheck known1744663 1744663 rows1744663 = true := by decide +kernel
private theorem block1744663 (m : ℕ) (low : 1744663 ≤ m) (high : m < 1744791)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1744663 primes1744663 1744663 rows1744663 checked1744663 m low high prime

private def known1744791 : List ℕ := [3044302612847, 3044330529589, 3044386363411, 3044393342737, 3044532929497, 3044574806629, 3044595744961, 3044644601857]
private theorem primes1744791 : known1744791.Forall Nat.Prime :=
  ⟨p3044302612847, p3044330529589, p3044386363411, p3044393342737, p3044532929497, p3044574806629, p3044595744961, p3044644601857⟩

private def rows1744791 : List Row :=
  [.composite 3, .composite 2, .witness 3044302612847 4 2, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 3044330529589 5 4, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 59, .composite 2, .composite 3, .composite 2,
   .composite 43, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 3044386363411 10 5, .composite 2, .witness 3044393342737 2 5, .composite 2,
   .composite 3, .composite 2, .composite 277, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 41, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 23, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3044532929497 14 4, .composite 2,
   .composite 769, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 139, .composite 2, .composite 3, .composite 2,
   .witness 3044574806629 5 4, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .witness 3044595744961 2 7, .composite 2, .composite 353, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 1021, .composite 2,
   .witness 3044644601857 2 5, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 29, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 503, .composite 2, .composite 83, .composite 2,
   .composite 3, .composite 2, .composite 193, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked1744791 : adjacentBlockCheck known1744791 1744791 rows1744791 = true := by decide +kernel
private theorem block1744791 (m : ℕ) (low : 1744791 ≤ m) (high : m < 1744919)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1744791 primes1744791 1744791 rows1744791 checked1744791 m low high prime

theorem group1740823 (m : ℕ) (low : 1740823 ≤ m) (high : m < 1744919)
    (prime : m.Prime) : AdjacentRepresented m := by
  by_cases h1742871 : m < 1742871
  ·
    by_cases h1741847 : m < 1741847
    ·
      by_cases h1741335 : m < 1741335
      ·
        by_cases h1741079 : m < 1741079
        ·
          by_cases h1740951 : m < 1740951
          ·
            exact block1740823 m low h1740951 prime
          ·
            exact block1740951 m (Nat.le_of_not_gt h1740951) h1741079 prime
        ·
          by_cases h1741207 : m < 1741207
          ·
            exact block1741079 m (Nat.le_of_not_gt h1741079) h1741207 prime
          ·
            exact block1741207 m (Nat.le_of_not_gt h1741207) h1741335 prime
      ·
        by_cases h1741591 : m < 1741591
        ·
          by_cases h1741463 : m < 1741463
          ·
            exact block1741335 m (Nat.le_of_not_gt h1741335) h1741463 prime
          ·
            exact block1741463 m (Nat.le_of_not_gt h1741463) h1741591 prime
        ·
          by_cases h1741719 : m < 1741719
          ·
            exact block1741591 m (Nat.le_of_not_gt h1741591) h1741719 prime
          ·
            exact block1741719 m (Nat.le_of_not_gt h1741719) h1741847 prime
    ·
      by_cases h1742359 : m < 1742359
      ·
        by_cases h1742103 : m < 1742103
        ·
          by_cases h1741975 : m < 1741975
          ·
            exact block1741847 m (Nat.le_of_not_gt h1741847) h1741975 prime
          ·
            exact block1741975 m (Nat.le_of_not_gt h1741975) h1742103 prime
        ·
          by_cases h1742231 : m < 1742231
          ·
            exact block1742103 m (Nat.le_of_not_gt h1742103) h1742231 prime
          ·
            exact block1742231 m (Nat.le_of_not_gt h1742231) h1742359 prime
      ·
        by_cases h1742615 : m < 1742615
        ·
          by_cases h1742487 : m < 1742487
          ·
            exact block1742359 m (Nat.le_of_not_gt h1742359) h1742487 prime
          ·
            exact block1742487 m (Nat.le_of_not_gt h1742487) h1742615 prime
        ·
          by_cases h1742743 : m < 1742743
          ·
            exact block1742615 m (Nat.le_of_not_gt h1742615) h1742743 prime
          ·
            exact block1742743 m (Nat.le_of_not_gt h1742743) h1742871 prime
  ·
    by_cases h1743895 : m < 1743895
    ·
      by_cases h1743383 : m < 1743383
      ·
        by_cases h1743127 : m < 1743127
        ·
          by_cases h1742999 : m < 1742999
          ·
            exact block1742871 m (Nat.le_of_not_gt h1742871) h1742999 prime
          ·
            exact block1742999 m (Nat.le_of_not_gt h1742999) h1743127 prime
        ·
          by_cases h1743255 : m < 1743255
          ·
            exact block1743127 m (Nat.le_of_not_gt h1743127) h1743255 prime
          ·
            exact block1743255 m (Nat.le_of_not_gt h1743255) h1743383 prime
      ·
        by_cases h1743639 : m < 1743639
        ·
          by_cases h1743511 : m < 1743511
          ·
            exact block1743383 m (Nat.le_of_not_gt h1743383) h1743511 prime
          ·
            exact block1743511 m (Nat.le_of_not_gt h1743511) h1743639 prime
        ·
          by_cases h1743767 : m < 1743767
          ·
            exact block1743639 m (Nat.le_of_not_gt h1743639) h1743767 prime
          ·
            exact block1743767 m (Nat.le_of_not_gt h1743767) h1743895 prime
    ·
      by_cases h1744407 : m < 1744407
      ·
        by_cases h1744151 : m < 1744151
        ·
          by_cases h1744023 : m < 1744023
          ·
            exact block1743895 m (Nat.le_of_not_gt h1743895) h1744023 prime
          ·
            exact block1744023 m (Nat.le_of_not_gt h1744023) h1744151 prime
        ·
          by_cases h1744279 : m < 1744279
          ·
            exact block1744151 m (Nat.le_of_not_gt h1744151) h1744279 prime
          ·
            exact block1744279 m (Nat.le_of_not_gt h1744279) h1744407 prime
      ·
        by_cases h1744663 : m < 1744663
        ·
          by_cases h1744535 : m < 1744535
          ·
            exact block1744407 m (Nat.le_of_not_gt h1744407) h1744535 prime
          ·
            exact block1744535 m (Nat.le_of_not_gt h1744535) h1744663 prime
        ·
          by_cases h1744791 : m < 1744791
          ·
            exact block1744663 m (Nat.le_of_not_gt h1744663) h1744791 prime
          ·
            exact block1744791 m (Nat.le_of_not_gt h1744791) high prime


end AdjacentData
end SunA154258.SquareCertificate
