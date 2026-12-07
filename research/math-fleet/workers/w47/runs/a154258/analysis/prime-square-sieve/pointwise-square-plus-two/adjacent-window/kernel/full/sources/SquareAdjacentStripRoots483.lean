import AdjacentCertificate
import SquareAdjacentStripPrimesD02S128
import SquareAdjacentStripPrimesD03S207
import SquareAdjacentStripPrimesD03S208
import SquareAdjacentStripPrimesD04S138
import SquareAdjacentStripPrimesD05S051
import SquareAdjacentStripPrimesD06S013
import SquareAdjacentStripPrimesD07S002

namespace SunA154258.SquareCertificate
namespace AdjacentData

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private def known1978391 : List ℕ := [3914038861633, 3914110084741, 3914149653229, 3914157566909, 3914181308039, 3914197135481, 3914220876481, 3914228790473, 3914315842273, 3914339583907, 3914489949037]
private theorem primes1978391 : known1978391.Forall Nat.Prime :=
  ⟨p3914038861633, p3914110084741, p3914149653229, p3914157566909, p3914181308039, p3914197135481, p3914220876481, p3914228790473, p3914315842273, p3914339583907, p3914489949037⟩

private def rows1978391 : List Row :=
  [.composite 23, .composite 2, .witness 3914038861633 14 8, .composite 2, .composite 3,
   .composite 2, .composite 79, .composite 2, .composite 463, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .witness 3914110084741 7 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 3914149653229 5 4, .composite 2, .witness 3914157566909 7 4, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .witness 3914181308039 4 2, .composite 2,
   .composite 3, .composite 2, .witness 3914197135481 2 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3914220876481 13 4, .composite 2,
   .witness 3914228790473 2 4, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 59, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 283, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 3914315842273 11 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3914339583907 10 2, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 349, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 547, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3914489949037 5 4, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 31, .composite 2, .composite 3,
   .composite 2, .composite 113, .composite 2]

private theorem checked1978391 : adjacentBlockCheck known1978391 1978391 rows1978391 = true := by decide +kernel
private theorem block1978391 (m : ℕ) (low : 1978391 ≤ m) (high : m < 1978519)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1978391 primes1978391 1978391 rows1978391 checked1978391 m low high prime

private def known1978519 : List ℕ := [3914553261517, 3914584917883, 3914624488673, 3914727373477, 3914814430913, 3914822345111, 3914846088397, 3914980634141]
private theorem primes1978519 : known1978519.Forall Nat.Prime :=
  ⟨p3914553261517, p3914584917883, p3914624488673, p3914727373477, p3914814430913, p3914822345111, p3914846088397, p3914980634141⟩

private def rows1978519 : List Row :=
  [.composite 73, .composite 2, .composite 3, .composite 2, .witness 3914553261517 5 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .witness 3914584917883 10 5, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .witness 3914624488673 2 4, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 211, .composite 2,
   .composite 263, .composite 2, .composite 3, .composite 2, .composite 151,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3914727373477 5 4, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 439,
   .composite 2, .composite 3, .composite 2, .composite 67, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 29,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3914814430913 2 4, .composite 2, .witness 3914822345111 4 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3914846088397 5 4, .composite 2,
   .composite 3, .composite 2, .composite 173, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 919, .composite 2,
   .composite 743, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 41, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 3914980634141 7 4, .composite 2, .composite 251,
   .composite 2, .composite 3, .composite 2, .composite 31, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 257,
   .composite 2, .composite 5, .composite 2]

private theorem checked1978519 : adjacentBlockCheck known1978519 1978519 rows1978519 = true := by decide +kernel
private theorem block1978519 (m : ℕ) (low : 1978519 ≤ m) (high : m < 1978647)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1978519 primes1978519 1978519 rows1978519 checked1978519 m low high prime

private def known1978647 : List ℕ := [3915099352919, 3915107267473, 3915146840851, 3915202243789, 3915225988081, 3915289306657, 3915360540527, 3915415945061, 3915503010073, 3915534666431]
private theorem primes1978647 : known1978647.Forall Nat.Prime :=
  ⟨p3915099352919, p3915107267473, p3915146840851, p3915202243789, p3915225988081, p3915289306657, p3915360540527, p3915415945061, p3915503010073, p3915534666431⟩

private def rows1978647 : List Row :=
  [.composite 3, .composite 2, .composite 37, .composite 2, .composite 683,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 61, .composite 2, .composite 3, .composite 2, .witness 3915099352919 4 2,
   .composite 2, .witness 3915107267473 11 4, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 3915146840851 10 5, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3915202243789 7 7, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .witness 3915225988081 2 7, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .composite 97, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3915289306657 2 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 431,
   .composite 2, .composite 37, .composite 2, .composite 3, .composite 2,
   .witness 3915360540527 4 2, .composite 2, .composite 1187, .composite 2, .composite 3,
   .composite 2, .composite 103, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 3915415945061 7 4,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 47, .composite 2, .composite 3, .composite 2, .composite 107,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .witness 3915503010073 11 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .witness 3915534666431 16 10,
   .composite 2, .composite 3, .composite 2]

private theorem checked1978647 : adjacentBlockCheck known1978647 1978647 rows1978647 = true := by decide +kernel
private theorem block1978647 (m : ℕ) (low : 1978647 ≤ m) (high : m < 1978775)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1978647 primes1978647 1978647 rows1978647 checked1978647 m low high prime

private def known1978775 : List ℕ := [3915645482393, 3915677143171, 3915843364757, 3915859195387, 3915954181033, 3915977927669, 3916009589711]
private theorem primes1978775 : known1978775.Forall Nat.Prime :=
  ⟨p3915645482393, p3915677143171, p3915843364757, p3915859195387, p3915954181033, p3915977927669, p3916009589711⟩

private def rows1978775 : List Row :=
  [.composite 5, .composite 2, .composite 587, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 127, .composite 2, .composite 229,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3915645482393 2 4,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3915677143171 10 5, .composite 2, .composite 3,
   .composite 2, .composite 73, .composite 2, .composite 857, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 709,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 193,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 47, .composite 2, .composite 389, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .witness 3915843364757 8 5,
   .composite 2, .composite 3, .composite 2, .witness 3915859195387 10 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 863,
   .composite 2, .composite 53, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 37, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .witness 3915954181033 11 4, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 3915977927669 7 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .witness 3916009589711 4 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 23, .composite 2, .composite 3,
   .composite 2, .composite 61, .composite 2]

private theorem checked1978775 : adjacentBlockCheck known1978775 1978775 rows1978775 = true := by decide +kernel
private theorem block1978775 (m : ℕ) (low : 1978775 ≤ m) (high : m < 1978903)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1978775 primes1978775 1978775 rows1978775 checked1978775 m low high prime

private def known1978903 : List ℕ := [3916080830273, 3916096661549, 3916152071327, 3916365798349, 3916413294023, 3916429126007]
private theorem primes1978903 : known1978903.Forall Nat.Prime :=
  ⟨p3916080830273, p3916096661549, p3916152071327, p3916365798349, p3916413294023, p3916429126007⟩

private def rows1978903 : List Row :=
  [.composite 43, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 3916080830273 2 4, .composite 2, .composite 3, .composite 2,
   .witness 3916096661549 7 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3916152071327 4 2,
   .composite 2, .composite 3, .composite 2, .composite 29, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 419,
   .composite 2, .composite 103, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 73,
   .composite 2, .composite 3, .composite 2, .composite 383, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 53,
   .composite 2, .composite 83, .composite 2, .composite 3, .composite 2,
   .composite 1381, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 67, .composite 2, .witness 3916365798349 5 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 3916413294023 4 5, .composite 2, .composite 3, .composite 2, .witness 3916429126007 4 2,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 31, .composite 2, .composite 827, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 131,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 61, .composite 2, .composite 3, .composite 2, .composite 991,
   .composite 2, .composite 13, .composite 2]

private theorem checked1978903 : adjacentBlockCheck known1978903 1978903 rows1978903 = true := by decide +kernel
private theorem block1978903 (m : ℕ) (low : 1978903 ≤ m) (high : m < 1979031)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1978903 primes1978903 1978903 rows1978903 checked1978903 m low high prime

private def known1979031 : List ℕ := [3916595363519, 3916642860577, 3916650776629, 3916666609241, 3916690357907, 3916714106573, 3916745771761, 3916840768199, 3916912016107, 3916951598621, 3916999097857, 3917007014447, 3917022847607, 3917030764189]
private theorem primes1979031 : known1979031.Forall Nat.Prime :=
  ⟨p3916595363519, p3916642860577, p3916650776629, p3916666609241, p3916690357907, p3916714106573, p3916745771761, p3916840768199, p3916912016107, p3916951598621, p3916999097857, p3917007014447, p3917022847607, p3917030764189⟩

private def rows1979031 : List Row :=
  [.composite 3, .composite 2, .composite 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3916595363519 4 2, .composite 2,
   .composite 127, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 3916642860577 2 5, .composite 2, .witness 3916650776629 7 7, .composite 2, .composite 3,
   .composite 2, .witness 3916666609241 2 4, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .witness 3916690357907 10 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3916714106573 8 7, .composite 2,
   .composite 31, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3916745771761 2 7, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 281, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 37, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 313, .composite 2,
   .witness 3916840768199 4 2, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 41, .composite 2, .composite 67, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 3916912016107 10 2, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3916951598621 7 4, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 1129, .composite 2, .composite 3, .composite 2,
   .witness 3916999097857 2 5, .composite 2, .witness 3917007014447 4 2, .composite 2, .composite 3,
   .composite 2, .witness 3917022847607 4 2, .composite 2, .witness 3917030764189 5 4, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked1979031 : adjacentBlockCheck known1979031 1979031 rows1979031 = true := by decide +kernel
private theorem block1979031 (m : ℕ) (low : 1979031 ≤ m) (high : m < 1979159)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1979031 primes1979031 1979031 rows1979031 checked1979031 m low high prime

private def known1979159 : List ℕ := [3917117847239, 3917141597251, 3917165347477, 3917189097719, 3917260347839, 3917268265661, 3917339517503, 3917363268263, 3917434520981, 3917474105953, 3917505774359, 3917553276739]
private theorem primes1979159 : known1979159.Forall Nat.Prime :=
  ⟨p3917117847239, p3917141597251, p3917165347477, p3917189097719, p3917260347839, p3917268265661, p3917339517503, p3917363268263, p3917434520981, p3917474105953, p3917505774359, p3917553276739⟩

private def rows1979159 : List Row :=
  [.composite 7, .composite 2, .composite 43, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 37, .composite 2,
   .composite 3, .composite 2, .witness 3917117847239 4 2, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 3917141597251 10 5, .composite 2,
   .composite 53, .composite 2, .composite 3, .composite 2, .witness 3917165347477 5 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3917189097719 4 2, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 179,
   .composite 2, .composite 3, .composite 2, .witness 3917260347839 16 5, .composite 2,
   .witness 3917268265661 7 4, .composite 2, .composite 3, .composite 2, .composite 227,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3917339517503 4 5, .composite 2,
   .composite 3, .composite 2, .composite 367, .composite 2, .witness 3917363268263 4 5,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 137, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .witness 3917434520981 7 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 3917474105953 2 7, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 61, .composite 2,
   .witness 3917505774359 4 2, .composite 2, .composite 3, .composite 2, .composite 59,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 29, .composite 2, .witness 3917553276739 10 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2]

private theorem checked1979159 : adjacentBlockCheck known1979159 1979159 rows1979159 = true := by decide +kernel
private theorem block1979159 (m : ℕ) (low : 1979159 ≤ m) (high : m < 1979287)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1979159 primes1979159 1979159 rows1979159 checked1979159 m low high prime

private def known1979287 : List ℕ := [3917592862679, 3917640365357, 3917695786481, 3917711621029, 3917719537889, 3917782876901, 3917814546221, 3917838298601, 3917862050659, 3917909555633, 3917972895761, 3918020401199, 3918075824491]
private theorem primes1979287 : known1979287.Forall Nat.Prime :=
  ⟨p3917592862679, p3917640365357, p3917695786481, p3917711621029, p3917719537889, p3917782876901, p3917814546221, p3917838298601, p3917862050659, p3917909555633, p3917972895761, p3918020401199, p3918075824491⟩

private def rows1979287 : List Row :=
  [.composite 19, .composite 2, .composite 3, .composite 2, .witness 3917592862679 4 2,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 101, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 3917640365357 7 8, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 163, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3917695786481 2 4, .composite 2, .composite 3, .composite 2, .witness 3917711621029 5 4,
   .composite 2, .witness 3917719537889 2 8, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 43, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3917782876901 7 4, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3917814546221 8 7, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .witness 3917838298601 2 4, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .witness 3917862050659 10 7, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 3917909555633 2 4,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 613, .composite 2, .composite 3, .composite 2, .composite 31,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 3917972895761 2 4, .composite 2, .composite 37, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3918020401199 4 2, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 719, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 3918075824491 10 5, .composite 2]

private theorem checked1979287 : adjacentBlockCheck known1979287 1979287 rows1979287 = true := by decide +kernel
private theorem block1979287 (m : ℕ) (low : 1979287 ≤ m) (high : m < 1979415)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1979287 primes1979287 1979287 rows1979287 checked1979287 m low high prime

private def known1979415 : List ℕ := [3918170836799, 3918186664549, 3918313357549, 3918376701097, 3918384615071, 3918447962971, 3918574652497]
private theorem primes1979415 : known1979415.Forall Nat.Prime :=
  ⟨p3918170836799, p3918186664549, p3918313357549, p3918376701097, p3918384615071, p3918447962971, p3918574652497⟩

private def rows1979415 : List Row :=
  [.composite 3, .composite 2, .composite 11, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 1093, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 821, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3918170836799 4 7, .composite 2, .composite 3,
   .composite 2, .witness 3918186664549 7 11, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .composite 631, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 151,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .witness 3918313357549 7 7, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 97,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3918376701097 2 5,
   .composite 2, .witness 3918384615071 16 10, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 509, .composite 2, .composite 79, .composite 2,
   .composite 3, .composite 2, .witness 3918447962971 10 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 137, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 541,
   .composite 2, .composite 41, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 499, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 3918574652497 2 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked1979415 : adjacentBlockCheck known1979415 1979415 rows1979415 = true := by decide +kernel
private theorem block1979415 (m : ℕ) (low : 1979415 ≤ m) (high : m < 1979543)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1979415 primes1979415 1979415 rows1979415 checked1979415 m low high prime

private def known1979543 : List ℕ := [3918590488823, 3918669666959, 3918709262159, 3918740935391, 3918851792873, 3918883466681]
private theorem primes1979543 : known1979543.Forall Nat.Prime :=
  ⟨p3918590488823, p3918669666959, p3918709262159, p3918740935391, p3918851792873, p3918883466681⟩

private def rows1979543 : List Row :=
  [.witness 3918590488823 4 5, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 103,
   .composite 2, .composite 3, .composite 2, .composite 179, .composite 2,
   .witness 3918669666959 16 10, .composite 2, .composite 3, .composite 2, .composite 31,
   .composite 2, .composite 29, .composite 2, .composite 3, .composite 2,
   .witness 3918709262159 4 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 3918740935391 4 7, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 181,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 41, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3918851792873 2 4, .composite 2, .composite 37, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3918883466681 2 4,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 809, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 173, .composite 2, .composite 449, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 113,
   .composite 2, .composite 3, .composite 2, .composite 811, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 571,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 1283, .composite 2]

private theorem checked1979543 : adjacentBlockCheck known1979543 1979543 rows1979543 = true := by decide +kernel
private theorem block1979543 (m : ℕ) (low : 1979543 ≤ m) (high : m < 1979671)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1979543 primes1979543 1979543 rows1979543 checked1979543 m low high prime

private def known1979671 : List ℕ := [3919144778893, 3919168536719, 3919263562367, 3919279398493, 3919303156667, 3919326905521, 3919374427069, 3919406102939, 3919501131527, 3919524888787]
private theorem primes1979671 : known1979671.Forall Nat.Prime :=
  ⟨p3919144778893, p3919168536719, p3919263562367, p3919279398493, p3919303156667, p3919326905521, p3919374427069, p3919406102939, p3919501131527, p3919524888787⟩

private def rows1979671 : List Row :=
  [.composite 257, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .witness 3919144778893 17 2, .composite 2, .composite 3,
   .composite 2, .composite 47, .composite 2, .witness 3919168536719 4 2, .composite 2,
   .composite 3, .composite 2, .composite 71, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 929, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 479, .composite 2, .composite 3, .composite 2,
   .composite 331, .composite 2, .witness 3919263562367 4 2, .composite 2, .composite 3,
   .composite 2, .witness 3919279398493 17 2, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 3919303156667 10 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3919326905521 2 11, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 401, .composite 2, .composite 3, .composite 2,
   .witness 3919374427069 5 4, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 3919406102939 10 4, .composite 2,
   .composite 3, .composite 2, .composite 31, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 37, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 41, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .witness 3919501131527 4 2, .composite 2, .composite 3,
   .composite 2, .composite 139, .composite 2, .witness 3919524888787 10 2, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 643, .composite 2]

private theorem checked1979671 : adjacentBlockCheck known1979671 1979671 rows1979671 = true := by decide +kernel
private theorem block1979671 (m : ℕ) (low : 1979671 ≤ m) (high : m < 1979799)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1979671 primes1979671 1979671 rows1979671 checked1979671 m low high prime

private def known1979799 : List ℕ := [3919635757237, 3919714949867, 3919968371819, 3919976291227, 3919992129793, 3920000049817, 3920047567913]
private theorem primes1979799 : known1979799.Forall Nat.Prime :=
  ⟨p3919635757237, p3919714949867, p3919968371819, p3919976291227, p3919992129793, p3920000049817, p3920047567913⟩

private def rows1979799 : List Row :=
  [.composite 3, .composite 2, .composite 29, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 3919635757237 5 4, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 107, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3919714949867 10 4, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 37,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 397, .composite 2, .composite 3, .composite 2, .composite 307,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 41, .composite 2, .composite 199, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .composite 97, .composite 2,
   .composite 971, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 937, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 3919968371819 10 4, .composite 2, .witness 3919976291227 10 7,
   .composite 2, .composite 3, .composite 2, .witness 3919992129793 14 8, .composite 2,
   .witness 3920000049817 14 4, .composite 2, .composite 3, .composite 2, .composite 101,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 23, .composite 2, .witness 3920047567913 2 4, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 29, .composite 2,
   .composite 3, .composite 2, .composite 53, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2]

private theorem checked1979799 : adjacentBlockCheck known1979799 1979799 rows1979799 = true := by decide +kernel
private theorem block1979799 (m : ℕ) (low : 1979799 ≤ m) (high : m < 1979927)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1979799 primes1979799 1979799 rows1979799 checked1979799 m low high prime

private def known1979927 : List ℕ := [3920166363461, 3920190122801, 3920372279881, 3920475240317, 3920491080509, 3920514840829, 3920522760937, 3920609882747]
private theorem primes1979927 : known1979927.Forall Nat.Prime :=
  ⟨p3920166363461, p3920190122801, p3920372279881, p3920475240317, p3920491080509, p3920514840829, p3920522760937, p3920609882747⟩

private def rows1979927 : List Row :=
  [.composite 157, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .witness 3920166363461 7 4,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3920190122801 2 4, .composite 2, .composite 3, .composite 2, .composite 587,
   .composite 2, .composite 617, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 181, .composite 2, .composite 3,
   .composite 2, .composite 421, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 47, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 71, .composite 2, .composite 3, .composite 2, .composite 37,
   .composite 2, .composite 89, .composite 2, .composite 3, .composite 2,
   .composite 193, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .witness 3920372279881 2 7, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .witness 3920475240317 8 5, .composite 2, .composite 3,
   .composite 2, .witness 3920491080509 7 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3920514840829 5 4, .composite 2, .witness 3920522760937 2 5,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 1223, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 641, .composite 2, .composite 3,
   .composite 2, .witness 3920609882747 10 4, .composite 2]

private theorem checked1979927 : adjacentBlockCheck known1979927 1979927 rows1979927 = true := by decide +kernel
private theorem block1979927 (m : ℕ) (low : 1979927 ≤ m) (high : m < 1980055)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1979927 primes1979927 1979927 rows1979927 checked1979927 m low high prime

private def known1980055 : List ℕ := [3920665324487, 3920689085309, 3920712844637, 3920752447901, 3920799970193, 3920807889937, 3920847492673, 3921069268339]
private theorem primes1980055 : known1980055.Forall Nat.Prime :=
  ⟨p3920665324487, p3920689085309, p3920712844637, p3920752447901, p3920799970193, p3920807889937, p3920847492673, p3921069268339⟩

private def rows1980055 : List Row :=
  [.composite 5, .composite 2, .composite 3, .composite 2, .composite 1217,
   .composite 2, .composite 97, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3920665324487 4 2, .composite 2, .composite 3,
   .composite 2, .composite 563, .composite 2, .witness 3920689085309 7 4, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .witness 3920712844637 17 4,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3920752447901 7 4,
   .composite 2, .composite 29, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 3920799970193 2 4, .composite 2, .witness 3920807889937 13 8, .composite 2,
   .composite 3, .composite 2, .composite 43, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .witness 3920847492673 11 4, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 71,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 263, .composite 2, .composite 3,
   .composite 2, .composite 83, .composite 2, .composite 53, .composite 2,
   .composite 3, .composite 2, .composite 311, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 29,
   .composite 2, .composite 283, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 47, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 229, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 3921069268339 10 7,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 1321,
   .composite 2, .composite 7, .composite 2]

private theorem checked1980055 : adjacentBlockCheck known1980055 1980055 rows1980055 = true := by decide +kernel
private theorem block1980055 (m : ℕ) (low : 1980055 ≤ m) (high : m < 1980183)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1980055 primes1980055 1980055 rows1980055 checked1980055 m low high prime

private def known1980183 : List ℕ := [3921156396473, 3921275208821, 3921298970713, 3921306892397, 3921322734211, 3921378180829, 3921441549143, 3921465312299, 3921512838949, 3921520699037, 3921544523509, 3921592050107]
private theorem primes1980183 : known1980183.Forall Nat.Prime :=
  ⟨p3921156396473, p3921275208821, p3921298970713, p3921306892397, p3921322734211, p3921378180829, p3921441549143, p3921465312299, p3921512838949, p3921520699037, p3921544523509, p3921592050107⟩

private def rows1980183 : List Row :=
  [.composite 3, .composite 2, .composite 5, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .witness 3921156396473 2 4, .composite 2,
   .composite 43, .composite 2, .composite 3, .composite 2, .composite 271,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 37, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 17, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 59,
   .composite 2, .composite 3, .composite 2, .witness 3921275208821 7 4, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3921298970713 14 8,
   .composite 2, .witness 3921306892397 8 5, .composite 2, .composite 3, .composite 2,
   .witness 3921322734211 10 5, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 53, .composite 2, .composite 157, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3921378180829 7 7,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 373,
   .composite 2, .composite 41, .composite 2, .composite 3, .composite 2,
   .witness 3921441549143 4 5, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3921465312299 10 4, .composite 2, .composite 73, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .witness 3921512838949 5 4, .composite 2,
   .witness 3921520699037 20 13, .composite 2, .composite 3, .composite 2, .composite 163,
   .composite 2, .witness 3921544523509 5 4, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 317, .composite 2, .witness 3921592050107 10 8, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2]

private theorem checked1980183 : adjacentBlockCheck known1980183 1980183 rows1980183 = true := by decide +kernel
private theorem block1980183 (m : ℕ) (low : 1980183 ≤ m) (high : m < 1980311)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1980183 primes1980183 1980183 rows1980183 checked1980183 m low high prime

private def known1980311 : List ℕ := [3921655420481, 3921734633567, 3921758397629, 3921798004429, 3921829690267, 3921853454677, 3921869297639, 3921916826669, 3921972277547, 3921988120793, 3922019807273, 3922035650567, 3922106945753]
private theorem primes1980311 : known1980311.Forall Nat.Prime :=
  ⟨p3921655420481, p3921734633567, p3921758397629, p3921798004429, p3921829690267, p3921853454677, p3921869297639, p3921916826669, p3921972277547, p3921988120793, p3922019807273, p3922035650567, p3922106945753⟩

private def rows1980311 : List Row :=
  [.composite 31, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .witness 3921655420481 2 4, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 173, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3921734633567 4 2, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .witness 3921758397629 7 4, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 3921798004429 7 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 149, .composite 2,
   .witness 3921829690267 10 2, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3921853454677 5 4, .composite 2, .composite 3, .composite 2,
   .witness 3921869297639 4 2, .composite 2, .composite 31, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 977, .composite 2,
   .composite 3, .composite 2, .witness 3921916826669 7 4, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3921972277547 10 4, .composite 2, .composite 3, .composite 2,
   .witness 3921988120793 2 4, .composite 2, .composite 71, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .witness 3922019807273 2 4, .composite 2,
   .composite 3, .composite 2, .witness 3922035650567 4 2, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 109, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .witness 3922106945753 2 4, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 1237, .composite 2]

private theorem checked1980311 : adjacentBlockCheck known1980311 1980311 rows1980311 = true := by decide +kernel
private theorem block1980311 (m : ℕ) (low : 1980311 ≤ m) (high : m < 1980439)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1980311 primes1980311 1980311 rows1980311 checked1980311 m low high prime

private def known1980439 : List ℕ := [3922154476241, 3922257459521, 3922344600901, 3922463431273, 3922471353001, 3922495119797]
private theorem primes1980439 : known1980439.Forall Nat.Prime :=
  ⟨p3922154476241, p3922257459521, p3922344600901, p3922463431273, p3922471353001, p3922495119797⟩

private def rows1980439 : List Row :=
  [.composite 29, .composite 2, .composite 3, .composite 2, .witness 3922154476241 2 4,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 307, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 83,
   .composite 2, .composite 3, .composite 2, .composite 647, .composite 2,
   .witness 3922257459521 2 8, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 191, .composite 2, .composite 829, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 61, .composite 2,
   .composite 3, .composite 2, .witness 3922344600901 7 7, .composite 2, .composite 383,
   .composite 2, .composite 3, .composite 2, .composite 29, .composite 2,
   .composite 37, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 101, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 3922463431273 2 7, .composite 2, .witness 3922471353001 11 8,
   .composite 2, .composite 3, .composite 2, .composite 857, .composite 2,
   .witness 3922495119797 8 5, .composite 2, .composite 3, .composite 2, .composite 47,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 467, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2, .composite 53, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 5, .composite 2]

private theorem checked1980439 : adjacentBlockCheck known1980439 1980439 rows1980439 = true := by decide +kernel
private theorem block1980439 (m : ℕ) (low : 1980439 ≤ m) (high : m < 1980567)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1980439 primes1980439 1980439 rows1980439 checked1980439 m low high prime

private def known1980567 : List ℕ := [3922685252921, 3922701097541, 3922804087997, 3922899158107, 3922922925707, 3923010070093, 3923017996913, 3923065532759]
private theorem primes1980567 : known1980567.Forall Nat.Prime :=
  ⟨p3922685252921, p3922701097541, p3922804087997, p3922899158107, p3922922925707, p3923010070093, p3923017996913, p3923065532759⟩

private def rows1980567 : List Row :=
  [.composite 3, .composite 2, .composite 883, .composite 2, .composite 59,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3922685252921 2 4, .composite 2, .composite 3, .composite 2, .witness 3922701097541 7 4,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 239, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3922804087997 7 8, .composite 2, .composite 3, .composite 2, .composite 139,
   .composite 2, .composite 29, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 43, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 3922899158107 10 2,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3922922925707 10 4, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 37, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3923010070093 19 4, .composite 2, .witness 3923017996913 2 4,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .witness 3923065532759 4 7, .composite 2, .composite 3, .composite 2,
   .composite 107, .composite 2, .composite 1231, .composite 2, .composite 3,
   .composite 2, .composite 31, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 59, .composite 2, .composite 23,
   .composite 2, .composite 3, .composite 2]

private theorem checked1980567 : adjacentBlockCheck known1980567 1980567 rows1980567 = true := by decide +kernel
private theorem block1980567 (m : ℕ) (low : 1980567 ≤ m) (high : m < 1980695)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1980567 primes1980567 1980567 rows1980567 checked1980567 m low high prime

private def known1980695 : List ℕ := [3923160605801, 3923176451357, 3923184374189, 3923200219837, 3923342831971, 3923366600939, 3923398293041, 3923414139109, 3923422062149, 3923461677451, 3923532985679, 3923604294041, 3923635987393, 3923651834017]
private theorem primes1980695 : known1980695.Forall Nat.Prime :=
  ⟨p3923160605801, p3923176451357, p3923184374189, p3923200219837, p3923342831971, p3923366600939, p3923398293041, p3923414139109, p3923422062149, p3923461677451, p3923532985679, p3923604294041, p3923635987393, p3923651834017⟩

private def rows1980695 : List Row :=
  [.composite 5, .composite 2, .witness 3923160605801 2 4, .composite 2, .composite 3,
   .composite 2, .witness 3923176451357 8 5, .composite 2, .witness 3923184374189 7 4, .composite 2,
   .composite 3, .composite 2, .witness 3923200219837 5 4, .composite 2, .composite 43,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 233, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 271,
   .composite 2, .composite 3, .composite 2, .witness 3923342831971 10 5, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3923366600939 10 4,
   .composite 2, .composite 41, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3923398293041 2 4, .composite 2, .composite 3,
   .composite 2, .witness 3923414139109 5 4, .composite 2, .witness 3923422062149 7 4, .composite 2,
   .composite 3, .composite 2, .composite 79, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 3923461677451 10 5, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 241,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .witness 3923532985679 4 2, .composite 2, .composite 103, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 571,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3923604294041 2 8,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3923635987393 11 4, .composite 2, .composite 3,
   .composite 2, .witness 3923651834017 2 5, .composite 2]

private theorem checked1980695 : adjacentBlockCheck known1980695 1980695 rows1980695 = true := by decide +kernel
private theorem block1980695 (m : ℕ) (low : 1980695 ≤ m) (high : m < 1980823)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1980695 primes1980695 1980695 rows1980695 checked1980695 m low high prime

private def known1980823 : List ℕ := [3923802377497, 3923818224743, 3923873689117, 3923960848147, 3923992542647, 3924008389919, 3924040084339, 3924079703039, 3924127245097, 3924151016369, 3924158940217]
private theorem primes1980823 : known1980823.Forall Nat.Prime :=
  ⟨p3923802377497, p3923818224743, p3923873689117, p3923960848147, p3923992542647, p3924008389919, p3924040084339, p3924079703039, p3924127245097, p3924151016369, p3924158940217⟩

private def rows1980823 : List Row :=
  [.composite 13, .composite 2, .composite 3, .composite 2, .composite 277,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .composite 41, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 577, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 131, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .witness 3923802377497 14 4, .composite 2, .composite 3, .composite 2,
   .witness 3923818224743 4 5, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 1151, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3923873689117 5 4,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 1061,
   .composite 2, .composite 139, .composite 2, .composite 3, .composite 2,
   .composite 599, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3923960848147 10 2, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3923992542647 4 2,
   .composite 2, .composite 3, .composite 2, .witness 3924008389919 4 2, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 461,
   .composite 2, .witness 3924040084339 10 7, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3924079703039 4 2, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 3924127245097 14 4, .composite 2,
   .composite 37, .composite 2, .composite 3, .composite 2, .witness 3924151016369 2 8,
   .composite 2, .witness 3924158940217 14 4, .composite 2]

private theorem checked1980823 : adjacentBlockCheck known1980823 1980823 rows1980823 = true := by decide +kernel
private theorem block1980823 (m : ℕ) (low : 1980823 ≤ m) (high : m < 1980951)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1980823 primes1980823 1980823 rows1980823 checked1980823 m low high prime

private def known1980951 : List ℕ := [3924293645837, 3924325342073, 3924507595361]
private theorem primes1980951 : known1980951.Forall Nat.Prime :=
  ⟨p3924293645837, p3924325342073, p3924507595361⟩

private def rows1980951 : List Row :=
  [.composite 3, .composite 2, .composite 13, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 29, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .composite 71, .composite 2, .composite 293, .composite 2, .composite 3,
   .composite 2, .composite 313, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .witness 3924293645837 7 8, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 67, .composite 2,
   .witness 3924325342073 2 4, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 19, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 47, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 991, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 29, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 17, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 379, .composite 2, .composite 3,
   .composite 2, .witness 3924507595361 2 4, .composite 2, .composite 997, .composite 2,
   .composite 3, .composite 2, .composite 59, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 89, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 757, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2]

private theorem checked1980951 : adjacentBlockCheck known1980951 1980951 rows1980951 = true := by decide +kernel
private theorem block1980951 (m : ℕ) (low : 1980951 ≤ m) (high : m < 1981079)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1980951 primes1980951 1980951 rows1980951 checked1980951 m low high prime

private def known1981079 : List ℕ := [3924681928483, 3924729474637, 3924753247777, 3924919661711, 3924967208593, 3924990983279, 3925030606537, 3925078154707, 3925157402377]
private theorem primes1981079 : known1981079.Forall Nat.Prime :=
  ⟨p3924681928483, p3924729474637, p3924753247777, p3924919661711, p3924967208593, p3924990983279, p3925030606537, p3925078154707, p3925157402377⟩

private def rows1981079 : List Row :=
  [.composite 41, .composite 2, .witness 3924681928483 10 5, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 53, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 3924729474637 5 4,
   .composite 2, .composite 3, .composite 2, .composite 47, .composite 2,
   .witness 3924753247777 2 5, .composite 2, .composite 3, .composite 2, .composite 1187,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 31, .composite 2,
   .composite 3, .composite 2, .composite 167, .composite 2, .composite 67,
   .composite 2, .composite 3, .composite 2, .composite 83, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 43, .composite 2, .witness 3924919661711 4 7, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .witness 3924967208593 14 8,
   .composite 2, .composite 3, .composite 2, .composite 137, .composite 2,
   .witness 3924990983279 4 2, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3925030606537 2 5, .composite 2, .composite 1279, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .witness 3925078154707 10 2, .composite 2, .composite 157,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 29,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .witness 3925157402377 2 5, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2]

private theorem checked1981079 : adjacentBlockCheck known1981079 1981079 rows1981079 = true := by decide +kernel
private theorem block1981079 (m : ℕ) (low : 1981079 ≤ m) (high : m < 1981207)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1981079 primes1981079 1981079 rows1981079 checked1981079 m low high prime

private def known1981207 : List ℕ := [3925300050149, 3925339675001, 3925418925227, 3925458550709, 3925537802201]
private theorem primes1981207 : known1981207.Forall Nat.Prime :=
  ⟨p3925300050149, p3925339675001, p3925418925227, p3925458550709, p3925537802201⟩

private def rows1981207 : List Row :=
  [.composite 439, .composite 2, .composite 3, .composite 2, .composite 1327,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 61, .composite 2, .composite 3,
   .composite 2, .composite 337, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 89, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3925300050149 7 4, .composite 2, .composite 3, .composite 2, .composite 31,
   .composite 2, .composite 11, .composite 2, .composite 3, .composite 2,
   .witness 3925339675001 2 4, .composite 2, .composite 557, .composite 2, .composite 3,
   .composite 2, .composite 149, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .composite 241,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3925418925227 10 4, .composite 2, .composite 3, .composite 2, .composite 151,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .witness 3925458550709 7 4, .composite 2, .composite 59, .composite 2, .composite 3,
   .composite 2, .composite 283, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3925537802201 2 4, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 31, .composite 2, .composite 3, .composite 2,
   .composite 431, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 37, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 107, .composite 2, .composite 359,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 127, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 17, .composite 2]

private theorem checked1981207 : adjacentBlockCheck known1981207 1981207 rows1981207 = true := by decide +kernel
private theorem block1981207 (m : ℕ) (low : 1981207 ≤ m) (high : m < 1981335)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1981207 primes1981207 1981207 rows1981207 checked1981207 m low high prime

private def known1981335 : List ℕ := [3925696307567, 3925743859417, 3925791412313, 3925918216439, 3925957847969, 3925981625261, 3926013326269, 3926060881987, 3926171842847]
private theorem primes1981335 : known1981335.Forall Nat.Prime :=
  ⟨p3925696307567, p3925743859417, p3925791412313, p3925918216439, p3925957847969, p3925981625261, p3926013326269, p3926060881987, p3926171842847⟩

private def rows1981335 : List Row :=
  [.composite 3, .composite 2, .witness 3925696307567 4 2, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3925743859417 14 4,
   .composite 2, .composite 179, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .witness 3925791412313 2 4, .composite 2, .composite 521, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 1039, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 47,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 37, .composite 2, .composite 3,
   .composite 2, .composite 67, .composite 2, .witness 3925918216439 16 10, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 3925957847969 2 8, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3925981625261 7 4,
   .composite 2, .composite 103, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3926013326269 17 5, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 1301, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 3926060881987 10 2,
   .composite 2, .composite 3, .composite 2, .composite 367, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 73,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 419, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .witness 3926171842847 4 2, .composite 2, .composite 83,
   .composite 2, .composite 3, .composite 2]

private theorem checked1981335 : adjacentBlockCheck known1981335 1981335 rows1981335 = true := by decide +kernel
private theorem block1981335 (m : ℕ) (low : 1981335 ≤ m) (high : m < 1981463)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1981335 primes1981335 1981335 rows1981335 checked1981335 m low high prime

private def known1981463 : List ℕ := [3926227323829, 3926251101517, 3926290731107, 3926314508861, 3926393764981, 3926409621227, 3926433399517, 3926512660771, 3926528513197, 3926671181879, 3926694964909]
private theorem primes1981463 : known1981463.Forall Nat.Prime :=
  ⟨p3926227323829, p3926251101517, p3926290731107, p3926314508861, p3926393764981, p3926409621227, p3926433399517, p3926512660771, p3926528513197, p3926671181879, p3926694964909⟩

private def rows1981463 : List Row :=
  [.composite 11, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 3926227323829 5 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .witness 3926251101517 5 4,
   .composite 2, .composite 3, .composite 2, .composite 467, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .witness 3926290731107 10 4,
   .composite 2, .composite 31, .composite 2, .composite 3, .composite 2,
   .witness 3926314508861 8 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2, .composite 211, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .witness 3926393764981 19 4, .composite 2, .composite 3, .composite 2, .witness 3926409621227 10 4,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .witness 3926433399517 5 4, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 193, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2, .composite 29, .composite 2,
   .witness 3926512660771 10 5, .composite 2, .composite 3, .composite 2, .witness 3926528513197 5 4,
   .composite 2, .composite 239, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 293, .composite 2, .composite 1049, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 17, .composite 2,
   .composite 11, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 677, .composite 2, .composite 3, .composite 2,
   .witness 3926671181879 16 10, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3926694964909 5 4, .composite 2]

private theorem checked1981463 : adjacentBlockCheck known1981463 1981463 rows1981463 = true := by decide +kernel
private theorem block1981463 (m : ℕ) (low : 1981463 ≤ m) (high : m < 1981591)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1981463 primes1981463 1981463 rows1981463 checked1981463 m low high prime

private def known1981591 : List ℕ := [3926726670241, 3926766302429, 3926813861149, 3926821787597, 3926845566601, 3926861420159, 3926932758979, 3926988245507, 3927004092101, 3927012025553, 3927083365967, 3927099219479, 3927130926413, 3927178487467]
private theorem primes1981591 : known1981591.Forall Nat.Prime :=
  ⟨p3926726670241, p3926766302429, p3926813861149, p3926821787597, p3926845566601, p3926861420159, p3926932758979, p3926988245507, p3927004092101, p3927012025553, p3927083365967, p3927099219479, p3927130926413, p3927178487467⟩

private def rows1981591 : List Row :=
  [.composite 163, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3926726670241 2 7, .composite 2, .composite 3, .composite 2,
   .composite 1087, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .witness 3926766302429 7 4, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 31, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3926813861149 5 4, .composite 2,
   .witness 3926821787597 8 5, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3926845566601 11 8, .composite 2, .composite 3, .composite 2,
   .witness 3926861420159 4 2, .composite 2, .composite 59, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .witness 3926932758979 10 7, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .witness 3926988245507 10 4, .composite 2, .composite 3,
   .composite 2, .witness 3927004092101 20 5, .composite 2, .witness 3927012025553 2 4, .composite 2,
   .composite 3, .composite 2, .composite 17, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3927083365967 4 2, .composite 2, .composite 3, .composite 2,
   .witness 3927099219479 4 2, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 331, .composite 2, .witness 3927130926413 8 7, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 179, .composite 2,
   .witness 3927178487467 10 2, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 347, .composite 2]

private theorem checked1981591 : adjacentBlockCheck known1981591 1981591 rows1981591 = true := by decide +kernel
private theorem block1981591 (m : ℕ) (low : 1981591 ≤ m) (high : m < 1981719)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1981591 primes1981591 1981591 rows1981591 checked1981591 m low high prime

private def known1981719 : List ℕ := [3927289464097, 3927344952787, 3927479713291, 3927582766441]
private theorem primes1981719 : known1981719.Forall Nat.Prime :=
  ⟨p3927289464097, p3927344952787, p3927479713291, p3927582766441⟩

private def rows1981719 : List Row :=
  [.composite 3, .composite 2, .composite 7, .composite 2, .composite 53,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 109, .composite 2, .composite 3, .composite 2, .composite 13,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .witness 3927289464097 2 5, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 107, .composite 2,
   .composite 3, .composite 2, .composite 59, .composite 2, .witness 3927344952787 10 7,
   .composite 2, .composite 3, .composite 2, .composite 19, .composite 2,
   .composite 13, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 181, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 547, .composite 2, .composite 1109,
   .composite 2, .composite 3, .composite 2, .witness 3927479713291 10 5, .composite 2,
   .composite 167, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 31, .composite 2, .composite 223, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 97, .composite 2,
   .composite 3, .composite 2, .composite 13, .composite 2, .witness 3927582766441 11 8,
   .composite 2, .composite 3, .composite 2, .composite 41, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 71,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 53, .composite 2, .composite 29, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 23, .composite 2, .composite 17,
   .composite 2, .composite 3, .composite 2]

private theorem checked1981719 : adjacentBlockCheck known1981719 1981719 rows1981719 = true := by decide +kernel
private theorem block1981719 (m : ℕ) (low : 1981719 ≤ m) (high : m < 1981847)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1981719 primes1981719 1981719 rows1981719 checked1981719 m low high prime

private def known1981847 : List ℕ := [3927741313547, 3927796805677, 3927844370189, 3927860225669, 3927891935711, 3927931573793, 3928002922553, 3928010850229, 3928082199697, 3928121838547, 3928177333361]
private theorem primes1981847 : known1981847.Forall Nat.Prime :=
  ⟨p3927741313547, p3927796805677, p3927844370189, p3927860225669, p3927891935711, p3927931573793, p3928002922553, p3928010850229, p3928082199697, p3928121838547, p3928177333361⟩

private def rows1981847 : List Row :=
  [.composite 7, .composite 2, .composite 47, .composite 2, .composite 3,
   .composite 2, .witness 3927741313547 10 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 11, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .witness 3927796805677 5 4, .composite 2, .composite 3, .composite 2, .composite 19,
   .composite 2, .composite 79, .composite 2, .composite 3, .composite 2,
   .composite 17, .composite 2, .witness 3927844370189 7 8, .composite 2, .composite 3,
   .composite 2, .witness 3927860225669 7 4, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 3927891935711 4 7,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 337, .composite 2, .composite 3, .composite 2, .witness 3927931573793 2 4,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 113, .composite 2, .composite 19, .composite 2, .composite 3,
   .composite 2, .composite 43, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3928002922553 2 4, .composite 2, .witness 3928010850229 5 4,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 67, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .composite 227, .composite 2, .witness 3928082199697 2 5, .composite 2, .composite 3,
   .composite 2, .composite 47, .composite 2, .composite 5, .composite 2,
   .composite 3, .composite 2, .witness 3928121838547 10 2, .composite 2, .composite 61,
   .composite 2, .composite 3, .composite 2, .composite 5, .composite 2,
   .composite 83, .composite 2, .composite 3, .composite 2, .composite 107,
   .composite 2, .witness 3928177333361 2 4, .composite 2, .composite 3, .composite 2,
   .composite 13, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2]

private theorem checked1981847 : adjacentBlockCheck known1981847 1981847 rows1981847 = true := by decide +kernel
private theorem block1981847 (m : ℕ) (low : 1981847 ≤ m) (high : m < 1981975)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1981847 primes1981847 1981847 rows1981847 checked1981847 m low high prime

private def known1981975 : List ℕ := [3928312107947, 3928367603681, 3928407244439, 3928454812637, 3928526166379, 3928557879479, 3928597517683, 3928629233689, 3928653018869, 3928668875507, 3928692660647]
private theorem primes1981975 : known1981975.Forall Nat.Prime :=
  ⟨p3928312107947, p3928367603681, p3928407244439, p3928454812637, p3928526166379, p3928557879479, p3928597517683, p3928629233689, p3928653018869, p3928668875507, p3928692660647⟩

private def rows1981975 : List Row :=
  [.composite 5, .composite 2, .composite 3, .composite 2, .composite 17,
   .composite 2, .composite 41, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .composite 13, .composite 2,
   .composite 3, .composite 2, .witness 3928312107947 10 4, .composite 2, .composite 43,
   .composite 2, .composite 3, .composite 2, .composite 311, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 457,
   .composite 2, .witness 3928367603681 2 8, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 197, .composite 2, .composite 3,
   .composite 2, .witness 3928407244439 4 2, .composite 2, .composite 19, .composite 2,
   .composite 3, .composite 2, .composite 239, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .witness 3928454812637 7 8, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 359,
   .composite 2, .composite 53, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .witness 3928526166379 10 7, .composite 2, .composite 37, .composite 2,
   .composite 3, .composite 2, .composite 7, .composite 2, .witness 3928557879479 4 2,
   .composite 2, .composite 3, .composite 2, .composite 29, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .witness 3928597517683 10 10,
   .composite 2, .composite 7, .composite 2, .composite 3, .composite 2,
   .composite 5, .composite 2, .witness 3928629233689 13 4, .composite 2, .composite 3,
   .composite 2, .composite 17, .composite 2, .witness 3928653018869 7 4, .composite 2,
   .composite 3, .composite 2, .witness 3928668875507 10 4, .composite 2, .composite 127,
   .composite 2, .composite 3, .composite 2, .witness 3928692660647 4 2, .composite 2,
   .composite 5, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 11, .composite 2]

private theorem checked1981975 : adjacentBlockCheck known1981975 1981975 rows1981975 = true := by decide +kernel
private theorem block1981975 (m : ℕ) (low : 1981975 ≤ m) (high : m < 1982103)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1981975 primes1981975 1981975 rows1981975 checked1981975 m low high prime

private def known1982103 : List ℕ := [3928764016301, 3928835372639, 3928930515407, 3928954294493, 3929009801917, 3929081160469, 3929128733197, 3929144590837, 3929192163781]
private theorem primes1982103 : known1982103.Forall Nat.Prime :=
  ⟨p3928764016301, p3928835372639, p3928930515407, p3928954294493, p3929009801917, p3929081160469, p3929128733197, p3929144590837, p3929192163781⟩

private def rows1982103 : List Row :=
  [.composite 3, .composite 2, .composite 5, .composite 2, .composite 71,
   .composite 2, .composite 3, .composite 2, .witness 3928764016301 7 4, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 23,
   .composite 2, .composite 89, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3928835372639 4 2, .composite 2, .composite 47, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 19,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 401, .composite 2, .composite 3, .composite 2, .composite 53,
   .composite 2, .composite 13, .composite 2, .composite 3, .composite 2,
   .witness 3928930515407 4 2, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3928954294493 20 5, .composite 2, .composite 131, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 11,
   .composite 2, .composite 3, .composite 2, .composite 31, .composite 2,
   .witness 3929009801917 5 4, .composite 2, .composite 3, .composite 2, .composite 151,
   .composite 2, .composite 29, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .composite 11, .composite 2, .witness 3929081160469 5 4, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 7,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .witness 3929128733197 5 4, .composite 2, .composite 3, .composite 2, .witness 3929144590837 5 4,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .composite 19, .composite 2, .composite 5, .composite 2, .composite 3,
   .composite 2, .witness 3929192163781 7 7, .composite 2, .composite 397, .composite 2,
   .composite 3, .composite 2, .composite 5, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2]

private theorem checked1982103 : adjacentBlockCheck known1982103 1982103 rows1982103 = true := by decide +kernel
private theorem block1982103 (m : ℕ) (low : 1982103 ≤ m) (high : m < 1982231)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1982103 primes1982103 1982103 rows1982103 checked1982103 m low high prime

private def known1982231 : List ℕ := [3929366601091, 3929390387207, 3929406246361, 3929461750307, 3929477608657, 3929485537841]
private theorem primes1982231 : known1982231.Forall Nat.Prime :=
  ⟨p3929366601091, p3929390387207, p3929406246361, p3929461750307, p3929477608657, p3929485537841⟩

private def rows1982231 : List Row :=
  [.composite 263, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 29, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 163, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 71, .composite 2,
   .composite 17, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 43, .composite 2, .composite 3, .composite 2,
   .composite 269, .composite 2, .witness 3929366601091 10 5, .composite 2, .composite 3,
   .composite 2, .composite 7, .composite 2, .witness 3929390387207 16 7, .composite 2,
   .composite 3, .composite 2, .witness 3929406246361 2 7, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 13, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .witness 3929461750307 10 4, .composite 2, .composite 3, .composite 2,
   .witness 3929477608657 2 5, .composite 2, .witness 3929485537841 2 4, .composite 2, .composite 3,
   .composite 2, .composite 89, .composite 2, .composite 11, .composite 2,
   .composite 3, .composite 2, .composite 193, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 863, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 61, .composite 2, .composite 3, .composite 2,
   .composite 11, .composite 2, .composite 7, .composite 2, .composite 3,
   .composite 2, .composite 19, .composite 2, .composite 67, .composite 2,
   .composite 3, .composite 2, .composite 977, .composite 2, .composite 5,
   .composite 2, .composite 3, .composite 2, .composite 661, .composite 2,
   .composite 59, .composite 2, .composite 3, .composite 2, .composite 5,
   .composite 2, .composite 23, .composite 2, .composite 3, .composite 2,
   .composite 7, .composite 2, .composite 17, .composite 2, .composite 3,
   .composite 2, .composite 13, .composite 2]

private theorem checked1982231 : adjacentBlockCheck known1982231 1982231 rows1982231 = true := by decide +kernel
private theorem block1982231 (m : ℕ) (low : 1982231 ≤ m) (high : m < 1982359)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1982231 primes1982231 1982231 rows1982231 checked1982231 m low high prime

private def known1982359 : List ℕ := [3929794781639, 3929834429149, 3929913724799, 3929977161217, 3930056458967, 3930080248247, 3930096107807, 3930175405921, 3930191265817]
private theorem primes1982359 : known1982359.Forall Nat.Prime :=
  ⟨p3929794781639, p3929834429149, p3929913724799, p3929977161217, p3930056458967, p3930080248247, p3930096107807, p3930175405921, p3930191265817⟩

private def rows1982359 : List Row :=
  [.composite 53, .composite 2, .composite 3, .composite 2, .composite 557,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 643, .composite 2, .witness 3929794781639 4 2, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 1229, .composite 2,
   .composite 3, .composite 2, .witness 3929834429149 5 4, .composite 2, .composite 13,
   .composite 2, .composite 3, .composite 2, .composite 11, .composite 2,
   .composite 97, .composite 2, .composite 3, .composite 2, .composite 7,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 593, .composite 2, .witness 3929913724799 4 2, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .composite 7, .composite 2,
   .composite 3, .composite 2, .composite 29, .composite 2, .composite 47,
   .composite 2, .composite 3, .composite 2, .witness 3929977161217 13 8, .composite 2,
   .composite 31, .composite 2, .composite 3, .composite 2, .composite 37,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 43, .composite 2, .composite 11, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3930056458967 4 2, .composite 2,
   .composite 3, .composite 2, .composite 19, .composite 2, .witness 3930080248247 4 2,
   .composite 2, .composite 3, .composite 2, .witness 3930096107807 4 2, .composite 2,
   .composite 7, .composite 2, .composite 3, .composite 2, .composite 11,
   .composite 2, .composite 5, .composite 2, .composite 3, .composite 2,
   .composite 59, .composite 2, .composite 13, .composite 2, .composite 3,
   .composite 2, .composite 5, .composite 2, .witness 3930175405921 2 7, .composite 2,
   .composite 3, .composite 2, .witness 3930191265817 2 5, .composite 2, .composite 41,
   .composite 2, .composite 3, .composite 2, .composite 7, .composite 2,
   .composite 19, .composite 2, .composite 3, .composite 2, .composite 1223,
   .composite 2, .composite 5, .composite 2]

private theorem checked1982359 : adjacentBlockCheck known1982359 1982359 rows1982359 = true := by decide +kernel
private theorem block1982359 (m : ℕ) (low : 1982359 ≤ m) (high : m < 1982487)
    (prime : m.Prime) : AdjacentRepresented m :=
  adjacentBlock_sound known1982359 primes1982359 1982359 rows1982359 checked1982359 m low high prime

theorem group1978391 (m : ℕ) (low : 1978391 ≤ m) (high : m < 1982487)
    (prime : m.Prime) : AdjacentRepresented m := by
  by_cases h1980439 : m < 1980439
  ·
    by_cases h1979415 : m < 1979415
    ·
      by_cases h1978903 : m < 1978903
      ·
        by_cases h1978647 : m < 1978647
        ·
          by_cases h1978519 : m < 1978519
          ·
            exact block1978391 m low h1978519 prime
          ·
            exact block1978519 m (Nat.le_of_not_gt h1978519) h1978647 prime
        ·
          by_cases h1978775 : m < 1978775
          ·
            exact block1978647 m (Nat.le_of_not_gt h1978647) h1978775 prime
          ·
            exact block1978775 m (Nat.le_of_not_gt h1978775) h1978903 prime
      ·
        by_cases h1979159 : m < 1979159
        ·
          by_cases h1979031 : m < 1979031
          ·
            exact block1978903 m (Nat.le_of_not_gt h1978903) h1979031 prime
          ·
            exact block1979031 m (Nat.le_of_not_gt h1979031) h1979159 prime
        ·
          by_cases h1979287 : m < 1979287
          ·
            exact block1979159 m (Nat.le_of_not_gt h1979159) h1979287 prime
          ·
            exact block1979287 m (Nat.le_of_not_gt h1979287) h1979415 prime
    ·
      by_cases h1979927 : m < 1979927
      ·
        by_cases h1979671 : m < 1979671
        ·
          by_cases h1979543 : m < 1979543
          ·
            exact block1979415 m (Nat.le_of_not_gt h1979415) h1979543 prime
          ·
            exact block1979543 m (Nat.le_of_not_gt h1979543) h1979671 prime
        ·
          by_cases h1979799 : m < 1979799
          ·
            exact block1979671 m (Nat.le_of_not_gt h1979671) h1979799 prime
          ·
            exact block1979799 m (Nat.le_of_not_gt h1979799) h1979927 prime
      ·
        by_cases h1980183 : m < 1980183
        ·
          by_cases h1980055 : m < 1980055
          ·
            exact block1979927 m (Nat.le_of_not_gt h1979927) h1980055 prime
          ·
            exact block1980055 m (Nat.le_of_not_gt h1980055) h1980183 prime
        ·
          by_cases h1980311 : m < 1980311
          ·
            exact block1980183 m (Nat.le_of_not_gt h1980183) h1980311 prime
          ·
            exact block1980311 m (Nat.le_of_not_gt h1980311) h1980439 prime
  ·
    by_cases h1981463 : m < 1981463
    ·
      by_cases h1980951 : m < 1980951
      ·
        by_cases h1980695 : m < 1980695
        ·
          by_cases h1980567 : m < 1980567
          ·
            exact block1980439 m (Nat.le_of_not_gt h1980439) h1980567 prime
          ·
            exact block1980567 m (Nat.le_of_not_gt h1980567) h1980695 prime
        ·
          by_cases h1980823 : m < 1980823
          ·
            exact block1980695 m (Nat.le_of_not_gt h1980695) h1980823 prime
          ·
            exact block1980823 m (Nat.le_of_not_gt h1980823) h1980951 prime
      ·
        by_cases h1981207 : m < 1981207
        ·
          by_cases h1981079 : m < 1981079
          ·
            exact block1980951 m (Nat.le_of_not_gt h1980951) h1981079 prime
          ·
            exact block1981079 m (Nat.le_of_not_gt h1981079) h1981207 prime
        ·
          by_cases h1981335 : m < 1981335
          ·
            exact block1981207 m (Nat.le_of_not_gt h1981207) h1981335 prime
          ·
            exact block1981335 m (Nat.le_of_not_gt h1981335) h1981463 prime
    ·
      by_cases h1981975 : m < 1981975
      ·
        by_cases h1981719 : m < 1981719
        ·
          by_cases h1981591 : m < 1981591
          ·
            exact block1981463 m (Nat.le_of_not_gt h1981463) h1981591 prime
          ·
            exact block1981591 m (Nat.le_of_not_gt h1981591) h1981719 prime
        ·
          by_cases h1981847 : m < 1981847
          ·
            exact block1981719 m (Nat.le_of_not_gt h1981719) h1981847 prime
          ·
            exact block1981847 m (Nat.le_of_not_gt h1981847) h1981975 prime
      ·
        by_cases h1982231 : m < 1982231
        ·
          by_cases h1982103 : m < 1982103
          ·
            exact block1981975 m (Nat.le_of_not_gt h1981975) h1982103 prime
          ·
            exact block1982103 m (Nat.le_of_not_gt h1982103) h1982231 prime
        ·
          by_cases h1982359 : m < 1982359
          ·
            exact block1982231 m (Nat.le_of_not_gt h1982231) h1982359 prime
          ·
            exact block1982359 m (Nat.le_of_not_gt h1982359) high prime


end AdjacentData
end SunA154258.SquareCertificate
